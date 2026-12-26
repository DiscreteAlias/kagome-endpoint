import Kagome.Certificate.Basis

/-!
Executable, exact contraction of one-excess trial states.

Each row lists the changed tensor factors of one translation representative.
The lookup key is the full ordered word, with exact integer coordinates. A
hash collision therefore cannot identify two words. Subtracting the first
coordinate recovers the representative of a local output and records how
far its bra was translated from its input representative.

This is a computation in Lean. Its equality with a finite-volume many-body
expectation is a separate mathematical obligation.
-/

namespace Kagome.Certificate

structure Pos where
  x : Int
  y : Int
  deriving BEq, Hashable, Repr, Inhabited, DecidableEq

def Pos.origin : Pos := ⟨0, 0⟩

def Pos.before (a b : Pos) : Bool :=
  a.x < b.x || (a.x == b.x && a.y < b.y)

def Pos.plus (a b : Pos) : Pos := ⟨a.x + b.x, a.y + b.y⟩
def Pos.minus (a b : Pos) : Pos := ⟨a.x - b.x, a.y - b.y⟩
def Pos.opposite (a : Pos) : Pos := ⟨-a.x, -a.y⟩
def Pos.fine (a : Pos) : Pos := ⟨a.x - a.y, a.x + 2 * a.y⟩

/-- Positive bridge steps in the two coarse coordinates. -/
def step (s : Nat) : Pos :=
  match s with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, 1⟩

structure Token where
  pos : Pos
  label : Nat
  deriving BEq, Hashable, Repr, Inhabited, DecidableEq

def Token.isRing (t : Token) : Bool := t.label < 64

def Token.charge (t : Token) : Int :=
  if t.isRing then (flips t.label : Int) - 1 else 1

abbrev Word := Array Token
abbrev Index := Std.HashMap Word Int

/-- Per-translation squared norm divided by the crystal norm and multiplied
by 6^6. `weights` is the checked diagonal of the Gram matrix. -/
def wordMass (weights : Array Int) (ts : Word) : Int :=
  6 ^ (6 - ts.countP Token.isRing) *
    ts.foldl (fun p t => if t.isRing then p * weights[t.label]! else p) 1

structure Row where
  coeff : Int
  tokens : Word
  mass : Int
  deriving Repr, Inhabited

def Row.norm (row : Row) : Int := row.mass * row.coeff * row.coeff

structure Support where
  colocated : Nat := 0
  maxR : Nat := 0
  maxB : Nat := 0
  maxT : Nat := 0
  maxX : Nat := 0
  maxAbsY : Nat := 0
  maxAbsFine : Nat := 0
  diameter : Nat := 0
  deriving Repr, Inhabited

structure Columns where
  ringKinetic : Int := 0
  bridgeDiagonal : Int := 0
  radialHopping : Int := 0
  ringDensity : Int := 0
  radialDensity : Int := 0
  deriving BEq, Repr, Inhabited, DecidableEq

def Columns.h (v : Columns) : Int := v.ringKinetic + v.bridgeDiagonal + v.radialHopping
def Columns.p (v : Columns) : Int := v.ringDensity + v.radialDensity

structure Matches where
  rings : Nat := 0
  hops : Nat := 0
  radials : Nat := 0
  deriving Repr, Inhabited

structure Result where
  count : Nat
  D : Int
  H0 : Int
  P : Int
  linear : Int
  constant : Int
  shiftRadius : Nat
  shifts : Array (Pos × Columns)
  support : Support
  matched : Matches
  deriving Repr, Inhabited

/-- Parse a single canonical representative. Strict ordering puts all ring
labels at a position before all its bridges, so checking consecutive tokens
suffices to exclude repeated factors. -/
def parseRow (weights : Array Int) (line : String) : Except String Row := do
  let mut fields := #[]
  for field in line.split Char.isWhitespace do
    if field.isEmpty then continue
    if fields.size == 25 then throw "more than eight factors"
    let some n := field.toInt? | throw "expected a decimal integer"
    fields := fields.push n
  if fields.size < 4 || fields.size % 3 != 1 then throw "expected an amplitude and triples"
  let coeff := fields[0]!
  if coeff == 0 || coeff.natAbs > 1000000 then throw "invalid amplitude"
  let mut tokens : Word := #[]
  let mut charge : Int := 0
  for i in [0:fields.size / 3] do
    let pos : Pos := ⟨fields[3*i + 1]!, fields[3*i + 2]!⟩
    let j := fields[3*i + 3]!
    if pos.x < 0 || pos.x > 4 || pos.y.natAbs > 4 || j < 1 || j > 66 then
      throw "coordinate or label out of range"
    let t : Token := ⟨pos, j.toNat⟩
    if tokens.isEmpty then
      if pos != .origin then throw "first position must be the origin"
    else
      let prev := tokens.back!
      if pos.before prev.pos then throw "unsorted positions"
      if pos == prev.pos then
        if prev.isRing && t.isRing then throw "repeated ring"
        if prev.label >= t.label then throw "repeated or unsorted factor"
    charge := charge + t.charge
    tokens := tokens.push t
  if tokens.countP Token.isRing > 5 then throw "more than five rings"
  if charge != 1 then throw "excess must be one"
  return ⟨coeff, tokens, wordMass weights tokens⟩

/-- The coordinate maxima concern listed positions. The diameter includes
both endpoints of each occupied bridge, in the fine coordinates. -/
def Support.includeRow (s : Support) (ts : Word) : Support := Id.run do
  let mut colocated := s.colocated
  let mut maxX := s.maxX
  let mut maxAbsY := s.maxAbsY
  let mut maxAbsFine := s.maxAbsFine
  let mut low := Pos.origin
  let mut high := Pos.origin
  let mut rings := 0
  for i in [0:ts.size] do
    let t := ts[i]!
    if i > 0 && ts[i-1]!.pos == t.pos then colocated := colocated + 1
    maxX := max maxX t.pos.x.natAbs
    maxAbsY := max maxAbsY t.pos.y.natAbs
    let u := t.pos.fine
    maxAbsFine := max maxAbsFine (max u.x.natAbs u.y.natAbs)
    low := ⟨min low.x u.x, min low.y u.y⟩
    high := ⟨max high.x u.x, max high.y u.y⟩
    if t.isRing then
      rings := rings + 1
    else
      let v := (t.pos.plus (step (t.label - 64))).fine
      low := ⟨min low.x v.x, min low.y v.y⟩
      high := ⟨max high.x v.x, max high.y v.y⟩
  let width := max (high.x - low.x).natAbs (high.y - low.y).natAbs
  return ⟨colocated, max s.maxR rings, max s.maxB (ts.size - rings), max s.maxT ts.size,
    maxX, maxAbsY, maxAbsFine, max s.diameter width⟩

structure Witness where
  rows : Array Row
  index : Index
  support : Support

def load (weights : Array Int) (lines : Array String) : Except String Witness := do
  if lines.isEmpty || lines.size > 600000 then throw "expected 1 to 600000 rows"
  let mut index : Index := Std.HashMap.emptyWithCapacity lines.size
  let mut rows := Array.emptyWithCapacity lines.size
  let mut support : Support := {}
  for i in [0:lines.size] do
    let row ← (parseRow weights lines[i]!).mapError (fun e => s!"line {i+1}: {e}")
    let (seen, next) := index.containsThenInsert row.tokens row.coeff
    if seen then throw s!"line {i+1}: duplicate translation class"
    index := next
    support := support.includeRow row.tokens
    rows := rows.push row
  return ⟨rows, index, support⟩

abbrev ShiftMap := Std.HashMap Pos Columns

structure Ledger where
  shifts : ShiftMap := {}
  matched : Matches := {}

/-- Return the ring label (possibly zero), the index at which it belongs,
and all spectators. A bridge at the same position stays in the word. -/
def splitRing (ts : Word) (z : Pos) : Nat × Nat × Word := Id.run do
  for i in [0:ts.size] do
    let t := ts[i]!
    if t.pos.before z then continue
    if t.pos == z && t.isRing then return (t.label, i, ts.eraseIdx! i)
    return (0, i, ts)
  return (0, ts.size, ts)

/-- Translation by `shift` of the returned word gives the original word. -/
def reanchor (ts : Word) : Pos × Word :=
  let shift := ts[0]!.pos
  if shift == .origin then (shift, ts)
  else (shift, ts.map (fun t => { t with pos := t.pos.minus shift }))

def addHop (m : ShiftMap) (z : Pos) (v : Int) : ShiftMap :=
  let c := m.getD z {}
  m.insert z { c with radialHopping := c.radialHopping + v }

/-- Apply one local operator with all its spectator labels fixed. For
`create`, the occupied bridge has already been removed from `ts`. -/
def localTerm (tables : Tables) (index : Index) (row : Row) (ts : Word)
    (z : Pos) (op : Bond) (ledger : Ledger) : Except String Ledger := do
  let (ket, atRing, rest) := splitRing ts z
  let transitions := match op with
    | .cycle => tables.cycles[ket]!
    | .create s => tables.creations[s]![ket]!
    | .radial s => tables.radials[s]![ket]!
  let w := tables.weights[ket]!
  if w <= 0 || row.mass % w != 0 then throw "inexact spectator scale"
  let outside := row.coeff * (row.mass / w)
  let mut shifts := ledger.shifts
  let mut matched := ledger.matched
  for entry in transitions do
    let trial := if entry.bra == 0 then rest else rest.insertIdx! atRing ⟨z, entry.bra⟩
    if trial.isEmpty then throw "local output lost its charge"
    let (shift, target) := reanchor trial
    let some coeff := index[target]? | continue
    let f := coeff * outside
    match op with
    | .cycle =>
      let c := shifts.getD shift {}
      shifts := shifts.insert shift { c with
        ringKinetic := c.ringKinetic + f * entry.h
        ringDensity := c.ringDensity + f * entry.p }
      matched := { matched with rings := matched.rings + 1 }
    | .create _ =>
      -- Include the transpose even when the displacement itself is zero.
      shifts := addHop shifts shift (f * entry.h)
      shifts := addHop shifts shift.opposite (f * entry.h)
      matched := { matched with hops := matched.hops + 1 }
    | .radial _ =>
      let c := shifts.getD shift {}
      shifts := shifts.insert shift { c with radialDensity := c.radialDensity + f * entry.p }
      matched := { matched with radials := matched.radials + 1 }
  return ⟨shifts, matched⟩

def addBridgeDiagonal (ledger : Ledger) (norm : Int) : Ledger :=
  let c := ledger.shifts.getD .origin {}
  let c' := { c with bridgeDiagonal := c.bridgeDiagonal + 2 * norm }
  { ledger with shifts := ledger.shifts.insert .origin c' }

/-- Each changed ring supplies one cycle term. Each occupied bridge supplies
one diagonal term and two ends. The opposite end uses side s+3. Both ends
are active even when neither ring was changed in the input word. -/
def contractRow (tables : Tables) (index : Index) (row : Row) (ledger : Ledger) :
    Except String Ledger := do
  let ts := row.tokens
  let mut out := ledger
  for i in [0:ts.size] do
    let t := ts[i]!
    if t.isRing then
      out ← localTerm tables index row ts t.pos .cycle out
    else
      let s := t.label - 64
      let other := t.pos.plus (step s)
      let removed := ts.eraseIdx! i
      out := addBridgeDiagonal out row.norm
      out ← localTerm tables index row removed t.pos (.create s) out
      out ← localTerm tables index row removed other (.create (s+3)) out
      out ← localTerm tables index row ts t.pos (.radial s) out
      out ← localTerm tables index row ts other (.radial (s+3)) out
  return out

/-- Accumulate the exact linear and constant corrections from expansion of
(n - |x|)(n - |y|). The resulting polynomial is valid for n ≥ shiftRadius. -/
def summarize (count : Nat) (support : Support) (D : Int) (l : Ledger) :
    Except String Result := do
  let mut h : Int := 0
  let mut p : Int := 0
  let mut linear : Int := 0
  let mut constant : Int := 0
  let mut radius : Nat := 0
  let shifts := l.shifts.toArray.qsort (fun a b => a.1.before b.1)
  for (z, c) in shifts do
    if l.shifts[z.opposite]? != some c then throw "broken translation conjugacy"
    let x := z.x.natAbs
    let y := z.y.natAbs
    radius := max radius (max x y)
    h := h + c.h
    p := p + c.p
    linear := linear - ((x+y : Nat) : Int) * (c.h + c.p)
    constant := constant + ((x*y : Nat) : Int) * (c.h + c.p)
  if D <= 0 || p < 0 || 2 * h < p then throw "invalid norm or energy signs"
  return ⟨count, D, h, p, linear, constant, radius, shifts, support, l.matched⟩

def contract (tables : Tables) (w : Witness) : Except String Result := do
  let mut D : Int := 0
  let mut ledger : Ledger := {}
  for row in w.rows do
    D := D + row.norm
    ledger ← contractRow tables w.index row ledger
  summarize w.rows.size w.support D ledger

/-- Entry point for an array of uncompressed, line-separated records. -/
def verify (lines : Array String) : Except String Result := do
  let tables ← makeTables
  let witness ← load tables.weights lines
  contract tables witness

end Kagome.Certificate
