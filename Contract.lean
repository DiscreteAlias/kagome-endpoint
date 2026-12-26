import Kagome.Certificate.ShiftData

/-!
Run `gzip -dc data/triangle.txt.gz | .lake/build/bin/contract triangle`
or use `mobile` for the larger certificate. Mode `raw` accepts other test
vectors within the same structural limits without imposing a trial bound.
-/

open Kagome.Certificate

private def fraction (a b : Int) : String :=
  let g : Int := Nat.gcd a.natAbs b.natAbs
  s!"{a / g}/{b / g}"

private def packetNumerator (r : Result) (n : Int) : Int :=
  (r.H0 + r.P) * n * n + r.linear * n + r.constant

private def checkClaim (name : String) (r : Result) : Except String Unit := do
  match name with
  | "triangle" =>
    if r.count != 10026 then throw "expected 10026 translation classes"
    if r.shifts.toList != Shifts.triangle then throw "triangle displacement table mismatch"
    if 3 * (r.H0 + r.P) >= r.D then throw "trial quotient must be below 1/6"
  | "mobile" =>
    if r.count != 600000 then throw "expected 600000 translation classes"
    if r.shifts.toList != Shifts.mobile then throw "mobile displacement table mismatch"
    if 200 * (r.H0 + r.P) >= 51 * r.D then throw "trial quotient must be below 51/400"
    if r.shiftRadius > 35 then throw "displacement outside packet range"
    if 10 * packetNumerator r 35 >= 3 * r.D * 35 * 35 then throw "packet 35 failed"
    if 200 * packetNumerator r 100000 >= 51 * r.D * 100000 * 100000 then
      throw "packet 100000 failed"
  | "raw" => pure ()
  | _ => throw "choose triangle, mobile or raw"

private def report (r : Result) : IO Unit := do
  let s := r.support
  let m := r.matched
  IO.println (s!"rows {r.count} colocated_extra_tokens {s.colocated} maxR {s.maxR}" ++
    s!" maxB {s.maxB} maxT {s.maxT} maxX {s.maxX} maxAbsY {s.maxAbsY} maxAbsFine {s.maxAbsFine}")
  IO.println (s!"matched_ring {m.rings} matched_bridge_to_ring {m.hops}" ++
    s!" matched_radial_density {m.radials}")
  IO.println s!"D {r.D}"
  IO.println "# dx dy ring_kinetic bridge_diagonal radial_hopping ring_density radial_density"
  for (z, c) in r.shifts do
    IO.println (s!"shift {z.x} {z.y} {c.ringKinetic} {c.bridgeDiagonal} {c.radialHopping}" ++
      s!" {c.ringDensity} {c.radialDensity}")
  IO.println s!"Fine-coordinate diameter {s.diameter}"
  IO.println s!"D H0 P {r.D} {r.H0} {r.P}"
  IO.println s!"U(1) {fraction (r.H0 + r.P) (2 * r.D)}"
  IO.println s!"Packet linear constant min_n {r.linear} {r.constant} {r.shiftRadius}"
  for n in [35, 100000] do
    if n >= r.shiftRadius then
      let k := Int.ofNat n
      IO.println s!"Packet {k} {fraction (packetNumerator r k) (2 * r.D * k * k)}"

def main (args : List String) : IO UInt32 := do
  let [name] := args | do
    IO.eprintln "usage: contract (triangle|mobile|raw) < uncompressed.txt"
    return 2
  let stream ← IO.getStdin
  let mut lines := #[]
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if lines.size >= 600000 then
      IO.eprintln "too many records"
      return 2
    lines := lines.push line
  match verify lines with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok result =>
    report result
    match checkClaim name result with
    | .error e =>
      IO.eprintln e
      return 2
    | .ok _ =>
      IO.println s!"PASS {name}"
      return 0
