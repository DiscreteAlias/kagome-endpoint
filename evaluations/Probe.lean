import Kagome.Certificate.FastProbe
import Kagome.Certificate.FastChannels

namespace Kagome.Certificate.Fast.Probe

/-- Regression on the first real 16-row block, with no numerical assumptions. -/
theorem first_block : Exterior.Formula first entries := probe channels

#print axioms first_block
end Kagome.Certificate.Fast.Probe
