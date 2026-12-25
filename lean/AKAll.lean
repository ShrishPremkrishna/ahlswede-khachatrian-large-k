import AK.Final
import AK.ClosedAll

/-!
# The final theorems

Statements: `AK/Statement.lean`. The theorems without the computation of `AK/ClosedAll.lean` are in `AK/Final.lean`: `AK.starLarge` (`n ≥ 4 k`), `AK.exactThree` (`n = 3 k`,
every `k`) and `AK.stable`. The rest is here.
-/

namespace AK

/-- **The inequality for bits** at biases in `(1/3, 1/2)`, with equality only near the families. -/
theorem bitGapAll : BitGap := bitGap_of closed

/-- **The exact minimum** for all large `k` and `2 k < n < 4 k`, with all cases of equality. -/
theorem exactTwoFourAll : ExactTwoFour := exactTwoFour_of closed

/-- **The largest families without a perfect fractional matching** for all large `k` and `2 k < n < 3 k`. -/
theorem largestBelowAll : LargestBelow := largestBelow_of closed

/-- **The conjecture of Ahlswede and Khachatrian** for all large `k` and every `n > k`. -/
theorem akLargeAll : AKLarge := akLarge_of closed

end AK
