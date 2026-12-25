import Cert.BC01
import Cert.BC02
import Cert.BC03
import Cert.BC04
import Cert.BC05
import Cert.BC06
import Cert.BC07
import Cert.BC08
import Cert.BC09
import Cert.BC10
import Cert.BC11
import Cert.BC12
import Cert.BC13
import Cert.BC14
import Cert.BC15
import Cert.BC16
import Cert.BC17
import Cert.BC18
import Cert.BC19
import Cert.BC20
import Cert.BC21
import Cert.BC22
import Cert.BC23
import Cert.BC24
import Cert.BC25
import Cert.BC26
import Cert.BC27
import Cert.BC28
import Cert.BC29
import Cert.BC30
import Cert.BP

/-!
# The computation, put together

30 boxes cover the biases from `1/3` to `1/2`, and one more is the point `2/5`. Written by `kernel/make.py closed`.
-/

namespace AK

open KSums

/-- Biases between `1/3` and `2/5`. -/
theorem chain0 : Chain 0 366503875888 439804651111 :=
  (Chain.cons boxC01 (by decide) (Chain.cons boxC02 (by decide) (Chain.cons boxC03 (by decide) (Chain.cons boxC04 (by decide) (Chain.cons boxC05 (by decide) (Chain.cons boxC06 (by decide) (Chain.cons boxC07 (by decide) (Chain.cons boxC08 (by decide) (Chain.cons boxC09 (by decide) (Chain.cons boxC10 (by decide) (Chain.cons boxC11 (by decide) (Chain.cons boxC12 (by decide) (Chain.cons boxC13 (by decide) (Chain.cons boxC14 (by decide) (Chain.one boxC15)))))))))))))))

/-- The bias `2/5`. -/
theorem chain1 : Chain 1 439804651110 439804651111 :=
  (Chain.one boxP)

/-- Biases between `2/5` and `1/2`. -/
theorem chain2 : Chain 2 439804651110 549755813888 :=
  (Chain.cons boxC16 (by decide) (Chain.cons boxC17 (by decide) (Chain.cons boxC18 (by decide) (Chain.cons boxC19 (by decide) (Chain.cons boxC20 (by decide) (Chain.cons boxC21 (by decide) (Chain.cons boxC22 (by decide) (Chain.cons boxC23 (by decide) (Chain.cons boxC24 (by decide) (Chain.cons boxC25 (by decide) (Chain.cons boxC26 (by decide) (Chain.cons boxC27 (by decide) (Chain.cons boxC28 (by decide) (Chain.cons boxC29 (by decide) (Chain.one boxC30)))))))))))))))

/-- **What the computation gives**: at every bias in `(1/3, 1/2)` every list of weights has probability above the claimed minimum with a fixed room, or lies in
the zone of an admitted family. -/
theorem closed : Closed :=
  closed_of_chains chain0 chain1 chain2 (by norm_num [SS]) (by norm_num [SS]) (by norm_num [SS]) (by norm_num [SS]) (by norm_num [SS]) (by norm_num [SS])

end AK
