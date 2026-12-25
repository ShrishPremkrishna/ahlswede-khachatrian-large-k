import KSums.Interface
import AK.Statement

/-!
# What the computation gives

`Closed` speaks of lists of weights, as the search does: every list has probability above `low p` with a fixed room, or lies in the
zone of an admitted family. `AK/Gap.lean` proves `Closed → BitGap`. A finite cover of `(1/3, 1/2)` by boxes gives `Closed` with
the least of their rooms.
-/

namespace AK

open Finset Real KSums

/-- The probability of a set of patterns of `j` bits. -/
noncomputable def patP (p : ℝ) {j : ℕ} (G : Finset (Finset (Fin j))) : ℝ := ∑ A ∈ G, p ^ #A * (1 - p) ^ (j - #A)

/-- The numerical condition of a zone, with room `κ`: `θ` and `lam` bound the offsets of the winning patterns and of the gain
patterns, `s` the squares of all other weights, `ρ` is the ratio of the probabilities of the two sets of patterns. -/
def ZoneOK (p κ θ lam s ρ : ℝ) : Prop :=
  0 < θ ∧ 0 ≤ s ∧ -θ < lam ∧ 0 < bb p * θ - lam ∧
    cC p * (ρ * (p * (1 - p) * s / (p * (1 - p) * s + θ ^ 2))) + cD p * √ρ + κ ≤
      (bb p * θ - lam) ^ 2 / ((bb p * θ - lam) ^ 2 + s * (bb p * (1 - bb p)))

/-- The list `l` is in the zone of the kind `τ` at the bias `p`, with room `κ`: some `τ.j` of its weights, `a`, have offsets at least
`θ H` on all winning patterns and at least `- lam H` on a set `G` of losing patterns, and the other weights are small against `H`. -/
def InZone (p κ : ℝ) (τ : Kind) (l : List ℝ) : Prop :=
  ∃ (a : Fin τ.j → ℝ) (r : List ℝ) (H θ lam s : ℝ) (G : Finset (Finset (Fin τ.j))),
    l.Perm (List.ofFn a ++ r) ∧ 0 < H ∧ sq2 r ≤ s * H ^ 2 ∧ G.Nonempty ∧ (∀ A ∈ G, #A ∉ τ.R) ∧
    (∀ A, #A ∈ τ.R → θ * H ≤ off p a A) ∧ (∀ A ∈ G, -(lam * H) ≤ off p a A) ∧ ZoneOK p κ θ lam s (τ.prob p / patP p G)

/-- What the computation gives: proved in `AK/ClosedAll.lean`. -/
def Closed : Prop :=
  ∃ κ > 0, ∀ p : ℝ, 1 / 3 < p → p < 1 / 2 → ∀ l : List ℝ, low p + κ < pr p l 0 ∨ ∃ τ ∈ admittedAt p, InZone p κ τ l

end AK
