module

public import Proofs.explicit_formula_smooth_sum

@[expose] public section

namespace spectral_character_approximation

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def shapiro_weight_log_prime (sh : G → ℕ → ℝ) (σ : G) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    Real.log pj.1 * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1
  else 0

end spectral_character_approximation
