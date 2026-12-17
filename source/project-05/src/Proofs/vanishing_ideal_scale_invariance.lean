module
public import Proofs.height_bound_degree_split

@[expose] public section

namespace valuation_height_bounds_4.derivations_and_power_series_independence

theorem valuation_smul_invariant {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) {c : E} (hc : c ≠ 0) :
    ω.schneider_transcendence_height (c • z) ↔ ω.schneider_transcendence_height z := by
  have kernel_nonzero : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_ratio_in_oval : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold gluing_data.schneider_transcendence_height
  simp_rw [kernel_nonzero, h_ratio_in_oval]

end valuation_height_bounds_4.derivations_and_power_series_independence
