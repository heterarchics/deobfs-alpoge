module
public import Proofs.diophantine_approx_bound_2
public import Proofs.derivation_logarithmic_rules

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
open diophantine_approximation_height_bounds

private theorem derivation_inv_zero {K : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {a : K} (ha : D a = 0) : D a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h := bounded_height_framework.V.derivation_logarithmic_matrix.derivation_log_inverse_rule_derivation_logarithmic_matrix D ha0
  rw [ha, zero_div, neg_zero, div_eq_zero_iff] at h
  exact h.resolve_right (inv_ne_zero ha0)

private def kernel_intermediate_field_kernel_intermediate_field_3 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) :
    IntermediateField ℚ K where
  carrier := {a | D a = 0}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq] at ha hc ⊢
    rw [Derivation.leibniz, ha, hc, smul_zero, smul_zero, add_zero]
  add_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq] at ha hc ⊢
    rw [map_add, ha, hc, add_zero]
  algebraMap_mem' q := Derivation.map_algebraMap D q
  inv_mem' _ ha := derivation_inv_zero D ha

theorem derivation_vanishing_ratios_implies_zero (P : Pair) (b : Fin (P.M + 1)) (D : Derivation ℚ P.K P.K)
    (hD : ∀ i, D (P.x i / P.x b) = 0) : D = 0 := by
  have hb : D (P.x b) = 0 := by
    have h := derivation_inv_zero D (hD 0)
    rwa [P.x_zero, one_div, inv_inv] at h
  have hx : ∀ i, D (P.x i) = 0 := fun i => by
    have h : P.x i = P.x i / P.x b * P.x b := (div_mul_cancel₀ _ (P.x_ne b)).symm
    rw [h, Derivation.leibniz, hD i, hb, smul_zero, smul_zero, add_zero]
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ kernel_intermediate_field_kernel_intermediate_field_3 D :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  rw [P.adjoin_eq_top_2] at hle
  ext a
  exact hle IntermediateField.mem_top

end bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
