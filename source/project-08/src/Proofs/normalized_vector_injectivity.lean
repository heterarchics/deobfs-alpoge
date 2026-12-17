module
public import Proofs.isotropic_vectors_mod_p

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix
open scoped MatrixGroups

namespace negation_and_sign_symmetry

theorem neg_mem_set_J {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ stabilizer_orbit_set J) : -g ∈ stabilizer_orbit_set J := by
  simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj] at hg ⊢
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (neg_eq_iff_eq_neg.mpr h)

theorem scalar_eq_up_to_sign_same_dot_product {p : ℕ} [Fact p.Prime] {β β' : ZMod p} {v v' : Fin 3 → ZMod p}
    (boolean_component_weight : v ⬝ᵥ v ≠ 0) (hlen : v' ⬝ᵥ v' = v ⬝ᵥ v) (h : β • v = β' • v') : β' = β ∨ β' = -β := by
  have hd : (β • v) ⬝ᵥ (β • v) = (β' • v') ⬝ᵥ (β' • v') := by rw [h]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hlen] at hd
  have hsq : β' ^ 2 = β ^ 2 := by
    apply mul_right_cancel₀ boolean_component_weight
    linear_combination -hd
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end negation_and_sign_symmetry

open negation_and_sign_symmetry in
theorem injective_implies_normalized_holds : negation_and_sign_symmetry := by
  intro hinj p _ hp J pred_trace det_bound_divisibility g hg g' hg' v v' boolean_component_weight hlen eval_sum_result h_witness_35 hq h_mul_self_sqrt
  rcases scalar_eq_up_to_sign_same_dot_product boolean_component_weight hlen h_mul_self_sqrt with hβ | hβ
  · have hc : g' 1 0 = g 1 0 := _root_.inv_inj.mp hβ
    have ha : g' 0 0 = g 0 0 := by
      rw [hc] at hq
      exact ((div_left_inj' eval_sum_result).mp hq).symm
    refine Or.inl ⟨(hinj p hp J pred_trace det_bound_divisibility g hg g' hg' ha.symm hc.symm).symm, ?_⟩
    rw [hβ] at h_mul_self_sqrt
    exact (smul_right_injective _ (inv_ne_zero eval_sum_result) h_mul_self_sqrt).symm
  · have hc : g' 1 0 = -g 1 0 := by rw [← _root_.inv_inj, inv_neg, hβ]
    have ha : g' 0 0 = -g 0 0 := by
      rw [hc, div_neg, eq_neg_iff_add_eq_zero, ← add_div, div_eq_zero_iff] at hq
      rcases hq with hq | hq
      · linear_combination hq
      · exact absurd hq eval_sum_result
    have hng := neg_mem_set_J              hg
    refine Or.inr ⟨(hinj p hp J pred_trace det_bound_divisibility (-g) hng g' hg' ?_ ?_).symm, ?_⟩
    · simp [Matrix.SpecialLinearGroup.coe_neg, ha]
    · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
    · rw [hβ, neg_smul, ← smul_neg] at h_mul_self_sqrt
      have := (smul_right_injective _ (inv_ne_zero eval_sum_result) h_mul_self_sqrt)
      rw [this, neg_neg]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
