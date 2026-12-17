module
public import Proofs.coprime_factorization_bounds
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem verschiebung_iterate_exists_preimage {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (w : WittVector p R) (c : ℕ) :
    ∃ z : WittVector p R, (WittVector.verschiebung w) ^ c = (⇑WittVector.verschiebung)^[c] z := by
  induction c with
  | zero => exact ⟨1, by simp⟩
  | succ c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(⇑WittVector.frobenius)^[1] z * (⇑WittVector.frobenius)^[c] w, ?_⟩
    rw [pow_succ, hz]
    have h1 : WittVector.verschiebung w = (⇑WittVector.verschiebung)^[1] w := rfl
    rw [h1, WittVector.iterate_verschiebung_mul]

theorem ideal_coefficient_membership_result : ideal_coefficient_membership_diophantine_approximation_bounds_3 := by
  intro p _ ι _ _ dep i i' e j hj poly_subst_rename
  set x₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep := X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : tree_node_tree_pullback_submodule dep) with hx₀
  set U := teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i with hU
  set U' := teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i' with hU'
  set a := WittVector.teichmuller p x₀ with ha
  set b := U - a with hb
  have h_bound_42 : U.coeff 0 = x₀ := by
    simp [hU, teichm_ller_lift, WittVector.coeff_mk, lt_of_le_of_lt (Nat.zero_le j) hj, hx₀]
  have corollary_Q : ∀ k < 1, b.coeff k = 0 := by
    intro k hk
    obtain rfl : k = 0 := by omega
    have h := WittVector.add_coeff_zero b a
    rw [hb, sub_add_cancel, h_bound_42, ha, WittVector.teichmuller_coeff_zero] at h
    rw [hb]
    linear_combination -h
  have le_valuation_subring : b = WittVector.verschiebung (b.shift 1) := WittVector.eq_iterate_verschiebung corollary_Q
  obtain ⟨z, hz⟩ := verschiebung_iterate_exists_preimage (b.shift 1) (j + 1)
  have h_t_upper : WittVector.truncate (j + 1) b ^ (j + 1) = 0 := by
    rw [← map_pow, le_valuation_subring, hz]
    exact (WittVector.mem_ker_truncate (j + 1) _).2 fun k hk =>
      WittVector.iterate_verschiebung_coeff_eq_zero _ hk
  have hmem : WittVector.truncate (j + 1) U ^ e ∈
      Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
    have hsplit : WittVector.truncate (j + 1) U =
        WittVector.truncate (j + 1) a + WittVector.truncate (j + 1) b := by
      rw [← map_add, hb, add_sub_cancel]
    have hk : e - j + (j + 1) ≤ e + 1 := by omega
    have hb' : WittVector.truncate (j + 1) b ^ (j + 1) ∈
        Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
      rw [h_t_upper]; exact Ideal.zero_mem _
    rw [hsplit]
    exact Ideal.add_pow_mem_of_pow_mem_of_le _ (Ideal.subset_span rfl) hb' hk
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨Z, morphism_evaluation_at_points⟩ := WittVector.truncate_surjective (p := p) (n := j + 1) (R := computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) (Y * WittVector.truncate (j + 1) U')
  have key : WittVector.truncate (j + 1) (U ^ e * U') = WittVector.truncate (j + 1) (a ^ (e - j) * Z) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← hY, morphism_evaluation_at_points]; ring
  have hc : (U ^ e * U').coeff j = (a ^ (e - j) * Z).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using h
  rw [hc, ha, ← map_pow, valuation_weight_filtration.teichmuller_times_witt_coeff]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ⟨1, ?_⟩)
  rw [mul_one, ← pow_mul]

end bounded_height_framework.diophantine_approximation_bounds_2
