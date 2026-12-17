module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace sl2z_action_upper_half_plane

theorem sl2z_lower_entry_nonzero (σ : SL(2, ℤ)) (τ : ℍ) :
    ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_im,
    coe_re, zero_mul, add_zero] at hasFDeriv_im_of_hasDerivAt
  have hc : σ 1 0 = 0 := by
    have := mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt
    rcases this with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_pos.ne'
  have hd : σ 1 1 = 0 := by
    rw [hc] at h
    simpa using h
  have det_bound_divisibility := Matrix.SpecialLinearGroup.det_coe σ
  rw [Matrix.det_fin_two, hc, hd] at det_bound_divisibility
  simp at det_bound_divisibility

end sl2z_action_upper_half_plane

open sl2z_action_upper_half_plane in
theorem nonvanishing_linear_combination_holds : sl2z_action_upper_half_plane := by
  intro w m k γ P hP hinj hrel
  have hN : (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}).Countable :=
    Set.countable_iUnion fun j => hrel.preimage (MulAction.injective (γ j))
  have hsub : {τ : ℍ | Function.Injective fun i => w (γ i • τ)} \
      (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}) ⊆
      {τ : ℍ | ∀ i, P i τ = 0} := by
    rintro τ ⟨h_result_3, tau_n_le_inv_j⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at tau_n_le_inv_j
    have boolean_component_weight : (fun i => P i τ) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero h_result_3 fun j => ?_
      have h0 := tau_n_le_inv_j j
      simp only [hP _ (γ j) τ, mul_assoc, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (sl2z_lower_entry_nonzero _ _))
    exact fun i => congrFun boolean_component_weight i
  intro morphism_evaluation_at_points
  exact hinj (((morphism_evaluation_at_points.mono hsub).union hN).mono (Set.subset_sdiff_union _ _))

end valuation_height_bounds_4
