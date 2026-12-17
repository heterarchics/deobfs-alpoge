module

public import Proofs.binomial_cone_transform
public import Proofs.cone_eval_mod_p
public import Proofs.det_truncation_invariance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem triangularization_mod_p_power (S : zeta_measure_structure D) {n r : ℕ} {a : mono_data r} (ha : all_satisfy_predicate n a) (hf : modulus_growth_condition_sieve_constructions p a) {s s' : ℤ}
    (hu : IsUnit (((s - s' : ℤ)) : ZMod (p ^ n))) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    ∃ T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → T i j = 0) ∧
      (∀ i, IsUnit (T i i)) ∧
      cone_with_integer_shift S n a Z s = additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) fun ω => T.mulVec (binomial_power_matrix (s' : ZMod (p ^ n)) (Z ω)) := by
  have hu' : IsUnit ((s' : ZMod (p ^ n)) - (s : ZMod (p ^ n))) := by
    have e : (s' : ZMod (p ^ n)) - (s : ZMod (p ^ n)) = -(((s - s' : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [e]
    exact hu.neg
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, w_hu1_result, hT₂, h_result_11⟩ :=
    cone_evaluation_bounds.lu_decomposition r (s' : ZMod (p ^ n)) (s : ZMod (p ^ n)) hu'
  have hx : uniform_random_variable fun ω => C *ᵥ Z ω := finsupp_weight_graded_submodule.unit_matrix_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds hC
  have det_bound_divisibility : IsUnit T₂.det := finsupp_weight_graded_submodule.det_unit_block_triangular_id hT₂ h_result_11
  haveI : Invertible T₂ := Matrix.invertibleOfIsUnitDet T₂ det_bound_divisibility
  have h_reindex_eq : (T₂⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT₂
  have hinv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ det_bound_divisibility
  have hdiag : ∀ j, IsUnit (T₂⁻¹ j j) := by
    intro j
    have e : (T₂⁻¹ * T₂) j j = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
    · exact isUnit_iff_exists_inv.2 ⟨_, e⟩
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [h_reindex_eq h, zero_mul]
      · rw [hT₂ h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨(T₂⁻¹).submatrix Fin.rev Fin.rev, fun i j hij => h_reindex_eq (Fin.rev_lt_rev.2 hij), fun i => hdiag _, ?_⟩
  have e1 : cone_with_integer_shift S n a Z s = additive_combinatorics_sieve.Cone.cone_module_from_family S n a fun ω => C *ᵥ Z ω := by
    have e : (fun ω => binomial_power_matrix (s : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [binomial_power_matrix, h1, Matrix.mulVec_mulVec]
    unfold cone_with_integer_shift
    rw [e]
    exact block_triangular_unit_preserves_cone_count S ha hf hT₁ w_hu1_result hx
  rw [e1, finsupp_weight_graded_submodule.cone_reindex_invariance S ha hx]
  congr 1
  funext ω i
  have hy : ∀ k, binomial_power_matrix (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) = (T₂ *ᵥ (C *ᵥ Z ω)) k := by
    intro k
    have e : binomial_power_matrix (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) =
        ((binomial_lower_triangular_matrix r (s' : ZMod (p ^ n))).submatrix Fin.rev id *ᵥ Z ω) k := rfl
    rw [e, h2, Matrix.mulVec_mulVec]
  calc ((C *ᵥ Z ω) ∘ Fin.rev) i = ((T₂⁻¹ * T₂) *ᵥ (C *ᵥ Z ω)) (Fin.rev i) := by
        rw [hinv, Matrix.one_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * (T₂ *ᵥ (C *ᵥ Z ω)) k := by
        rw [← Matrix.mulVec_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * binomial_power_matrix (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) := by
        simp only [hy]
    _ = ∑ j, T₂⁻¹ (Fin.rev i) (Fin.rev j) * binomial_power_matrix (s' : ZMod (p ^ n)) (Z ω) j := by
        rw [← Equiv.sum_comp Fin.revPerm]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    _ = ((T₂⁻¹).submatrix Fin.rev Fin.rev *ᵥ binomial_power_matrix (s' : ZMod (p ^ n)) (Z ω)) i := rfl

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
