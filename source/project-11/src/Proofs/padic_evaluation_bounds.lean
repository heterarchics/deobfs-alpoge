module

public import Proofs.coprime_matrix_submodule
import Proofs.step_function_structure

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace euclidean_step_telescoping_bounds
open adelic_structure matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation
variable {A : adelic_structure} (ℓ : Nat.Primes)

theorem step_bound_inequality_euclidean_step_telescoping_bounds {z : A.M.F} (hz : A.finite_step_range_condition z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.power_2 (j * q) (A.map_stab ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.power_2 (R * q) ((A.pl ℓ).step_function_map ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.map_stab ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.approx_dual_basis ℓ S).1.1
  have lub := ((A.pl ℓ).range_finite_x _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, power_additive_equiv _ _ (mem _),
    shift_le_iff _ ((A.pl ℓ).T.power_in_span _ _ (mem _)) ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map _).pt.2)]
  refine le_trans ((shift_le_iff _ (mem _) (mem _)).2 ((A.map_stab ℓ).mono step)) ?_
  rwa [A.uniform_avg_eq]

theorem mapped_evaluation_bound {z : A.M.F} (hz : A.finite_step_range_condition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.map_stab ℓ (singletons_iInf fun j : Fin e => z.step (R - j))).map (pair_to_monomial_matrix (u, u') e) ≤
      (A.pl ℓ).T.power_2 (R * padicValInt ℓ u) ((A.pl ℓ).step_function_map ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine single_col_in_submodule (i := ()) fun j => submodule_scalar_mul_closure (a := u ^ (j : ℕ)) (step_bound_inequality_euclidean_step_telescoping_bounds ℓ hz _ R j ?_) _
  rw [lattice_map_diag] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.map_stab ℓ (z.step (R - j))).1 :=
    sub_comap_pi_mem_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.cross_rel ℓ _ (A.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact submodule_map_smul_matrix_membership coord _

variable {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem evaluation_bound_with_padic_valuation (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (v : Fin k) (e : ℕ) :
    (A.map_stab ℓ (E.step_infimum_submodule e)).map (pair_to_monomial_matrix p e) ≤ (A.pl ℓ).T.power_2 (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).step_function_map ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.step_infimum_submodule e ≤ mapped_sub (matrix_to_companion_matrix (E.degree_shifted_map v) e) (singletons_iInf fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [mapped_sub, map_gl_matrix_embedding, ← E.cast]
    exact iInf_le _ v
  refine (sub_map_mono _ ((A.map_stab ℓ).mono le)).trans ?_
  rw [lattice_map_of_inverse ℓ (adjugate_matrix_product_is_identity (E.one v) e), sub_map_map, matrix_map_vec_mul]
  exact mapped_evaluation_bound ℓ (E.fin v) (euclidean_value_nonzero E hp v) _ _ e

theorem main_inequality_padic (d : entropy_structure A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.map_stab ℓ S).map t ≤ (A.pl ℓ).T.power_2 ϑ n.pt.1) :
    ϑ * finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) - A.local_weight_at_prime ℓ (mapped_sub t S) n ≤ A.local_relative_measure ℓ t S := by
  obtain ⟨pure, rk⟩ := A.approx_dual_basis ℓ (mapped_sub t S)
  have low := limit_upper_bound_shift_lift_convexity (φ := 0) pure (eval_of_le_member_in_le ϑ n.pt.2) (h.trans_eq (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).symm)
    (by rw [neg_zero, shift_zero_eq_id_shift_lift_convexity pure.1]; exact A.base_change_map_commute ℓ t S) (smith_invariant_finite_of_valuation_finite ℓ (d.summable t S hS))
  have shift := limit_shift_by_phi pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, top_index, (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (A.base_change_map_commute ℓ t S), ENNReal.toReal_zero] at low
  rw [local_weight_at_prime, local_relative_measure]
  linarith

theorem specific_volume_bound_with_padic_valuation (d : entropy_structure A) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).step_mean) * padicValInt ℓ (E.u v p) * finite_strict_complete_distance.log_cubed_bound (mapped_sub (pair_to_monomial_matrix p e) (E.step_infimum_submodule e)) -
      A.local_weight_at_prime ℓ (mapped_sub (pair_to_monomial_matrix p e) (E.step_infimum_submodule e)) ((A.pl ℓ).scale_selection ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.local_relative_measure ℓ (pair_to_monomial_matrix p e) (E.step_infimum_submodule e) := by
  refine main_inequality_padic ℓ d (mass_le_height_of_z_bound _ E.fin e) ((evaluation_bound_with_padic_valuation ℓ E hp v e).trans_eq ?_)
  rw [theory_with_continuous_lub.via_negation, ← power_additive_equiv _ _ ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map _).pt.2), step_function_structure_entropy_decomposition_determinant.mass_smul, NNReal.coe_natCast]
  congr 1
  ring

theorem bilinear_form_logarithmic_bound (u : ℤ) (y z : A.M.F) :
    |A.local_log_bilinear_form ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (norm_from_origin z.shift_by_neg_mean * norm_from_origin y.shift_by_neg_mean) := by
  have h := (A.pl ℓ).busemann_b_abs_bound y ((A.pl ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z))
  rw [theory_with_continuous_lub.norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure, NNReal.coe_natCast] at h
  rw [local_log_bilinear_form, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant
