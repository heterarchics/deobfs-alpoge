import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.equiv_positive_definite
import Proofs.nilpotent_norm_bounds
import Proofs.symplectic_bilinear_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic K K.P Filter Matrix

theorem quadratic_growth_bound_diophantine_approximation_and_covering (D : data_bundle_almost_complex_lattice_automorphic) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : vec_2 D.n ℝ, ∀ i j, |D.real_quadratic_operator y i j| ≤ K * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := almost_complex_lattice_automorphic.group_action_analytic_solution.bilinear_symplectic_bounds.ad_bounded_bilinear_symplectic_bounds D.L
  set f := LinearMap.toContinuousLinearMap (transpose_relation D.L ℝ).mulVecLin
  refine ⟨‖f‖ * (1 + 2 * C ^ 2), by positivity, fun y i j => ?_⟩
  set e : vec_2 D.n ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, Pi.single_apply, hk]
  have embed_torsion : D.real_quadratic_operator y *ᵥ e = -(f (e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)))) := by
    have twist_map : ∀ v, f v = transpose_relation D.L ℝ *ᵥ v := fun v => by simp [f]
    rw [twist_map, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  set w : vec_2 D.n ℝ := e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))
  have hw : ‖w‖ ≤ 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by
    have a1 := hC y e
    have a2 := hC y (ad D.L ℝ y *ᵥ e)
    calc ‖w‖ ≤ ‖e‖ + ‖(2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))‖ := norm_add_le _ _
      _ = ‖e‖ + 2 * ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 + 2 * (C * ‖y‖ * (C * ‖y‖ * 1)) := by
          gcongr
          calc ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ ≤ C * ‖y‖ * ‖ad D.L ℝ y *ᵥ e‖ := a2
            _ ≤ C * ‖y‖ * (C * ‖y‖ * 1) := by
                gcongr
                exact a1.trans (by gcongr)
      _ = 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by ring
  have m1 : D.real_quadratic_operator y i j = (D.real_quadratic_operator y *ᵥ e) i := by simp [e, mulVec_single_one]
  calc |D.real_quadratic_operator y i j| = ‖(D.real_quadratic_operator y *ᵥ e) i‖ := by rw [m1, Real.norm_eq_abs]
    _ ≤ ‖D.real_quadratic_operator y *ᵥ e‖ := norm_le_pi_norm _ i
    _ = ‖f w‖ := by rw [embed_torsion, norm_neg]
    _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2 :=         by
        have q : (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2         - (1 + 2 * C ^ 2 * ‖y‖ ^ 2) =
            2 * ‖y‖ + ‖y‖ ^ 2 + 2 * C ^ 2 + 4 * (C       ^ 2 * ‖y‖) := by ring
        have q_bracket_bound : (0 : ℝ) ≤ C ^ 2 * ‖y‖ := by positivity
        have pm_identity : 1 + 2 * C ^ 2 * ‖y‖ ^ 2 ≤ (1 +    2 * C ^ 2) * (1 + ‖y‖) ^ 2 := by
          nlinarith [norm_nonneg y, sq_nonneg ‖y‖,       sq_nonneg C]
        exact (mul_le_mul_of_nonneg_left pm_identity (norm_nonneg f)).trans (le_of_eq (by ring))

theorem recursive_sequence_identity {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem function_property_preservation {F : ℕ → ℕ} (g : fast_growing_structure F) : prop_holds_diophantine_approximation_and_covering_5 (iterate_99 F) := by
  intro D R b h l
  have := bounded_equivalence_extension.sc_from_ack_two holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  have B : growth_param_conditions (A 200 R) := (sc_from_ack_two h.1).f_preserves_bound 200
  have lambda_slope : A 1 (A 200 R) ≤ b := (recursive_sequence_identity 200).trans_le ((A_9i_le_iterated_F g R (j := 201) (i := 0) (k := 99)).trans (iterate_bound_by_threshold g l))
  have d : derivation_eval_structure (A 200 R) fun u : ℝ => (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ u * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.real_quadratic_operator y *ᵥ x)) ∧
      (∀ i j, |D.real_quadratic_operator y i j| ≤ u * (1 + ‖y‖) ^ 2) ∧ ∀ a, N.is_good_transform D a → ∀ i j, |a i j| ≤ u * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧
      ‖D.y₀‖ ≤ u ∧ ∀ x : vec_2 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ u * ‖D.pm D.y₀ *ᵥ unit_conjugate x‖ := predicate_approximation_truncation (sc_from_ack_two h.1) 200
  obtain ⟨K1, -, h1⟩ := almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure.low D
  obtain ⟨K2, -, h2⟩ := quadratic_growth_bound_diophantine_approximation_and_covering D
  obtain ⟨base_case_prop, -, h3⟩ := almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure.matrix_eq_entrywise D
  obtain ⟨finite_cover_by_lifts, -, h5⟩ := almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter.norm_bound_for_cubic_nilpotent (D := D)
  refine asymptotic_relation_real_one_dim B d ?_ lambda_slope
  filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop K2, eventually_ge_atTop base_case_prop, eventually_ge_atTop ‖D.y₀‖,
    eventually_ge_atTop finite_cover_by_lifts] with u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero u4 h_snd_bound
  refine ⟨fun y hy => ⟨fun x => ?_, fun i j => (h2 y i j).trans (by gcongr), fun a ha i j => ?_⟩, u4, fun x hx => ?_⟩
  · exact (h1 y hy x).trans (mul_le_mul_of_nonneg_right (by gcongr) (almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure.twisted_form_nonneg hy x))
  · exact (h3 a ha y hy i j).trans (mul_le_mul_of_nonneg_right triple_product_of_t_minus_one_is_zero (by positivity))
  · exact (h5 x hx).trans (mul_le_mul_of_nonneg_right h_snd_bound (norm_nonneg _))

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
