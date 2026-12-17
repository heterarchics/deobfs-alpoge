module
public import Proofs.lifted_resultant_frobenius
public import Proofs.evaluation_continuity_lipschitz
public import Proofs.section_evaluation_lattice
public import Proofs.lattice_step_integrals
public import Proofs.step_integral_lattice
public import Proofs.joint_measure_shifts
public import Proofs.lattice_eval_orthogonal

@[expose] public section

open Polynomial Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (f g : (ZMod p)[X]) (hfg : IsCoprime f g)
  (hδ : 1 ≤ max_nat_degree f g)

theorem step_commutes_with_transform (ξ : linear_recurrence_and_polynomial_bounds p M) (a : ℝ) :
    (shift_action_on_module f g hfg hδ ξ).step a = shift_map_def f g hfg hδ (ξ.step a) := by
  simp [shift_action_on_module]

theorem endpoint_commutes_with_transform (ξ : linear_recurrence_and_polynomial_bounds p M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    (shift_action_on_module f g hfg hδ ξ).support_pair s = ξ.support_pair (lifted_one_point_eval f g s) := by
  ext a
  simp only [martingale_type_via_monotone_linear_growth.support_pair, step_commutes_with_transform]
  rfl

theorem total_mass_bound_under_transform (ξ : linear_recurrence_and_polynomial_bounds p M) :
    (shift_action_on_module f g hfg hδ ξ).residual_half_max ≤ (max_nat_degree f g : ℝ≥0∞) * ξ.residual_half_max := by
  simp only [martingale_type_via_monotone_linear_growth.residual_half_max, step_commutes_with_transform]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun a => shift_map_norm_bound f g hfg hδ _

theorem property_preserved_under_transform_coprime_polynomial_existence {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) : (shift_action_on_module f g hfg hδ ξ).martingale_integrable :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ) (total_mass_bound_under_transform f g hfg hδ ξ)

theorem bound_under_transform {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) : (shift_action_on_module f g hfg hδ ξ).sup_value ≤ max_nat_degree f g * ξ.sup_value := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ)
    (total_mass_bound_under_transform f g hfg hδ ξ)
  simpa [martingale_type_via_monotone_linear_growth.sup_value, ENNReal.toReal_mul] using h

theorem norm_inequality_with_scaled_point {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (z : M.F) :
    (lifted_resultant_count f g s : ℝ) * martingale_type_via_monotone_linear_growth.lipschitz_extension (lifted_one_point_eval f g s) z ξ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s ((lifted_resultant_count f g s : ℝ≥0) • z) (shift_action_on_module f g hfg hδ ξ) := by
  have hl := evaluation_continuity_lipschitz.kernel_integrable_evaluation_continuity_lipschitz ξ (lifted_one_point_eval f g s) z
  have hr := evaluation_continuity_lipschitz.kernel_integrable_evaluation_continuity_lipschitz (shift_action_on_module f g hfg hδ ξ) s ((lifted_resultant_count f g s : ℝ≥0) • z)
  have key : ∀ a, step_function_structure_entropy_decomposition_determinant.step_character_difference (fun S => (lifted_resultant_count f g s : ℝ) * type_c.lipschitz_extension (lifted_one_point_eval f g s) z S) ξ a =
      (lifted_resultant_count f g s : ℝ) * step_function_structure_entropy_decomposition_determinant.step_character_difference (type_c.lipschitz_extension (lifted_one_point_eval f g s) z) ξ a := by
    intro a
    simp only [step_function_structure_entropy_decomposition_determinant.step_character_difference]
    split_ifs <;> ring
  have hl' : Integrable (step_function_structure_entropy_decomposition_determinant.step_character_difference (fun S => (lifted_resultant_count f g s : ℝ) * type_c.lipschitz_extension (lifted_one_point_eval f g s) z S) ξ) :=
    (hl.const_mul (lifted_resultant_count f g s : ℝ)).congr (ae_of_all _ fun a => (key a).symm)
  have htop : (lifted_resultant_count f g s : ℝ) * type_c.lipschitz_extension (lifted_one_point_eval f g s) z (⊤ : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M) =
      type_c.lipschitz_extension s ((lifted_resultant_count f g s : ℝ≥0) • z) (⊤ : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M) := by
    rw [evaluation_continuity_lipschitz.local_degree_top_eq_value, evaluation_continuity_lipschitz.local_degree_top_eq_value, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
    simp
  unfold martingale_type_via_monotone_linear_growth.lipschitz_extension
  rw [← step_function_structure_entropy_decomposition_determinant.scalar_multiplication_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.integral_represents hl', step_function_structure_entropy_decomposition_determinant.integral_represents hr]
  refine integral_mono hl' hr fun a => ?_
  have h1 := shift_map_seminorm_inequality f g hfg hδ (ξ.step a) s z
  simp only [step_function_structure_entropy_decomposition_determinant.step_character_difference, step_commutes_with_transform]
  split_ifs <;> linarith

include hfg hδ in
theorem linear_combination_nonzero_at_one_point (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : linear_combination_at_point t (map_poly_to_extension f) (map_poly_to_extension g) ≠ 0 := by
  intro h0
  have hc : IsCoprime (map_poly_to_extension f) (map_poly_to_extension g) := hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
  have hF : (map_poly_to_extension f).natDegree = f.natDegree := natDegree_map _
  have hG : (map_poly_to_extension g).natDegree = g.natDegree := natDegree_map _
  have total_coeff_degree : (map_poly_to_extension f).natDegree = 0 ∧ (map_poly_to_extension g).natDegree = 0 := by
    induction t using OnePoint.rec with
    | infty =>
      have k_nonneg : map_poly_to_extension f = 0 := h0
      rw [k_nonneg] at hc ⊢
      exact ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hc)⟩
    | coe w =>
      have k_nonneg : map_poly_to_extension g - C w * map_poly_to_extension f = 0 := h0
      have h_option_equiv_eq : map_poly_to_extension g = C w * map_poly_to_extension f := sub_eq_zero.1 k_nonneg
      have hu : IsUnit (map_poly_to_extension f) := hc.isUnit_of_dvd' (dvd_refl _) ⟨C w, by rw [h_option_equiv_eq, mul_comm]⟩
      have rational_in_zmultiples_implies_zero := natDegree_eq_zero_of_isUnit hu
      refine ⟨rational_in_zmultiples_implies_zero, ?_⟩
      rw [h_option_equiv_eq]
      exact Nat.le_zero.1 (rational_in_zmultiples_implies_zero ▸ natDegree_C_mul_le w _)
  have : max_nat_degree f g = 0 := by
    unfold max_nat_degree
    rw [← hF, ← hG, total_coeff_degree.1, total_coeff_degree.2]
    rfl
  omega

include hfg hδ in
theorem fiber_of_crt_reconstruct_map_is_finite (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : (lifted_one_point_eval f g ⁻¹' {t}).Finite := by
  have hq := linear_combination_nonzero_at_one_point f g hfg hδ t
  refine (((Polynomial.finite_setOf_isRoot hq).image ((↑) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p → OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))).insert
    OnePoint.infty).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    have hs' : slope_to_one_point ((map_poly_to_extension f).eval v) ((map_poly_to_extension g).eval v) = t := hs
    show (linear_combination_at_point t (map_poly_to_extension f) (map_poly_to_extension g)).IsRoot v
    induction t using OnePoint.rec with
    | infty =>
      unfold slope_to_one_point at hs'
      split_ifs at hs' with h
      · exact h
      · exact absurd hs' (OnePoint.coe_ne_infty _)
    | coe w =>
      unfold slope_to_one_point at hs'
      split_ifs at hs' with h
      · exact absurd hs' (OnePoint.infty_ne_coe _)
      · have hw : (map_poly_to_extension g).eval v / (map_poly_to_extension f).eval v = w := OnePoint.coe_injective hs'
        show (map_poly_to_extension g - C w * map_poly_to_extension f).eval v = 0
        rw [eval_sub, eval_mul, eval_C, ← hw, div_mul_cancel₀ _ h, sub_self]

include hfg hδ in
theorem crt_reconstruct_map_tendsto_cofinite : Tendsto (lifted_one_point_eval f g) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun t => fiber_of_crt_reconstruct_map_is_finite f g hfg hδ t

theorem inner_product_invariant_under_shift_action (ξ : linear_recurrence_and_polynomial_bounds p M) (u : M.F) :
    inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) (shift_action_on_module f g hfg hδ ξ) = inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) ξ := by
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have h1 := martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u) (shift_action_on_module f g hfg hδ ξ)
  have h2 := (martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u) ξ).comp (crt_reconstruct_map_tendsto_cofinite f g hfg hδ)
  simp only [endpoint_commutes_with_transform, martingale_type_via_monotone_linear_growth.principal_projection_identity, Function.comp_def] at h1 h2
  exact tendsto_nhds_unique h1 h2

theorem norm_invariant_under_shift_action (ξ : linear_recurrence_and_polynomial_bounds p M) : norm_from_origin (shift_action_on_module f g hfg hδ ξ) = norm_from_origin ξ := by
  unfold shift_action_on_module
  exact (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ ξ).2

end spectral_character_approximation.coprime_polynomial_existence
