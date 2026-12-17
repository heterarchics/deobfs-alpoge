import Proofs.rational_solution_lift_forms
import Proofs.lattice_basis_function

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K galois_stabilizer_spec Matrix CategoryTheory

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {g k N m : ℕ} (X : abelian_variety_structure_matrix_quadratic_forms A σ g k N m)

namespace abelian_variety_structure_matrix_quadratic_forms

noncomputable def exp_linear_map : V (Fin g) →+ valuation_ring_structure A σ :=
  .mk' (fun x => X.exp (X.linear *ᵥ affine_transform X.Ω x)) fun a b => by rw [omega_form_additive, mulVec_add, map_add]

private def coeff_in_W_of_sum_mem : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) :=
  let c := X.lift_coefficient_tuple
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem exp_map_surjective : Function.Surjective X.exp_linear_map := fun Q => by
  obtain ⟨v, rfl⟩ := X.schematization_data_2.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]; rfl⟩

theorem exp_map_kills_scaled_vector (l) : X.exp_linear_map ((k : ℝ) • lattice_span l) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion X.Ω (Sum.elim l.1 l.2)).symm⟩

theorem modular_form_even_weight (l) : periodic_eigenform_structure (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.complex_analytic_subalgebra_discriminant_fiber_algebra l, fun v => X.periodic l _ (Eq.trans (congrArg X.exp_linear_map (by ext <;> simp [lattice_span] <;> ring))
    (X.exp_map_kills_scaled_vector (2 • v)))⟩

theorem map_eq_exp_iff_form_relation {R : Type} [Field R] (ψ : R →+* ℂ) {i : K →+* R} (hi : ψ.comp i = σ) {P : valuation_ring_structure A i} {y : Fin m → R}
    (h : X.lift_coefficient_tuple.lifts_to P.additive_spec_hom_left_component y) (x) : valuation_ring_structure.map A ψ hi P = X.exp_linear_map x ↔ residue_pair_def ψ y (X.form · x) := by
  have k : X.coeff_in_W_of_sum_mem.tale_point_data (valuation_ring_structure.map A ψ hi P).hom.left fun l => ψ (y l) := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map X.coeff_in_W_of_sum_mem ψ h
  refine ⟨fun e => ?_, fun ⟨κ, infinite_place_coefficient_data, e⟩ => vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext X.coeff_in_W_of_sum_mem
    ((vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul X.coeff_in_W_of_sum_mem k).2 ⟨Units.mk0 κ infinite_place_coefficient_data, e⟩) (X.variable_inclusion_map_substitution_polynomial_construction x)⟩
  rw [e] at k
  obtain ⟨u, hu⟩ := (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul X.coeff_in_W_of_sum_mem k).1 (X.variable_inclusion_map_substitution_polynomial_construction x)
  exact ⟨u, u.ne_zero, hu⟩

theorem projective_module_dual_section {R : Type} [Field R] {i : K →+* R} (P : valuation_ring_structure A i) : ∃ y, X.lift_coefficient_tuple.lifts_to P.additive_spec_hom_left_component y :=
  X.coeff_in_W_of_sum_mem.local_ring_point_factorization_exists P.additive_spec_hom_left_component

private theorem witness_nonzero (x) : (X.form · x) ≠ 0 := fun z => by
  obtain ⟨l, -, u, -⟩ := X.variable_inclusion_map_substitution_polynomial_construction x
  exact u.ne_zero (congrFun z l)

private theorem exp_map_eq_iff_forms_proportional (x y) : X.exp_linear_map x = X.exp_linear_map y ↔ ∃ c : ℂ, (X.form · x) = c • (X.form · y) := by
  have k : X.coeff_in_W_of_sum_mem.tale_point_data (X.exp_linear_map y).hom.left (X.form · y) := X.variable_inclusion_map_substitution_polynomial_construction y
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext X.coeff_in_W_of_sum_mem (X.variable_inclusion_map_substitution_polynomial_construction x) ((vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul X.coeff_in_W_of_sum_mem k).2
    ⟨Units.mk0 c (left_ne_zero_of_smul (e ▸ X.witness_nonzero x)), e⟩)⟩
  rw [← e] at k
  obtain ⟨u, hu⟩ := (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul X.coeff_in_W_of_sum_mem k).1 (X.variable_inclusion_map_substitution_polynomial_construction x)
  exact ⟨u, hu⟩

theorem lattice_form_decomposition (N₀ : N ≠ 0) (hN : Even N) : ∃ f Λ, theta_structure_matrix_quadratic_forms f Λ ∧ (∀ x, affine_transform X.Ω x ∈ Λ ↔ X.exp_linear_map x = 0) ∧
    ∀ x, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • f (affine_transform X.Ω x) := by
  choose f hf e using X.complex_analytic_subalgebra_discriminant_fiber_algebra
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  have value (x) : (X.form · x) = ex ((N : ℂ) ^ 2 * (cast_to_complex x.1 ⬝ᵥ affine_transform X.Ω x)) • fun l => f l (affine_transform X.Ω x) :=
    funext fun l => by simpa using e l x
  have diff : Differentiable ℂ fun z l => f l z := differentiable_pi.2 hf
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.finite_rank_spanning_set b)
  let B : (Fin m → ℂ) →L[ℂ] (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ) := (of C).mulVecLin.toContinuousLinearMap
  have comp : discrete_gaussian_lattice N X.Ω = B ∘ fun z l => f l z := funext fun z => by
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    refine smul_right_injective _ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero ((N : ℂ) ^ 2 * (cast_to_complex x.1 ⬝ᵥ affine_transform X.Ω x))) ?_
    beta_reduce
    rw [← X.symm_implies.gaussian_power_formula, Function.comp_apply, ← map_smul, ← value]
    funext b
    rw [ring_automorphism_lifting.K.to_int_finsupp, ← theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies, ← congrFun (hC b) x]
    simp [B, mulVec, dotProduct]
  refine ⟨fun z l => f l z, (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).ker, ⟨diff, fun z o => ?_, fun z t c h => ?_,
    fun z w => ?_, R '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image R.continuous, fun z => ?_⟩,
    fun _ => Iff.rfl, fun x => ⟨_, approximation_hypotheses_valuation_definitions.exp_complex_nonzero _, value x⟩⟩
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    exact X.witness_nonzero x (by rw [value, o, smul_zero])
  · refine (module_property_of_basis_function X.symm_implies hN N₀).fderiv_condition z t c ?_
    rw [comp, fderiv_comp z B.differentiableAt (diff z), B.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]
    rfl
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    obtain ⟨y, rfl⟩ := hR ▸ R.surjective w
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Iff.trans ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ?_⟩ (X.exp_map_eq_iff_forms_proportional x y).symm
    · exact ⟨_, by rw [value, value y, h, smul_smul, smul_smul, div_mul_cancel₀ _ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)]⟩
    · rw [value, value y, smul_smul, ← eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), smul_smul] at h
      exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := R.surjective z
    have p : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    obtain ⟨a, rfl⟩ : ∃ a', (k : ℝ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨R ((k : ℝ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · rw [← map_sub, hR, ← smul_sub]
      refine Eq.trans (congrArg (fun y => X.exp_linear_map ((k : ℝ) • y)) ?_) (X.exp_map_kills_scaled_vector (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      ext i <;> simp [lattice_span]

end abelian_variety_structure_matrix_quadratic_forms

end matrix_quadratic_forms_2
