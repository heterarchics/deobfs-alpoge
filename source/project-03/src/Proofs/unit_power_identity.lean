module

public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

private lemma unit_power_product_identity {k : Type} [Field k] (𝒮 : graded_ring_data k) (p : ℕ) (t : kˣ) :
    ((t : k) ^ 𝒮.graded_degree) ^ 𝒮.rank * ((t : k) ^ 𝒮.helper_composition_qt) ^ (𝒮.dim + 𝒮.rank) *
      ((t : k) ^ 𝒮.degree_field) ^ p * ((t : k) ^ 𝒮.dim_nat) ^ (p * 𝒮.dim) =
      (t : k) ^ 𝒮.action_2 p := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht, graded_ring_data.action_2]
  congr 1
  push_cast
  ring

theorem consequence_of_preliminary_hypotheses : frobenius_lift_consequence := by
  intro hS hE hU p _ k _ _ _ 𝒮 𝒜 P hP t z l f
  have hk : Function.Injective (algebraMap k 𝒜.Gen) := (algebraMap k 𝒜.Gen).injective
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap hk p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.polynomial_dual_number_geometry.injective p
  obtain ⟨δ₀, chosen_elem, h_delta_zero_bound, hδ₀, hfr, coefficients_realizable_as_mvpolynomials⟩ := hP.1
  refine map_injective (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) 𝒜.cochain_map_injective ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_C]
  refine hU p k 𝒮 𝒜.Gen 𝒜.gen _ l f _ _ hP.1 (𝒜.jacobian_coord_is_unit f) fun δ ϖ hδ hϖ => ?_
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨δ', h_delta_prime_bound, complex_sign_to_zmod2, h_bound_90⟩ := hS p _ _ _ _ _ _ _ _ 𝒜.gen.polynomial_dual_number_geometry 𝒜.filtered_subalgebra_def
    (𝒜.graded_unit_scaling_alg_hom t).tomorphism_of_descent_data (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
    (algebraMap k 𝒜.Gen z) δ ϖ (fun d v boolean_component_weight => by rw [(𝒜.graded_unit_scaling_alg_hom t).h_degree_bound_43 d v boolean_component_weight, hunit]) hϖ
  have homogeneous_form_eval_diophantine_approximation_main_2 := hE p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒜.gen.polynomial_dual_number_geometry 𝒜.gen.polynomial_dual_number_geometry (𝒜.graded_unit_scaling_alg_hom t).tomorphism_of_descent_data
    𝒜.gen.dual_number_component_extraction 𝒜.gen.dual_number_component_extraction _ _ _ _ (𝒜.gen.comm_ring_polynomial_derivative_structure f) δ₀ (chosen_elem f) (h_delta_zero_bound f) δ' ϖ l.1 l.2
    𝒜.gen.unit_valued_at_one (𝒜.graded_unit_scaling_alg_hom t).compatible hδ₀ (hfr f) h_delta_prime_bound h_bound_90
  have key : (eval fun i => δ (algebraMap 𝒮.Base 𝒜.gen.poly_system_type (𝒮.frame f i))).comp
      ((map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)).comp
        (eval₂Hom (C.comp ((𝒜.graded_unit_scaling_alg_hom t).grading_aut : 𝒮.Red →+* 𝒮.Red))
          fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p))) =
      (eval₂Hom (𝒜.graded_unit_scaling_alg_hom t).map_coeff_addHom
        fun i => δ' (algebraMap 𝒮.Base 𝒜.gen.poly_system_type (𝒮.frame f i))).comp
        (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · simp [(𝒜.graded_unit_scaling_alg_hom t).coord_map]
    · simp [complex_sign_to_zmod2 _ (𝒜.frame_in_filtered_alg f i), 𝒜.gen.base_eq_coord, Algebra.smul_def]
  have h1 := RingHom.congr_fun key (P l f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h1
  rw [h1, show map _ (P l f) = _ from coefficients_realizable_as_mvpolynomials l f, homogeneous_form_eval_diophantine_approximation_main_2, (𝒜.graded_unit_scaling_alg_hom t).det_constraint,
    𝒜.gen.base_eq_coord, (𝒜.graded_unit_scaling_alg_hom t).coord_map,
    (𝒜.graded_unit_scaling_alg_hom t).h_grade_action _ _ (𝒮.jacobian_grade f), map_smul,
    Algebra.smul_def, ← unit_power_product_identity]
  simp only [RingHom.coe_coe, AlgHom.commutes, map_mul, map_pow]
  ring

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
