import Proofs.valuation_ring_surjectivity
import Proofs.elliptic_curve_good_reduction
import Proofs.geometric_connectedness_conjecture
import Proofs.proper_group_scheme_connected
import Proofs.scheme_section_evaluation_2

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory NumberField smooth_frame_approximation_height_bounds bounded_height_framework.gaussian_theta_transformations.Dual valuation_independence_main_theorems main_implication_framework

theorem main_theorem_a : elliptic_curve_representability := by
  intro K _ W _
  obtain ⟨A, c, θ, dim, hc, hθ⟩ := elliptic_curve_rational_point_existence_valuation_independence_main_theorems_3 K W
  refine ⟨⟨A.X, A.grp, A.proper, A.integral⟩, fun P x => c.solution_point_data P x, θ, dim, hθ, fun F _ P => ⟨c.local_ring_point_factorization_exists P, fun x h =>
    ⟨h.imp fun _ h => h.2.1, fun _ => h.smul c, fun σ => h.map c σ, fun E _ e i w => ⟨?_, fun v boolean_component_weight => ?_⟩⟩⟩⟩
  · exact (hc F _ x (h.imp fun _ h => h.2.1)).1 ⟨Additive.ofMul (Over.homMk P w), h⟩
  · subst boolean_component_weight
    obtain ⟨Q, -, hQ⟩ := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.nsmul_map_descent c e i (P := Over.homMk P w) h
    exact ⟨_, hQ⟩

theorem dual_span_set : fiber_product_existence_neron_group_law_main_theorems := fun K => ⟨⟨trivial_dual_over_field K, dual_tensor_product.trivial_dual_dim_zero, inferInstanceAs (IsIso (𝟙 _))⟩,
  fun A B => ⟨dual_tensor_product.finset_prod_x A B, fst _ _, snd _ _, dual_tensor_product.dual_tensor_dim_additive A B,
    by rw [lift_fst_snd]; infer_instance, inferInstance, inferInstance⟩⟩

theorem main_theorem_c_2 : geometrically_connected_conjecture := fun _ A _ _ _ _ ⟨φ⟩ =>
  matrix_quadratic_forms.geometrically_connected_from_proper_flat_matrix_quadratic_forms_2 (A := ⟨A.toOver, A.grp, A.proper, A.integral⟩) φ

theorem existence_number_field_dim (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : geometrically_integral_proper_over_spec K) (𝒩 : smooth_model_structure A (𝓞 K)), A.dim = g ∧ 𝒩.unique_extension_property_neron_model_extension_sets ∧ IsProper 𝒩.hom := by
  open dual_cube_root_28 in
  have hΔ : IsUnit weierstrass_curve_from_cube_root.Δ := by rw [weierstrass_curve_discriminant_one]; exact isUnit_one
  open dual_cube_root_28 in
  obtain ⟨E, c, -, dim, hc, -⟩ := elliptic_curve_rational_point_existence_valuation_independence_main_theorems_3 adjoin_cube_root_28 weierstrass_curve_over_field
  obtain ⟨M, j, char_coeff_map_range, -, pb, -⟩ := smooth_model_weierstrass_condition_instance _ _ E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h, p⟩ : ∃ (A : geometrically_integral_proper_over_spec dual_cube_root_28.adjoin_cube_root_28)
      (𝒩 : smooth_model_structure A (𝓞 dual_cube_root_28.adjoin_cube_root_28)), A.dim = g ∧ formal_smoothness 𝒩.hom ∧ IsProper 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, trivial_dual_morphism _ _, dual_tensor_product.trivial_dual_dim_zero, identity_is_formally_smooth, inferInstanceAs (IsProper (𝟙 _))⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h, p⟩ := ih
      have := 𝒩.smooth
      have s := (IsPullback.of_hasPullback A.toOver.hom E.X.hom).flip.paste_horiz pb
      rw [← 𝒩.isPullback.w] at s
      have top : IsPullback (pullback.lift _ _ ((Category.assoc _ _ _).trans s.w.symm)) (pullback.fst _ _)
          (pullback.fst 𝒩.hom M.space.hom) 𝒩.build_monic_poly := IsPullback.of_right (by rwa [pullback.lift_snd])
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback 𝒩.hom M.space.hom).flip
      have p' : IsProper (pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom) := inferInstance
      exact ⟨dual_tensor_product.finset_prod_x A ⟨E.X, E.grp, E.proper, E.integral⟩, ⟨_, pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom,
        inferInstance, inferInstance, inferInstance, _, top.paste_vert 𝒩.isPullback⟩,
        (dual_tensor_product.dual_tensor_dim_additive _ _).trans (congrArg₂ (· + ·) d dim),
        h.finset_prod_x (unit_discriminant_module_surjective (a := dual_cube_root_28.cube_root_28_integral) hΔ M), p'⟩
  exact ⟨_, inferInstance, A, 𝒩, d, h.formal_smoothness_pullback_lifting (.id_horiz _) 𝒩.isPullback.w, p⟩

theorem main_theorem_neron_group_law (law : base_change_over_spec) (red : geometrically_integral_conjecture) : existence_of_curves := fun g =>
  let ⟨K, _, A, 𝒩, d, n, p⟩ := existence_number_field_dim g
  let ⟨l, h, _⟩ := law K _ A 𝒩 n
  ⟨K, inferInstance, A, 𝒩, d, n, (red K A 𝒩 l p h).2⟩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
