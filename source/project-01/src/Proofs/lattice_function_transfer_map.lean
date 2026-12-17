import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.gaussian_class_analytic

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

namespace log_integral_estimates

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {Y : shimura_data_matrix_quadratic_forms g' k' Γ}
  {φ : Hom Y X}

theorem lattice_function_transfer (hφ : φ.isometry_reflects_lattice) {q : ℕ} {F : V (Fin g) → ℂ}
    (hF : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) : is_periodic_function_matrix_quadratic_forms Y.Ω Y.lattice q (F ∘ φ.real) := by
  obtain ⟨N, hN⟩ := φ.linear
  refine ⟨?_, fun l hl => funext fun a => ?_⟩
  · have h := structure_differentiable_at_zero.prod_2 Y.symm_implies (α := Unit) (W := fun _ => X.Ω) (fun _ => X.symm_implies) (l := fun _ => (q : ℝ))
      (G := fun _ => F) (fun _ => hF.1) (fun _ => φ.real) (fun _ => N) (fun _ a => hN a) (k := (q : ℝ))
      (fun a b => by simp [hφ.isometry a b])
    convert h using 1
    funext a
    simp
  · have e := congrFun (hF.2 _ (φ.lattice l hl)) (φ.real a)
    simp only [sqrt_eight_lambda_eta, Function.comp_apply, map_add] at e ⊢
    rw [← hφ.isometry (replace_form l) a, φ.real_replace_form_eq]
    exact e

theorem action_relation_preservation {σ : Γ} {n : ℕ} {a a' : pair_of_rational_vectors (Fin g')} (h : row_op_closed_property (Y.action σ) n a a') :
    row_op_closed_property (X.action σ) n (φ.bounded_degree_polynomial_representation_height_integrality_etal a) (φ.bounded_degree_polynomial_representation_height_integrality_etal a') := by
  unfold row_op_closed_property
  rw [← map_smul, ← map_smul]
  exact φ.action σ _ _ h

theorem function_relation_preservation {σ : Γ} {F F' : V (Fin g) → ℂ} (h : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') :
    conjugation_compatibility_matrix_quadratic_forms σ.1 (Y.action σ) (F ∘ φ.real) (F' ∘ φ.real) := by
  intro a
  obtain ⟨n, n₀, hn⟩ := h (φ.bounded_degree_polynomial_representation_height_integrality_etal a)
  refine ⟨n, n₀, fun a' m => ?_⟩
  simp only [Function.comp_apply, φ.real_replace_form_eq]
  exact hn _ (action_relation_preservation m)

theorem inner_product_preservation (hφ : φ.isometry_reflects_lattice) {σ : Γ} {b b' : V (Fin g')} (h : Y.equivariant_ratio_condition σ b b') :
    X.equivariant_ratio_condition σ (φ.real b) (φ.real b') := by
  intro r r₀ hr
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := h r r₀ hr
  exact ⟨κ, infinite_place_coefficient_data, fun F F' hF hF' c =>
    hκ _ _ (lattice_function_transfer hφ hF) (lattice_function_transfer hφ hF') (function_relation_preservation c)⟩

private theorem sym_single_right_component (x : V (Fin g')) (i : Fin g') :
    sym (replace_form ((Pi.single i 1, 0) : pair_of_rational_vectors (Fin g'))) x = x.2 i := by
  simp [sym, replace_form, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

private theorem sym_single_left_component (x : V (Fin g')) (i : Fin g') :
    sym (replace_form ((0, Pi.single i 1) : pair_of_rational_vectors (Fin g'))) x = -x.1 i := by
  simp [sym, replace_form, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

theorem membership_transfer_under_phi (hφ : φ.isometry_reflects_lattice) {x : V (Fin g')} (h : φ.real x ∈ X.lattice_from_period_matrix_abelian_variety_classification) :
    x ∈ Y.lattice_from_period_matrix_abelian_variety_classification := by
  obtain ⟨l, hl, e⟩ := (shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization (X := X)).1 h
  have key (a : pair_of_rational_vectors (Fin g')) : sym (replace_form a) x = cross_term_matrix (φ.bounded_degree_polynomial_representation_height_integrality_etal a) l := by
    rw [← hφ.isometry, φ.real_replace_form_eq, ← e, sym_via_eval]
  obtain ⟨m, hm⟩ : ∃ m : pair_of_rational_vectors (Fin g'), replace_form m = x := by
    refine ⟨(fun i => -cross_term_matrix (φ.bounded_degree_polynomial_representation_height_integrality_etal (0, Pi.single i 1)) l, fun i => cross_term_matrix (φ.bounded_degree_polynomial_representation_height_integrality_etal (Pi.single i 1, 0)) l), ?_⟩
    ext i
    · simp only [replace_form, Rat.cast_neg]
      rw [← key, sym_single_left_component, neg_neg]
    · simp only [replace_form]
      rw [← key, sym_single_right_component]
  refine (shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization (X := Y)).2 ⟨m, hφ.reflects m ?_, hm⟩
  have : replace_form (φ.bounded_degree_polynomial_representation_height_integrality_etal m) = replace_form l := by rw [← φ.real_replace_form_eq, hm, e]
  rw [is_injective_matrix_quadratic_forms this]
  exact hl

theorem predicate_equiv_under_map (ex : action_total_on_pairs) (un : lattice_action_equivariance) (hφ : φ.isometry_reflects_lattice) {b : V (Fin g')} :
    X.is_g_invariant_measurable (φ.real b) ↔ Y.is_g_invariant_measurable b := by
  refine ⟨fun h σ => ?_, fun h σ => inner_product_preservation hφ (h σ)⟩
  obtain ⟨b', hb'⟩ := ex _ _ _ Y σ b
  have hX : φ.real b - φ.real b' ∈ X.lattice_from_period_matrix_abelian_variety_classification :=
    ((un _ _ _ X σ).1 _ _ _ _ (inner_product_preservation hφ hb') (by rw [sub_self]; exact zero_mem _)).1 (h σ)
  have hY : b - b' ∈ Y.lattice_from_period_matrix_abelian_variety_classification := membership_transfer_under_phi hφ (by rwa [map_sub])
  exact ((un _ _ _ Y σ).1 _ _ _ _ hb' (by rw [sub_self]; exact zero_mem _)).2 hY

theorem preserve_linear_independence_under_map (hφ : φ.isometry_reflects_lattice) {r : ℕ} {ι : Type} {F : ι → V (Fin g) → ℂ}
    (h : X.form_even_nonvanishing_structure r F) : Y.form_even_nonvanishing_structure r fun l => F l ∘ φ.real := by
  obtain ⟨r₀, scaled_lambda, form, H, hH, lift_preserves⟩ := h
  refine ⟨r₀, scaled_lambda, fun l => lattice_function_transfer hφ (form l), ⟨H, hH, fun σ hσ => ?_⟩⟩
  obtain ⟨d, d₀, hd⟩ := lift_preserves σ hσ
  exact ⟨d, d₀, fun l => function_relation_preservation (hd l)⟩

theorem evaluation_equiv_under_map {ι : Type} {F : ι → V (Fin g) → ℂ} {b : V (Fin g')} {η : ℝ} :
    log_height_growth_bound (fun l => F l ∘ φ.real) b η ↔ log_height_growth_bound F (φ.real b) η := by
  simp only [log_height_growth_bound, Function.comp_apply, map_nsmul]

theorem norm_equiv_under_map (torus_section : lattice_torsion_normal_core) (uniform_exponent_for_power_equality_in_number_fields : lattice_scaling_hermitian_bounds) (hφ : φ.isometry_reflects_lattice) (i₀ : Γ.index ≠ 0)
    {b : V (Fin g')} (hb : Y.is_g_invariant_measurable b) (η : ℝ) : X.subquadratic_height_growth (φ.real b) η ↔ Y.subquadratic_height_growth b η := by
  refine ⟨fun h => ?_, fun h => ⟨h.1, fun r ι _ F hF => evaluation_equiv_under_map.1 (h.2 r ι _ (preserve_linear_independence_under_map hφ hF))⟩⟩
  obtain ⟨rat, zero, -⟩ := torus_section _ _ _ X 2 two_ne_zero even_two
  refine (uniform_exponent_for_power_equality_in_number_fields _ _ _ Y b η hb).1 2 (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) (fun l => cone_eval_at_scaled_point 2 X.Ω l ∘ φ.real) i₀
    (preserve_linear_independence_under_map hφ rat) (fun x => zero (φ.real x)) ?_
  exact evaluation_equiv_under_map.2 (h.2 2 _ _ rat)

end log_integral_estimates

theorem morphism_preserves_height_properties_via_composition : action_total_on_pairs → lattice_action_equivariance → lattice_torsion_normal_core → lattice_scaling_hermitian_bounds → log_integral_estimates := by
  intro ex un torus_section uniform_exponent_for_power_equality_in_number_fields g k Γ X g' k' Y φ b hφ
  exact ⟨log_integral_estimates.predicate_equiv_under_map ex un hφ, fun i₀ hb η => log_integral_estimates.norm_equiv_under_map torus_section uniform_exponent_for_power_equality_in_number_fields hφ i₀ hb η⟩

end matrix_quadratic_forms_2.height_approximation_main
