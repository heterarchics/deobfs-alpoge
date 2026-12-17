module
public import Proofs.kahler_differential_scheme_3
public import Proofs.height_extension_invariance_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module V_structure

attribute [-instance] V_structure.adjoinRoot_charZero

theorem opaque_main_result_from_stalk_hypotheses (field_ext_intro : all_stalks_regular) (h_intro_var_17 : stalk_finite_generation_ideal_factorization) :
    is_regular_embedding vanishing_ideal_sheaf_data :=
  fun y => ⟨field_ext_intro y, h_intro_var_17 y⟩

private theorem nonneg_bounded_height_framework {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private theorem discriminant_log_nonneg_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem main_theorem_with_many_hypotheses_kahler_differential_scheme_theory (h_witness_77 : is_regular_embedding vanishing_ideal_sheaf_data)
    (h_intro_4 : ∀ i,
      instance_kahler_differential_scheme_theory_2.ideal_sheaf_vanishing_condition vanishing_ideal_sheaf_data 0 (kaehler_differential_section i))
    (h_param_8 : valuation_bound_for_number_field_elements) (h_approx_update : existence_of_point_with_prescribed_residue) (h_extra_31 : coordinate_membership_from_residue_kahler_differential_scheme_theory_2)
    (eval_linear_fiber_at_infinity : ∀ (F : Type) [Field F] [Algebra ℚ F] (P : instance_kahler_differential_scheme_theory_2.pointed_stalk_hom F)
      (s : instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ instance_kahler_differential_scheme_theory_2.K s = second_coordinate_kahler_differential_scheme_theory →
      P.iso ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ vanishing_ideal_sheaf_data.support)
    (hRoot : monic_polynomial_vanishing_on_closeds) (component_weight_3 : log_height_pair_eq_log_height_one_kahler_differential_scheme_theory_2) (h_intro_49 : height_discriminant_monotone_in_extension_kahler_differential_scheme_theory_2) :
    implication_prop_kahler_differential_scheme_theory := by
  intro hV ε hε d
  set ε' : ℝ := ε / (1 + ε) with hε'
  have one_plus_eps_pos : (0 : ℝ) < 1 + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε one_plus_eps_pos
  have h_eps_identity : 1 - ε' = 1 / (1 + ε) := by rw [hε']; field_simp; ring
  obtain ⟨Z, C, morphism_evaluation_at_points, hB⟩ :=
    hV ℚ instance_kahler_differential_scheme_theory_2 vanishing_ideal_sheaf_data h_witness_77 0 1 kaehler_differential_section h_intro_4 d ε' hε'0
  obtain ⟨f, hfm, hf⟩ := hRoot Z morphism_evaluation_at_points
  refine ⟨max ((1 + ε) * C) (valuation_height_bounds_4.poly_height f + Real.log 2), ?_⟩
  intro F _ _ total_coeff_degree x hx0 hx1
  obtain ⟨P, s, hs, hPx⟩ := h_approx_update F x
  set L := IntermediateField.adjoin ℚ {x}
  set ξ : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ with h_xi_def
  have hξ : algebraMap L F ξ = x := rfl
  have xi_ne_zero : ξ ≠ 0 := fun h => hx0 (by rw [← hξ, h, map_zero])
  have h_val_bound_8 : ξ ≠ 1 := fun h => hx1 (by rw [← hξ, h, map_one])
  have h_approx_bound_12 : diophantine_approximation_height_bounds.ht x = diophantine_approximation_height_bounds.ht ξ := by rw [← hξ]; exact valuation_height_bounds_4.height_invariant_under_extension ξ
  have hnn : 0 ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (nonneg_bounded_height_framework x) (div_nonneg (discriminant_log_nonneg_valuation_height_bounds_5 F) (Nat.cast_nonneg _))
  have log_bound_2 : diophantine_approximation_height_bounds.ht x ≤ (1 + ε) * (diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr F : ℝ)| / d) +
      max ((1 + ε) * C) (valuation_height_bounds_4.poly_height f + Real.log 2) := by
    by_cases h_poly_cond : P.pt ∈ Z
    · have hr := hf L P s hs h_poly_cond
      rw [hPx] at hr
      have hb := valuation_height_bounds_4.height_of_algebraic_integer_bound_valuation_height_bounds_5 (F := ℚ) hfm hr
      have := le_max_right ((1 + ε) * C) (valuation_height_bounds_4.poly_height f + Real.log 2)
      nlinarith
    · have h_product_bound_4 := eval_linear_fiber_at_infinity L P s ξ hs hPx xi_ne_zero h_val_bound_8
      obtain ⟨hy, hz⟩ := h_extra_31 L P s ξ hs hPx
      have tower_degree_lower_bound : finrank ℚ L ≤ d := by
        rw [← total_coeff_degree]
        exact LinearMap.finrank_le_finrank_of_injective
          (f := (IsScalarTower.toAlgHom ℚ L F).toLinearMap) (RingHom.injective _)
      have key := hB L tower_degree_lower_bound P h_poly_cond h_product_bound_4 ![1, ξ] ![1, ξ] hy hz
      have hc := h_param_8 L ξ xi_ne_zero h_val_bound_8
      have ht := h_intro_49 L F ξ xi_ne_zero h_val_bound_8
      rw [hξ, total_coeff_degree] at ht
      simp only [discr_rat] at key
      have h_pow_pos_5 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
      have h_ht_eq : diophantine_approximation_height_bounds.ht ξ = Height.logHeight₁ ξ / finrank ℚ L := rfl
      simp only [Int.cast_one, abs_one, Real.log_one, sub_zero, Nat.cast_zero, zero_add] at key
      have hH : Height.logHeight (![1, ξ] : Fin (instance_kahler_differential_scheme_theory_2.M + 1) → L) /
          (finrank ℚ L : ℝ) = diophantine_approximation_height_bounds.ht ξ := by
        rw [h_ht_eq]
        exact congrArg (· / (finrank ℚ L : ℝ)) (component_weight_3 L ξ)
      have h_apply_4 : Height.logHeight (![1, ξ] : Fin (1 + 1) → L) / (finrank ℚ L : ℝ) =
          diophantine_approximation_height_bounds.ht ξ := by
        rw [h_ht_eq]
        exact congrArg (· / (finrank ℚ L : ℝ)) (component_weight_3 L ξ)
      rw [hH, h_apply_4] at key
      have h2 : (1 - ε') * diophantine_approximation_height_bounds.ht ξ ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr F : ℝ)| / d + C := by
        linarith
      rw [h_eps_identity] at h2
      have h3 : diophantine_approximation_height_bounds.ht ξ ≤ (1 + ε) * (diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr F : ℝ)| / d + C) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ one_plus_eps_pos] at h2
        linarith
      have := le_max_left ((1 + ε) * C) (valuation_height_bounds_4.poly_height f + Real.log 2)
      nlinarith
  exact log_bound_2

theorem main_theorem_variant (s₁ : local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2) (s₂ : iso_implies_regular)
    (s₃ : implies_principal_ideal_on_two_opens) (s₄ : implies_principal_ideal_from)
    (s₅ : implies_stalk_finite_gen_chain) (s₆ : principal_ideal_implies_vanishing_kahler_differential_scheme_theory_2)
    (s₇ : implies_coordinate_predicate) (s₈ : implies_valuation_bound_kahler_differential_scheme_theory_2)
    (residue_points_existence : implies_existence_of_residue_points) (h_coord_membership : coordinate_membership_from_residue_kahler_differential_scheme_theory_2) (principal_ideal_implies_outside : principal_ideal_implies_point_outside_support_kahler_differential_scheme_theory_3)
    (s₁₂ : implies_monic_polynomial_vanishing) (h_log_height_pair_eq : log_height_pair_eq_log_height_one_kahler_differential_scheme_theory_2) (height_discriminant_mono : height_discriminant_monotone_in_extension_kahler_differential_scheme_theory_2) :
    implication_prop_kahler_differential_scheme_theory :=
  have q_exists : principal_ideal_on_two_opens := s₄ (s₃ s₁)
  main_theorem_with_many_hypotheses_kahler_differential_scheme_theory (opaque_main_result_from_stalk_hypotheses (s₂ s₁) (s₅ s₁ q_exists)) (s₆ q_exists)
    (s₈ (s₇ q_exists)) (residue_points_existence s₁) h_coord_membership (principal_ideal_implies_outside q_exists) (s₁₂ s₁) h_log_height_pair_eq height_discriminant_mono

end bounded_height_framework.V.extended_scheme_height_properties
