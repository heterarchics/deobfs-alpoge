import Proofs.lie_subalgebra_rational_maps
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem group_rep_minus_one_conjugation {R : Type} [CommRing R] {G : ℕ} (γ δ : multiplicative_submultiplicative G) : conjugate_by_gamma_group_action_analytic_solution R γ (coord_is_special R δ - 1) = coord_is_special R (γ * δ * γ⁻¹) - 1 := by
  rw [conjugate_by_gamma_group_action_analytic_solution, mul_sub, sub_mul, mul_one, gamma_matrix_norm_inverse_right, norm_mul_group_action_estimates, norm_mul_group_action_estimates]
theorem unit_factor_two {R : Type} [CommRing R] {G : ℕ} {δ : multiplicative_submultiplicative G} (h : (coord_is_special R δ - 1) * (coord_is_special R δ - 1) = 0) (y : matrix_over G R) :
    2 • ((coord_is_special R δ - 1) * y - y * (coord_is_special R δ - 1)) = conjugate_by_gamma_group_action_analytic_solution R δ y - conjugate_by_gamma_group_action_analytic_solution R δ⁻¹ y ∧ 2 • (conjugate_by_gamma_group_action_analytic_solution R δ y - y) =
      2 • ((coord_is_special R δ - 1) * y - y * (coord_is_special R δ - 1)) + ((coord_is_special R δ - 1) * ((coord_is_special R δ - 1) * y - y * (coord_is_special R δ - 1)) -
        ((coord_is_special R δ - 1) * y - y * (coord_is_special R δ - 1)) * (coord_is_special R δ - 1)) := by
  have e : coord_is_special R δ⁻¹ = 1 - (coord_is_special R δ - 1) := by
    linear_combination (norm := noncomm_ring) coord_is_special R δ⁻¹ * h - gamma_matrix_norm_inverse_left (R := R) δ * (coord_is_special R δ - 1 - 1)
  rw [conjugate_by_gamma_group_action_analytic_solution, conjugate_by_gamma_group_action_analytic_solution, inv_inv, e]
  exact ⟨by noncomm_ring, by linear_combination (norm := noncomm_ring) -(h * y) - y * h⟩
theorem product_in_ideal_level_two {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {U : Submodule K V} {x : V}
    (h : 2 • x ∈ U) : x ∈ U :=
  (U.smul_mem_iff (show ((2 : ℕ) : K) ≠ 0 by norm_num)).1 (by rwa [Nat.cast_smul_eq_nsmul])
theorem rational_to_field_rep_compatibility {K : Type} [Field K] [CharZero K] {G : ℕ} (δ : multiplicative_submultiplicative G) : matrix_map_K_to_C K (coord_is_special ℚ δ - 1) = coord_is_special K δ - 1 := by
  rw [map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, map_one_matrix_lie_subalgebra_constructions_and_rational_maps, map_perm_matrix]

theorem lie_subalgebra_existence_nilpotent {G : Type} [Group G] {π : Bool → G →* multiplicative_submultiplicative g} {𝒯} (D : compatible_family_truncated_gauge_approximation π 𝒯) (R : G)
    (h1 : ∀ γ, (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) * (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) = 0)
    (h2 : ∀ γ, anti_commutes_with_J (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1)) : ∃ 𝒰 : Lie g, 𝒰.toSubmodule =
      Submodule.span ℚ (Set.range fun γ => coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) ∧ ∀ τ ∈ 𝒯, matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 (τ true) := by
  set U := Submodule.span ℚ (Set.range fun γ => coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1)
  have st : ∀ γ, ∀ y ∈ U, conjugate_by_gamma_group_action_analytic_solution ℚ (π true γ) y ∈ U := fun γ =>
    Submodule.span_le (p := U.comap (⟨⟨conjugate_by_gamma_group_action_analytic_solution ℚ (π true γ), conjugation_map_additive _⟩, conjugation_map_smul _⟩ : matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ)) |>.2 (by
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ((group_rep_minus_one_conjugation _ _).trans ?_).symm⟩
      simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc])
  let 𝒰 : Lie g := lie_subalgebra_of_predicate (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun c _ => U.smul_mem c) fun a b ha hb =>
    (Submodule.span_le (p := U.comap (LinearMap.mulRight ℚ b - LinearMap.mulLeft ℚ b))).2 (by
      rintro _ ⟨δ, rfl⟩
      have := sub_mem (st (δ * R * δ⁻¹) b hb) (st (δ * R * δ⁻¹)⁻¹ b hb)
      rw [map_inv, ← (unit_factor_two (h1 δ) b).1] at this
      exact product_in_ideal_level_two (U := U) this) ha
  refine ⟨𝒰, rfl, fun τ hτ => ⟨D.mem τ hτ _, fun A hA => ?_, fun A hA => ?_⟩⟩
  · induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h2 γ
    | zero => exact zero_is_central
    | add x y _ _ a b => exact property_closed_under_add a b
    | smul c x _ a => exact property_closed_under_smul_lie_subalgebra_constructions_and_rational_maps c a
  · obtain ⟨Z, integer_matrix_one, total_scale⟩ := D.split true
    have matrix_right_inverse := total_scale (real_span_lie 𝒰) (fun γ => rational_to_real_lie_span_mapping (st γ)) τ hτ _ (toR_maps_lie_into_integral_form hA)
    have matrix_left_inverse : Z * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * Z = 0 := linear_map_span_extension_lie_subalgebra_constructions_and_rational_maps (LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z) ⊥ (by
      rintro _ ⟨γ, rfl⟩
      have e := integer_matrix_one (γ * R * γ⁻¹)
      have e' := gamma_matrix_norm_inverse_left (R := ℝ) (π true (γ * R * γ⁻¹))
      change Z * matrix_map_K_to_C ℝ _ - matrix_map_K_to_C ℝ _ * Z = 0
      rw [rational_to_field_rep_compatibility]
      unfold conjugate_by_gamma_group_action_analytic_solution at e
      generalize coord_is_special ℝ (π true (γ * R * γ⁻¹))⁻¹ = b at *
      generalize coord_is_special ℝ (π true (γ * R * γ⁻¹)) = a at *
      linear_combination (norm := noncomm_ring) a * Z * e' - e * a) A hA
    convert matrix_right_inverse using 1
    change _ * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * _ = _ * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * _
    linear_combination (norm := noncomm_ring) matrix_left_inverse

theorem lie_algebra_extension_with_centralizing_element (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) {a s : triplet_structure g} {𝒰 𝔥 : Lie g} {S : Set (matrix_over g ℚ)}
    (hS : 𝒰.toSubmodule = Submodule.span ℚ S) (sq : ∀ x ∈ S, x * x = 0) (le_add_dup : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 a) (subgroup_finiteness_property_base : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 s)
    (property_B_monotone_in_R : ∀ x ∈ S, x ∈ (matrix_quadratic_form_bounds.minimal_sub_object a).normalizer) (at_5 : ∀ x ∈ S, x ∈ (matrix_quadratic_form_bounds.minimal_sub_object s).normalizer) (case_bound : cast_to_complex s ∈ real_span_lie (matrix_quadratic_form_bounds.minimal_sub_object a))
    (ha : matrix_quadratic_form_bounds.good_sequence_properties 𝔥 a) (hn : 𝔥 ≤ (matrix_quadratic_form_bounds.minimal_sub_object a).normalizer) : ∃ (ε : matrix_over g ℚ) (𝔨 : Lie g), central_idempotent_structure 𝒰 ε ∧ 𝒰 ≤ 𝔥 ∧ 𝒰 ≤ 𝔨 ∧
      (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ φ : matrix_over g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) ∧
      𝔨.toSubmodule = 𝔥.toSubmodule.map (left_mul_end ε) ∧ anti_commuting_with_J 𝔨 ∧ matrix_map_K_to_C ℝ ε * cast_to_complex s ∈ real_span_lie 𝔨 ∧ matrix_quadratic_form_bounds.shifted_set 𝔨 s ⊆ matrix_quadratic_form_bounds.shifted_set (matrix_quadratic_form_bounds.minimal_sub_object s) s := by
  obtain ⟨ε, E⟩ := unit_sum_mod_p l1 le_add_dup
  have nonconstant_ideal : ∀ x ∈ S, x ∈ 𝒰 := fun x hx => hS.ge (Submodule.subset_span hx)
  have phi_one_is_lift : ∀ 𝔩 : Lie g, (∀ x ∈ S, x ∈ 𝔩) → 𝒰 ≤ 𝔩 := fun 𝔩 h x hx =>
    (Submodule.span_le (p := 𝔩.toSubmodule)).2 h (hS.le hx)
  obtain ⟨am, lm⟩ := (choice_cp_log_q_bound g).2.2.2.2 a le_add_dup.1
  have as := ((choice_cp_log_q_bound g).2.2.2.2 s subgroup_finiteness_property_base.1).1
  have u1 : 𝒰 ≤ matrix_quadratic_form_bounds.minimal_sub_object a := phi_one_is_lift _ fun x hx => ad_nilpotent_has_preimage l1 choice_cp_log_q_bound le_H_plus_one_times_pi am (le_add_dup.2.1 x (nonconstant_ideal x hx)) (sq x hx) (property_B_monotone_in_R x hx)
  have double_submodule_via_product := lie_bracket_span_closure (U := matrix_quadratic_form_bounds.minimal_sub_object a) fun A hA => normalizer_iff_bracket_in_subalgebra.1 (lm _ (((choice_cp_log_q_bound g).2.2.1 𝒰 _).2 le_add_dup.2.2) hA)
  have triple_product_of_t_minus_one_is_zero := lie_bracket_span_closure (U := 𝔥) fun A hA => normalizer_iff_bracket_in_subalgebra.1 (hn hA)
  have u4 := lm 𝔥 ha.2.2
  have hs : matrix_quadratic_form_bounds.good_sequence_properties 𝔥 s := ⟨subgroup_finiteness_property_base.1, ha.2.1, integral_form_monotone u4 case_bound⟩
  have g_inverse_lipschitz : ∀ A ∈ 𝔥, A * ε = ε * A := fun A hA => E.comm A fun y hy => by
    obtain ⟨z, integer_matrix_one, total_scale, -⟩ := M_of l1 le_H_plus_one_times_pi (membership_gives_decomposition am) (triple_product_of_t_minus_one_is_zero (matrix_map_K_to_C ℝ A) (toR_maps_lie_into_integral_form hA))
    convert double_submodule_via_product _ integer_matrix_one y hy using 1
    linear_combination (norm := noncomm_ring) (total_scale y (integral_form_monotone u1 hy)).1
  have c_i_in_E : ∀ X ∈ real_span_lie 𝔥, matrix_map_K_to_C ℝ ε * X - X * matrix_map_K_to_C ℝ ε = 0 := ad_L_bracket_in_submodule (U := ⊥) fun A hA => by
    change matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * matrix_map_K_to_C ℝ ε = 0
    rw [← matrix_cast_mul, ← matrix_cast_mul, g_inverse_lipschitz A hA, sub_self]
  let 𝔨 : Lie g := lie_subalgebra_of_predicate (· ∈ 𝔥.toSubmodule.map (left_mul_end ε)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨_, ad_real_span_closure hA hB, ?_⟩
      change ε * _ = ε * A * (ε * B) - ε * B * (ε * A)
      linear_combination (norm := noncomm_ring) ε * g_inverse_lipschitz B hB * A - ε * g_inverse_lipschitz A hA * B - E.idem * (A * B - B * A))
  have toK : ∀ X ∈ real_span_lie 𝔥, matrix_map_K_to_C ℝ ε * X ∈ real_span_lie 𝔨 := linear_map_preserves_generated_submodule (LinearMap.mulLeft ℝ _) _ fun A hA => by
    change matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ A ∈ _
    rw [← matrix_cast_mul]; exact toR_maps_lie_into_integral_form (𝔩 := 𝔨) ⟨A, hA, rfl⟩
  have sk : anti_commuting_with_J 𝔨 := by
    rintro _ ⟨A, hA, rfl⟩
    have := ha.2.1 A hA
    change (ε * A)ᵀ * _ + _ * (ε * A) = 0
    unfold anti_commutes_with_J at this
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * E.adj + this * ε - J (Fin g) ℚ * g_inverse_lipschitz A hA
  have vec_to_int := c_i_in_E _ hs.2.2
  have sq' := ((l1 g).1 s subgroup_finiteness_property_base.1).1
  have noetherian_implies_factorization_opaque : matrix_quadratic_form_bounds.compatible_tau_lie 𝔨 s := ⟨subgroup_finiteness_property_base.1, sk, by
    rintro _ ⟨A, hA, rfl⟩
    convert toK _ ((membership_gives_decomposition hs).2.2 A hA) using 1
    change _ * matrix_map_K_to_C ℝ (ε * A) - matrix_map_K_to_C ℝ (ε * A) * _ = _ * (_ * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * _)
    rw [matrix_cast_mul]
    linear_combination (norm := noncomm_ring) -(vec_to_int * matrix_map_K_to_C ℝ A)⟩
  refine ⟨ε, 𝔨, E, u1.trans u4, fun x hx => ⟨x, u4 (u1 hx), map_injective_matrix (K := ℝ) ((matrix_cast_mul ε x).trans (E.unit _ (toR_maps_lie_into_integral_form hx)))⟩,
    g_inverse_lipschitz, fun φ h => E.comm φ (ad_L_bracket_in_submodule fun A hA => ?_), rfl, sk, toK _ hs.2.2,
    ((galois_gl_finite_fiber_3 g 𝔨 s noetherian_implies_factorization_opaque).2.2.2.1 _ (membership_gives_decomposition as)).1.2 fun Y ⟨one_le_y_x, y2⟩ => ?_⟩
  · change matrix_map_K_to_C ℝ φ * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * matrix_map_K_to_C ℝ φ ∈ _
    rw [← matrix_cast_mul, ← matrix_cast_mul, h A (u4 (u1 hA)), sub_self]; exact zero_mem _
  · change cast_to_complex s * Y + Y * cast_to_complex s = 0 at y2
    refine anticommuting_element_in_lie sq' as.2.2 y2 (lie_bracket_span_closure (fun A hA => normalizer_iff_bracket_in_subalgebra.1 (phi_one_is_lift _ at_5 hA)) Y (product_in_ideal_level_two ?_) _ as.2.2)
    obtain ⟨X, x1, rfl⟩ : Y ∈ (real_span_lie 𝔥).map (LinearMap.mulLeft ℝ (matrix_map_K_to_C ℝ ε)) := linear_map_preserves_generated_submodule LinearMap.id _ (by
      rintro _ ⟨A, hA, rfl⟩; exact ⟨_, toR_maps_lie_into_integral_form hA, (matrix_cast_mul ε A).symm⟩) Y one_le_y_x
    rw [LinearMap.mulLeft_apply] at y2 ⊢
    have c0_prime_bound := add_mem x1 ((le_H_plus_one_times_pi g 𝔥 s (membership_gives_decomposition hs)).1 X x1)
    have n0_times_c0_cubed_bound : cast_to_complex s * (X + cast_to_complex s * X * cast_to_complex s) + (X + cast_to_complex s * X * cast_to_complex s) * cast_to_complex s = 0 := by
      linear_combination (norm := noncomm_ring) sq' * X * cast_to_complex s + cast_to_complex s * X * sq'
    obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := M_of l1 le_H_plus_one_times_pi subgroup_finiteness_property_base (double_submodule_via_product _ (anticommuting_element_in_lie sq' case_bound n0_times_c0_cubed_bound (triple_product_of_t_minus_one_is_zero _ c0_prime_bound _ case_bound)))
    have four_vector_interleave := E.kill _ z fun x hx => linear_map_span_extension_lie_subalgebra_constructions_and_rational_maps (LinearMap.mulRight ℝ z) ⊥ (fun x hx => semitriviality_mod_p l1 choice_cp_log_q_bound le_H_plus_one_times_pi subgroup_finiteness_property_base (power_p_minus_one_in_closure n0_times_c0_cubed_bound)
      (fun y hy => (total_scale y hy).1) (toR_maps_lie_into_integral_form (nonconstant_ideal x hx)) (by rw [← matrix_cast_mul, sq x hx, map_zero_matrix])) x (hS.le hx)
    convert integer_matrix_one using 1
    linear_combination (norm := noncomm_ring) E.unit _ integer_matrix_one + four_vector_interleave - vec_to_int * X * cast_to_complex s - y2 * cast_to_complex s + matrix_map_K_to_C ℝ ε * X * sq'

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
