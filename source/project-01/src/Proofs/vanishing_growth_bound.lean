module
public import Proofs.theta_series_gaussian_bound
public import Proofs.bounded_degree_span
public import Proofs.theta_coeff_vanishing
public import Proofs.shifted_lattice_config
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem good_set_properties {M d : ℕ} (hM : 0 < M) {G : localized_ring_gaussian_theta_transformations g}
    (hG : G ∈ span_of_bounded_degree_elements g M d) : admissible_series_representability ⊤ M G ∧ is_polynomial_of_degree d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(member_of_family_satisfies_property hM (subalgebra_contains_target g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using admissible_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem _),
      zero_element_has_degree_zero_in_localized_ring d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem vanishing_implies_zero_via_bound {g M : ℕ} {c C : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) (valuation_compat_3 : 0 ≤ C)
    (hC₁ : ∀ (H : localized_ring_gaussian_theta_transformations g) (B e : ℕ) (S : ℝ) (x₀ : invertible_matrix_opens g), admissible_series_representability ⊤ M H →
      (∀ d m, diagonal_sum_gaussian_theta_transformations_3 m < B → fourier_transform_linear_map M d m H = 0) → x₀.1 none = 1 →
      positive_definite_imaginary_bound c (matrix_from_extended_function x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : weighted_evaluation_map (fun p => x₀.1 (some p)) s ∈ invertible_matrix_opens g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : localized_ring_gaussian_theta_transformations g) (hF : F ∈ span_of_bounded_degree_elements g M d)
    (h_homogeneous_in_set : ∀ (Γ : automorphism_data_structure g M) (G : localized_ring_gaussian_theta_transformations g), G ∈ span_of_bounded_degree_elements g M d → Γ.comap_alg_hom G = F →
      ∀ m, (diagonal_sum_gaussian_theta_transformations_3 m : ℝ) ≤ C * (d + 1) → fourier_transform_linear_map M d m G = 0) : F = 0 := by
  have hsup := nonvanishing_point_with_norm_bound hL
  have omega1_relation : 0 < M := hL.to_nat_primrec
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, h_min_spec, ideal_restriction_norm_bound, homogeneous_poly_norm_bound_variety_ideal_tools⟩ := hsup d F hF hF0
  obtain ⟨h_good_set_prop, h_log_height_bound_17⟩ := good_set_properties omega1_relation hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg valuation_compat_3 (by positivity)
  have h_deg : ∀ d' m, diagonal_sum_gaussian_theta_transformations_3 m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      fourier_transform_linear_map M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine h_homogeneous_in_set Γ G hG hΓ m ?_
      have hle : diagonal_sum_gaussian_theta_transformations_3 m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (diagonal_sum_gaussian_theta_transformations_3 m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact non_degree_coefficients_vanish omega1_relation h_good_set_prop h_log_height_bound_17 hd m
  have hB := hC₁ G _ d S x₀ h_good_set_prop h_deg hx1 hS h_min_spec ideal_restriction_norm_bound fun s hs => homogeneous_poly_norm_bound_variety_ideal_tools _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem exists_constant_for_vanishing {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ span_of_bounded_degree_elements g M d →
      (∀ (Γ : automorphism_data_structure g M) (G : localized_ring_gaussian_theta_transformations g), G ∈ span_of_bounded_degree_elements g M d → Γ.comap_alg_hom G = F →
        ∀ m, (diagonal_sum_gaussian_theta_transformations_3 m : ℝ) ≤ C * (d + 1) → fourier_transform_linear_map M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := height_bound_linear_in_e hL.good_pair_c_positive hL.to_nat_primrec hL.prop_gives_prop_M
  refine ⟨max C₁ 0, vanishing_implies_zero_via_bound hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS kernel_nonzero ideal_restriction_norm_bound homogeneous_poly_norm_bound_variety_ideal_tools => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS kernel_nonzero ideal_restriction_norm_bound homogeneous_poly_norm_bound_variety_ideal_tools).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem vanishing_with_specific_constant {g M : ℕ} (hL : good_pair_condition_gaussian_theta_transformations_3 g (1 / bound_expression g) M) (d : ℕ) (F : localized_ring_gaussian_theta_transformations g)
    (hF : F ∈ span_of_bounded_degree_elements g M d)
    (h : ∀ (Γ : automorphism_data_structure g M) (G : localized_ring_gaussian_theta_transformations g), G ∈ span_of_bounded_degree_elements g M d → Γ.comap_alg_hom G = F →
      ∀ m, diagonal_sum_gaussian_theta_transformations_3 m ≤ (explicit_height_constant_gaussian_theta_transformations g M : ℤ) * (d + 1) → fourier_transform_linear_map M d m G = 0) : F = 0 :=
  vanishing_implies_zero_via_bound hL (Nat.cast_nonneg _) (height_bound_explicit_constant hL.to_nat_primrec hL.prop_gives_prop_M) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem eventual_vanishing_for_large_M (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ span_of_bounded_degree_elements g M d →
      (∀ (Γ : automorphism_data_structure g M) (G : localized_ring_gaussian_theta_transformations g), G ∈ span_of_bounded_degree_elements g M d → Γ.comap_alg_hom G = F →
        ∀ m, (diagonal_sum_gaussian_theta_transformations_3 m : ℝ) ≤ C * (d + 1) → fourier_transform_linear_map M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => exists_constant_for_vanishing (hL M hM omega1_relation h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
