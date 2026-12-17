module
public import Proofs.character_fourier_theta
public import Proofs.theta_coeff_vanishing
public import Proofs.theta_transform_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.additive_to_multiplicative_transfer_data

open Matrix Complex

variable {g M : ℕ}

private theorem abs_coeff_bounded_by_norm {m : upper_triangle_indices g → ℤ} (hm : subadditivity_condition_gaussian_theta_transformations m) (p : upper_triangle_indices g) :
    |m p| ≤ diagonal_sum_gaussian_theta_transformations_3 m := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index_gaussian_theta_transformations j) := fun j => by
    have h := hm (diagonal_index_gaussian_theta_transformations j)
    change 2 * |m (diagonal_index_gaussian_theta_transformations j)| ≤ m (diagonal_index_gaussian_theta_transformations j) + m (diagonal_index_gaussian_theta_transformations j) at h
    linarith [abs_nonneg (m (diagonal_index_gaussian_theta_transformations j)), le_abs_self (m (diagonal_index_gaussian_theta_transformations j))]
  have hle : ∀ j, m (diagonal_index_gaussian_theta_transformations j) ≤ diagonal_sum_gaussian_theta_transformations_3 m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonal_index_gaussian_theta_transformations k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem degree_function_additive (m m' : upper_triangle_indices g → ℤ) :
    diagonal_sum_gaussian_theta_transformations_3 (m + m') = diagonal_sum_gaussian_theta_transformations_3 m + diagonal_sum_gaussian_theta_transformations_3 m' := by
  simp [diagonal_sum_gaussian_theta_transformations_3, Finset.sum_add_distrib]

private theorem multiplicativity_in_degree (d d' : ℕ) (m m' : upper_triangle_indices g → ℤ) (x : extended_domain_as_option g → ℂ) :
    theta_exponential_factor M (d + d') (m + m') x = theta_exponential_factor M d m x * theta_exponential_factor M d' m' x := by
  simp only [theta_exponential_factor, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem mellin_transform_product_formula (hM : 0 < M) {F G : localized_ring_gaussian_theta_transformations g} {d d' : ℕ} (hF : admissible_series_representability ⊤ M F)
    (hG : admissible_series_representability ⊤ M G) (h_g_bound_2 : is_polynomial_of_degree d F) (d_hyp : is_polynomial_of_degree d' G) (m : upper_triangle_indices g → ℤ)
    (s : Finset (upper_triangle_indices g → ℤ))
    (hs : ∀ m₁, subadditivity_condition_gaussian_theta_transformations m₁ → subadditivity_condition_gaussian_theta_transformations (m - m₁) → m₁ ∈ s) :
    fourier_transform_linear_map M (d + d') m (F * G) = ∑ m₁ ∈ s, fourier_transform_linear_map M d m₁ F * fourier_transform_linear_map M d' (m - m₁) G := by
  let T : Set ((ℕ × (upper_triangle_indices g → ℤ)) × (ℕ × (upper_triangle_indices g → ℤ))) :=
    {p | subadditivity_condition_gaussian_theta_transformations p.1.2 ∧ subadditivity_condition_gaussian_theta_transformations p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ diagonal_sum_gaussian_theta_transformations_3 (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have height_product_bound_height_invariance_and_dependence := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : upper_triangle_indices g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((height_product_bound_height_invariance_and_dependence.prod height_product_bound_height_invariance_and_dependence).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := valid_index_nonneg_degree h₁
    have t₂ := valid_index_nonneg_degree h₂
    rw [degree_function_additive] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((abs_coeff_bounded_by_norm h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((abs_coeff_bounded_by_norm h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : invertible_matrix_opens g,
      HasSum (fun i : T => fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * fourier_transform_linear_map M i.1.2.1 i.1.2.2 G *
        theta_exponential_factor M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * fourier_transform_linear_map M i.1.2.1 i.1.2.2 G *
        theta_exponential_factor M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨h_nonzero_9, hFn⟩ := hF.fourier_series_converges_to_F hM x
    obtain ⟨scaled_denominator_result, h_gap_strict⟩ := hG.fourier_series_converges_to_F hM x
    let main_upper_bound_expression : ℕ × (upper_triangle_indices g → ℤ) → ℂ := fun q => fourier_transform_linear_map M q.1 q.2 F * theta_exponential_factor M q.1 q.2 x.1
    let energy_function_graded_submodule_complex_bounds : ℕ × (upper_triangle_indices g → ℤ) → ℂ := fun q => fourier_transform_linear_map M q.1 q.2 G * theta_exponential_factor M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (upper_triangle_indices g → ℤ)) × (ℕ × (upper_triangle_indices g → ℤ)) => main_upper_bound_expression p.1 * energy_function_graded_submodule_complex_bounds p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := main_upper_bound_expression) (g := energy_function_graded_submodule_complex_bounds) h_nonzero_9 scaled_denominator_result (summable_mul_of_summable_norm (f := main_upper_bound_expression) (g := energy_function_graded_submodule_complex_bounds) hFn h_gap_strict)
    have hnorm : Summable fun p : (ℕ × (upper_triangle_indices g → ℤ)) × (ℕ × (upper_triangle_indices g → ℤ)) => ‖main_upper_bound_expression p.1 * energy_function_graded_submodule_complex_bounds p.2‖ :=
      Summable.mul_norm (f := main_upper_bound_expression) (g := energy_function_graded_submodule_complex_bounds) hFn h_gap_strict
    have hsupp : Function.support
        (fun p : (ℕ × (upper_triangle_indices g → ℤ)) × (ℕ × (upper_triangle_indices g → ℤ)) => main_upper_bound_expression p.1 * energy_function_graded_submodule_complex_bounds p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change fourier_transform_linear_map M p.1.1 p.1.2 F * theta_exponential_factor M p.1.1 p.1.2 x.1 * energy_function_graded_submodule_complex_bounds p.2 = 0
        rw [hF.fourier_coefficient_vanishes_for_non_admissible hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change main_upper_bound_expression p.1 * (fourier_transform_linear_map M p.2.1 p.2.2 G * theta_exponential_factor M p.2.1 p.2.2 x.1) = 0
        rw [hG.fourier_coefficient_vanishes_for_non_admissible hM _ h, zero_mul, mul_zero]
    have log_height_bound_2 : ∀ i : T, fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * fourier_transform_linear_map M i.1.2.1 i.1.2.2 G *
        theta_exponential_factor M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = main_upper_bound_expression i.1.1 * energy_function_graded_submodule_complex_bounds i.1.2 := by
      intro i
      simp only [main_upper_bound_expression, energy_function_graded_submodule_complex_bounds]
      rw [multiplicativity_in_degree]
      ring
    have boolean_component_weight : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [log_height_bound_2, boolean_component_weight]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [fourier_coefficient_extraction (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (upper_triangle_indices g → ℤ)) × (ℕ × (upper_triangle_indices g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      fourier_transform_linear_map M p.1.1 p.1.2 F * fourier_transform_linear_map M p.2.1 p.2.2 G else 0
  have h_support_subset_7 : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.fourier_coefficient_vanishes_for_non_admissible hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.fourier_coefficient_vanishes_for_non_admissible hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : subadditivity_condition_gaussian_theta_transformations m₁
          · by_cases a₂ : subadditivity_condition_gaussian_theta_transformations m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.fourier_coefficient_vanishes_for_non_admissible hM _ a₂, mul_zero]
          · rw [hF.fourier_coefficient_vanishes_for_non_admissible hM _ a₁, zero_mul]
        · rw [non_degree_coefficients_vanish hM hG d_hyp h₂, mul_zero]
      · rw [non_degree_coefficients_vanish hM hF h_g_bound_2 h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * fourier_transform_linear_map M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset h_support_subset_7
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end bounded_height_framework.gaussian_theta_transformations.additive_to_multiplicative_transfer_data
