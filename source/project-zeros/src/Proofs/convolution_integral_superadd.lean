module
public import Proofs.step_function_convolution

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

theorem integral_step_riemann_approx {𝔏 : Type} [valued_complete_lattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : step_function_structure_entropy_decomposition_determinant 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : step_function_is_staircase y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, h_coeff_decomp⟩ := entropy_decomposition_determinant.step_function_is_staircase.step_function_finite_support_bound_step_function_discretization_3 hδ my (le_refl ⌊R / δ⌋₊)
  have h_sum_elim_eq : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (entropy_decomposition_determinant.step_function_is_staircase.cone_insert_split my a)
  rw [h_sum_elim_eq]
  refine entropy_decomposition_determinant.integral_of_step_function_entropy_decomposition_determinant hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_coeff_decomp]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

theorem integral_convolution_riemann_approx {𝔏 : Type} [valued_complete_lattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : step_function_structure_entropy_decomposition_determinant 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : step_function_is_staircase y δ R) (substitution_preserves_property : step_function_is_staircase z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (entropy_decomposition_determinant.ideal_norm_height_bounds.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, h_coeff_decomp⟩ := entropy_decomposition_determinant.step_function_is_staircase.step_function_finite_support_bound_step_function_discretization_3 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_bound_66⟩ := entropy_decomposition_determinant.step_function_is_staircase.step_function_finite_support_bound_step_function_discretization_3 hδ substitution_preserves_property (le_refl ⌊R / δ⌋₊)
  have h_sum_elim_eq : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (entropy_decomposition_determinant.ideal_norm_height_bounds.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (entropy_decomposition_determinant.step_function_is_staircase.convolution_step_integer_valued hδ my substitution_preserves_property c)
  rw [h_sum_elim_eq]
  refine entropy_decomposition_determinant.integral_of_step_function_entropy_decomposition_determinant hδ (fun i : ℤ => χ (entropy_decomposition_determinant.ideal_norm_height_bounds.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have coordinate_satisfies_H : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_bound_66]
      exact one_point_weighted_sum_probabilistic_independence_bounds.anti (by omega)
    have h1 : entropy_decomposition_determinant.ideal_norm_height_bounds.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := entropy_decomposition_determinant.ideal_norm_height_bounds.conv_lower_bound hY one_point_weighted_sum_probabilistic_independence_bounds.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [h_coeff_decomp, coordinate_satisfies_H, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [entropy_decomposition_determinant.ideal_norm_height_bounds.conv_vanishes_beyond one_point_weighted_sum_probabilistic_independence_bounds hi, hbot]

theorem superadditivity_integral_convolution {𝔏 : Type} [valued_complete_lattice 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (h_iterated_derivations : δ ≤ R)
    (my : step_function_is_staircase y δ R) (substitution_preserves_property : step_function_is_staircase z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr h_iterated_derivations
  obtain ⟨q, hq, hqb⟩ := entropy_decomposition_determinant.exists_power_bound_for_floor hx
  obtain ⟨hY, h_coeff_decomp⟩ := entropy_decomposition_determinant.step_function_is_staircase.step_function_finite_support_bound_step_function_discretization_3 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_bound_66⟩ := entropy_decomposition_determinant.step_function_is_staircase.step_function_finite_support_bound_step_function_discretization_3 hδ substitution_preserves_property (le_refl ⌊R / δ⌋₊)
  have log_bound_8 := entropy_decomposition_determinant.ideal_norm_height_bounds.conv_subadditivity_bound hY one_point_weighted_sum_probabilistic_independence_bounds hq (h_coeff_decomp.trans h_bound_66.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at log_bound_8
  beta_reduce at log_bound_8
  rw [integral_step_riemann_approx χ hbot htop hδ my, integral_step_riemann_approx χ hbot htop hδ substitution_preserves_property,
    integral_convolution_riemann_approx χ hbot htop hδ my substitution_preserves_property]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have height_bound_4 : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left log_bound_8 hδ.le
  have h5 := mul_le_mul_of_nonneg_left height_bound_4 he
  nlinarith [h4, h5]

end additive_combinatorics_sieve.Field
