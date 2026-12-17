module

public import Proofs.windowed_grid_function

@[expose] public section

noncomputable section

open scoped BigOperators

namespace spectral_character_approximation.smoothed_integral_transform_2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


private theorem implies_measurable {η' : ℝ} {f : ℝ → ℝ} (hf : lift_extension_condition η' f) : Measurable f := by
  have e : f = (fun k : ℤ => f (η' * k)) ∘ (fun u : ℝ => ⌊u / η'⌋) := funext hf
  rw [e]
  exact (measurable_of_countable _).comp ((Int.floor_mono.measurable).comp (measurable_id.div_const η'))

private theorem interval_integrable_exp_product_smoothed_integral_transform {a b : ℝ → ℝ} {B : ℝ} (U : ℝ) (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, |a u| ≤ B) (h_place_height : ∀ u, |b u| ≤ B) :
    IntervalIntegrable (fun u => a u * b u * Real.exp (-u)) MeasureTheory.volume 0 U := by
  have he : IntervalIntegrable (fun u => Real.exp (-u)) MeasureTheory.volume 0 U :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegrable_iff] at he ⊢
  refine MeasureTheory.Integrable.bdd_mul (c := B * B) he (ha.mul hb).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hab 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hab u) (h_place_height u) (abs_nonneg _) hB

theorem bilinear_expansion_smoothed_integral_transform (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {η' B : ℝ} (hη : 0 < η') (f f' g g' : G → ℝ → ℝ)
    (hf : ∀ τ, lift_extension_condition η' (f τ)) (hf' : ∀ τ, lift_extension_condition η' (f' τ)) (hg : ∀ τ, lift_extension_condition η' (g τ))
    (hg' : ∀ τ, lift_extension_condition η' (g' τ)) (hfb : ∀ τ u, |f τ u| ≤ B) (f_prime_bounded : ∀ τ u, |f' τ u| ≤ B)
    (hgb : ∀ τ u, |g τ u| ≤ B) (h_growth_bound_12 : ∀ τ u, |g' τ u| ≤ B) :
    smoothed_integral_transform sh K₀ Z U (f + f') (g + g') =
      smoothed_integral_transform sh K₀ Z U f g + smoothed_integral_transform sh K₀ Z U f g' + smoothed_integral_transform sh K₀ Z U f' g +
        smoothed_integral_transform sh K₀ Z U f' g' := by
  have key : ∀ (p j : ℕ) (c τ : G),
      ∫ u in (0 : ℝ)..U, (f + f') τ (u - j * Real.log p) * (g + g') (c ^ j * τ) u * Real.exp (-u) =
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) := by
    intro p j c τ
    have coeff_lift_surjective : Measurable (fun u => f τ (u - (j : ℝ) * Real.log p)) := (implies_measurable (hf τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have mf' : Measurable (fun u => f' τ (u - (j : ℝ) * Real.log p)) := (implies_measurable (hf' τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have entropy_bound_m := implies_measurable (hg (c ^ j * τ))
    have determinant_approximation_bound := implies_measurable (hg' (c ^ j * τ))
    have i_two_ge_one := interval_integrable_exp_product_smoothed_integral_transform U coeff_lift_surjective entropy_bound_m (fun u => hfb τ _) (hgb _)
    have alpha_plus_three_le_two_pow_i_two := interval_integrable_exp_product_smoothed_integral_transform U coeff_lift_surjective determinant_approximation_bound (fun u => hfb τ _) (h_growth_bound_12 _)
    have index_type_d_lower_bound_one := interval_integrable_exp_product_smoothed_integral_transform U mf' entropy_bound_m (fun u => f_prime_bounded τ _) (hgb _)
    have k_times_index_type_d_bounded_by := interval_integrable_exp_product_smoothed_integral_transform U mf' determinant_approximation_bound (fun u => f_prime_bounded τ _) (h_growth_bound_12 _)
    rw [← intervalIntegral.integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, ← intervalIntegral.integral_add (i_two_ge_one.add alpha_plus_three_le_two_pow_i_two) index_type_d_lower_bound_one,
      ← intervalIntegral.integral_add ((i_two_ge_one.add alpha_plus_three_le_two_pow_i_two).add index_type_d_lower_bound_one) k_times_index_type_d_bounded_by]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  unfold smoothed_integral_transform
  simp_rw [key]
  simp only [mul_add, Finset.sum_add_distrib]

end spectral_character_approximation.smoothed_integral_transform_2
