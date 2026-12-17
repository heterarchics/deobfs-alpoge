import Proofs.height_theta_series_approximation

set_option autoImplicit false

noncomputable section

namespace theta_series_lie_algebra.approximation_height_bounds.polar_form_parallelogram

open Filter Topology

variable {A : Type} [AddCommGroup A] [Module ℚ A]

def class_preserves_equivalence (f : A → ℝ) (x y : A) : ℝ := (f (x + y) - f (x - y)) / 4

theorem parallelogram_law_consequences (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    f 0 = 0 ∧ ∀ y, f (-y) = f y := by
  have h0 : f 0 = 0 := by
    have := hf 0 0
    rw [add_zero, sub_zero] at this
    linarith
  refine ⟨h0, fun y => ?_⟩
  have := hf 0 y
  rw [zero_add, zero_sub] at this
  linarith

theorem polar_form_additive_in_first (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (u v y : A) :
    class_preserves_equivalence f (u + v) y = class_preserves_equivalence f u y + class_preserves_equivalence f v y := by
  obtain ⟨h0, hneg⟩ := parallelogram_law_consequences f hf
  obtain ⟨x, x', hu, boolean_component_weight⟩ : ∃ x x' : A, x + x' = u ∧ x - x' = v :=
    ⟨(1 / 2 : ℚ) • (u + v), (1 / 2 : ℚ) • (u - v), by module, by module⟩
  subst hu boolean_component_weight
  have e0 : x + x' + (x - x') = x + x := by abel
  rw [e0]
  have matrix_right_inverse : f (x + x' + y) + f (x - x' + y) = 2 * f (x + y) + 2 * f x' := by
    have := hf (x + y) x'
    rwa [show x + y + x' = x + x' + y by abel, show x + y - x' = x - x' + y by abel] at this
  have matrix_left_inverse : f (x + x' - y) + f (x - x' - y) = 2 * f (x - y) + 2 * f x' := by
    have := hf (x - y) x'
    rwa [show x - y + x' = x + x' - y by abel, show x - y - x' = x - x' - y by abel] at this
  have unit_shift_lemma : f (x + x + y) + f y = 2 * f (x + y) + 2 * f x := by
    have := hf (x + y) x
    rwa [show x + y + x = x + x + y by abel, show x + y - x = y by abel] at this
  have pair_four_eq_neg_2 : f (x + x - y) + f (-y) = 2 * f (x - y) + 2 * f x := by
    have := hf (x - y) x
    rwa [show x - y + x = x + x - y by abel, show x - y - x = -y by abel] at this
  rw [hneg] at pair_four_eq_neg_2
  unfold class_preserves_equivalence
  linarith

theorem polar_form_diag (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : A) :
    class_preserves_equivalence f x x = f x := by
  obtain ⟨h0, -⟩ := parallelogram_law_consequences f hf
  have := hf x x
  rw [sub_self, h0] at this
  unfold class_preserves_equivalence
  rw [sub_self, h0]
  linarith

theorem frac_ring_poly_relation_is_symmetric (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    class_preserves_equivalence f x y = class_preserves_equivalence f y x := by
  obtain ⟨-, hneg⟩ := parallelogram_law_consequences f hf
  unfold class_preserves_equivalence
  rw [add_comm y x, show y - x = -(x - y) by abel, hneg]

def polar_form_add_monoid_hom (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun u => class_preserves_equivalence f u y) (fun u v => polar_form_additive_in_first f hf u v y)

def closed_ball_in_X (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : A →ₗ[ℚ] A →ₗ[ℚ] ℝ :=
  LinearMap.mk₂ ℚ (class_preserves_equivalence f) (fun u v y => polar_form_additive_in_first f hf u v y)
    (fun c u y => map_rat_smul (polar_form_add_monoid_hom f hf y) c u)
    (fun u y z => by rw [frac_ring_poly_relation_is_symmetric f hf, polar_form_additive_in_first f hf, frac_ring_poly_relation_is_symmetric f hf y, frac_ring_poly_relation_is_symmetric f hf z])
    (fun c u y => by
      rw [frac_ring_poly_relation_is_symmetric f hf, frac_ring_poly_relation_is_symmetric f hf u]
      exact map_rat_smul (polar_form_add_monoid_hom f hf u) c y)

theorem polar_form_bilinear_apply (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    closed_ball_in_X f hf x y = class_preserves_equivalence f x y := rfl

end theta_series_lie_algebra.approximation_height_bounds.polar_form_parallelogram

namespace theta_series_lie_algebra.approximation_height_bounds

open Filter Topology theta_series_lie_algebra.approximation_height_bounds.polar_form_parallelogram

theorem quadratic_approximation_by_bilinear_form : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.range_el_three_inr := by
  intro A _ _ h C hpos hC
  have valuation_compat_2 : 2 * h 0 ≤ C := by
    have h_val_bound_10 := hC 0 0
    rw [add_zero, sub_zero] at h_val_bound_10
    have := (abs_le.mp h_val_bound_10).1
    linarith
  have c_nonneg_2 : 0 ≤ C := by linarith [hpos 0]
  have h_main_step : ∀ x, |h (x + x) - 4 * h x| ≤ 3 * C / 2 := by
    intro x
    have h1 := hC x x
    rw [sub_self] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    have := hpos 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let g : ℕ → A → ℝ := fun n x => h ((2 ^ n : ℕ) • x) / 4 ^ n
  have hX : ∀ (n : ℕ) (x : A), (2 ^ (n + 1) : ℕ) • x = (2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x := by
    intro n x
    rw [pow_succ, mul_two, add_nsmul]
  have reduce_polynomial_identity_to_S : ∀ x n, dist (g n x) (g (n + 1) x) ≤ 3 * C / 8 * (1 / 4) ^ n := by
    intro x n
    have e : g n x - g (n + 1) x = -(h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x) - 4 * h ((2 ^ n : ℕ) • x)) / 4 ^ (n + 1) := by
      simp only [g]
      rw [hX, pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
    have := h_main_step ((2 ^ n : ℕ) • x)
    rw [div_le_iff₀ (by positivity)]
    have e2 : 3 * C / 8 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) = 3 * C / 2 := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
      ring
    rw [e2]
    exact this
  have hcs : ∀ x, CauchySeq (fun n => g n x) := fun x =>
    cauchySeq_of_le_geometric (1 / 4) (3 * C / 8) (by norm_num) (reduce_polynomial_identity_to_S x)
  let f : A → ℝ := fun x => limUnder atTop (fun n => g n x)
  have ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := fun x => (hcs x).tendsto_limUnder
  have hnn : ∀ x, 0 ≤ f x := fun x =>
    ge_of_tendsto' (ht x) (fun n => div_nonneg (hpos _) (by positivity))
  have h_approx_bound_6 : ∀ x, |f x - h x| ≤ C := by
    intro x
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (3 * C / 8) (by norm_num) (reduce_polynomial_identity_to_S x) (ht x)
    have g_at_base : g 0 x = h x := by simp [g]
    rw [g_at_base, Real.dist_eq, abs_sub_comm] at this
    have g_inverse_lipschitz : 3 * C / 8 / (1 - 1 / 4 : ℝ) = C / 2 := by ring
    rw [g_inverse_lipschitz] at this
    linarith
  have embed_extended_into_augmented : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
    intro x y
    have drop_prefix_x : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop
        (𝓝 (f (x + y) + f (x - y) - 2 * f x - 2 * f y)) :=
      ((((ht _).add (ht _)).sub ((ht x).const_mul 2)).sub ((ht y).const_mul 2))
    have t0 : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
      rwa [mul_zero] at this
    have poly_size_bound : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) t0
      have e : g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y =
          (h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) + h ((2 ^ n : ℕ) • x - (2 ^ n : ℕ) • y)
            - 2 * h ((2 ^ n : ℕ) • x) - 2 * h ((2 ^ n : ℕ) • y)) / 4 ^ n := by
        simp only [g]
        rw [smul_add, smul_sub]
        field_simp
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
        div_le_iff₀ (by positivity)]
      have e2 : C * (1 / 4 : ℝ) ^ n * 4 ^ n = C := by
        rw [one_div, inv_pow]
        field_simp
      rw [e2]
      exact hC _ _
    have := tendsto_nhds_unique drop_prefix_x poly_size_bound
    linarith
  refine ⟨closed_ball_in_X f embed_extended_into_augmented, fun x y => ?_, fun x => ?_⟩
  · rw [polar_form_bilinear_apply, polar_form_bilinear_apply, frac_ring_poly_relation_is_symmetric f embed_extended_into_augmented]
  · rw [polar_form_bilinear_apply, polar_form_diag f embed_extended_into_augmented]
    exact ⟨hnn x, h_approx_bound_6 x⟩

end theta_series_lie_algebra.approximation_height_bounds

end
