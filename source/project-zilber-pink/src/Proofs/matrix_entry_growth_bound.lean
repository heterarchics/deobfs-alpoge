import Mathlib
import Proofs.good_uniformization_hypotheses
import Proofs.symmetric_matrix_foundation_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem analytic_image_bound_implies_negligible_real : main_implication_negligible := by
  rintro unit_shift_lemma k hk ⟨C, hC⟩ ε hε
  let T : Set ℝ := (fun u : ℂ => ((k u).im + C) / u.im) '' bounded_coefficient_condition_bounded_growth_radical
  have hT : BddBelow T := ⟨-C, by
    rintro _ ⟨u, hu, rfl⟩
    have := (abs_le.1 (hC u hu)).1
    rw [le_div_iff₀ hu]
    linarith⟩
  obtain ⟨_, ⟨u0, hu0, rfl⟩, h0⟩ := Real.lt_sInf_add_pos (s := T) ⟨_, I, by simp [bounded_coefficient_condition_bounded_growth_radical], rfl⟩ (show 0 < ε / 11 by positivity)
  set c := sInf T with hc
  have y0_in_domain_X : 0 < u0.im := hu0
  have h1 : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, c * u.im ≤ (k u).im + C := fun u hu => (le_div_iff₀ hu).1 (csInf_le hT ⟨u, hu, rfl⟩)
  rw [div_lt_iff₀ y0_in_domain_X] at h0
  let f : ℂ → ℂ := fun u => k u - c * u + (C + ε / 11 * u0.im : ℝ) * I
  have hasFDeriv_re_of_hasDerivAt : ∀ u, (f u).re = (k u).re - c * u.re := fun u => by simp [f]
  have hasFDeriv_im_of_hasDerivAt : ∀ u, (f u).im = (k u).im - c * u.im + (C + ε / 11 * u0.im) := fun u => by simp [f]
  have hm : Set.MapsTo (fun z : ℂ => u0.re + u0.im * z) bounded_coefficient_condition_bounded_growth_radical bounded_coefficient_condition_bounded_growth_radical := fun z hz => by
    simpa [bounded_coefficient_condition_bounded_growth_radical] using mul_pos y0_in_domain_X hz
  have h2 := unit_shift_lemma (fun z => f (u0.re + u0.im * z))
    (DifferentiableOn.comp (g := f) ((hk.sub (by fun_prop)).add_const _) (by fun_prop) hm) fun z hz => by
      have := h1 _ (hm hz)
      have h3 : 0 < ε / 11 * u0.im := by positivity
      show 0 < (f _).im
      rw [hasFDeriv_im_of_hasDerivAt]
      linarith
  refine ⟨max (1 + |u0.re| + u0.im) ((|(f u0).re| + |c|) / (ε / 11)), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have a0 := abs_nonneg u0.re
  have one_le_y_x : 0 < u.im := by linarith
  have hz : ((u - u0.re) / u0.im).im = u.im / u0.im := by simp [div_ofReal_im]
  have h3 := (h2 ((u - u0.re) / u0.im) (by
    show (0 : ℝ) < im _
    rw [hz]
    positivity)).2
  have y2 : (u0.im : ℂ) ≠ 0 := by exact_mod_cast y0_in_domain_X.ne'
  simp only [mul_div_cancel₀ _ y2, add_sub_cancel, re_add_im] at h3
  have h4 : entropy_bound_function ((u - u0.re) / u0.im) ≤ 5 * u.im / u0.im := by
    have bound_iterated : (u.re - u0.re) ^ 2 ≤ u.im ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hx).1, le_abs_self u0.re])
      (by linarith [(abs_le.1 hx).2, neg_abs_le u0.re])
    rw [entropy_bound_function, hz, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, hz, div_ofReal_re, sub_re, ofReal_re, I_re, I_im, add_zero]
    field_simp
    nlinarith
  have h5 : 0 ≤ (f u0).im := by
    have := h1 u0 hu0
    have h3 : 0 < ε / 11 * u0.im := by positivity
    rw [hasFDeriv_im_of_hasDerivAt]
    linarith
  have reduction_coordinate_height_dichotomy : |(f u).re - (f u0).re| ≤ 10 * (ε / 11 * u.im) := by
    refine le_trans ?_ (h3.trans ((mul_le_mul h4 (show _ ≤ 2 * (ε / 11 * u0.im) by rw [hasFDeriv_im_of_hasDerivAt]; linarith) h5
      (by positivity)).trans_eq (by field_simp; norm_num)))
    simpa using abs_re_le_norm (f u - (starRingEnd ℂ) (f u0))
  have h7 : |c * u.re| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  rw [hasFDeriv_re_of_hasDerivAt u, abs_le] at reduction_coordinate_height_dichotomy
  rw [abs_le] at h7 ⊢
  constructor <;> linarith [le_abs_self (f u0).re, neg_abs_le (f u0).re]

theorem one_le_bound_B_on_upper_half_plane {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) : 1 ≤ entropy_bound_function u := by
  have h : 0 < u.im := hu
  rw [entropy_bound_function, le_div_iff₀ h, Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [mul_self_nonneg (u.re + 0)]

variable {g : ℕ}

theorem quadratic_form_inequalities (unit_shift_lemma : analytic_image_bound) {β : ℂ → upper_triangle_function g} (hβ : AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical) (hm : Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g))
    (m : Fin g → ℝ) (h0 : m ≠ 0) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) :
    m ⬝ᵥ (sym (β I)).map im *ᵥ m ≤ entropy_bound_function u * (m ⬝ᵥ (sym (β u)).map im *ᵥ m) ∧
      ‖∑ i, ∑ j, (m i : ℂ) * (sym (β u) i j * m j)‖ ≤ 2 * ‖∑ i, ∑ j, (m i : ℂ) * (sym (β I) i j * m j)‖ * entropy_bound_function u := by
  have hasFDeriv_im_of_hasDerivAt : ∀ τ : triplet_structure g, (∑ i, ∑ j, (m i : ℂ) * (τ i j * m j)).im = m ⬝ᵥ τ.map im *ᵥ m := fun τ => by
    simp [dotProduct, mulVec, Finset.mul_sum]
  obtain ⟨h1, h2⟩ := unit_shift_lemma (fun z => ∑ i, ∑ j, (m i : ℂ) * (sym (β z) i j * m j))
    (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ z hz =>
      (((sym_entry_analytic (hβ z hz) i j).differentiableAt.mul_const _).const_mul _).differentiableWithinAt)
    (fun z hz => by
      show (0 : ℝ) < im _
      rw [hasFDeriv_im_of_hasDerivAt]
      simpa using (hm hz).2.dotProduct_mulVec_pos h0) u hu
  have hk := one_le_bound_B_on_upper_half_plane hu
  refine ⟨by rwa [hasFDeriv_im_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt, div_le_iff₀' (by linarith)] at h1, ?_⟩
  set a := ∑ i, ∑ j, (m i : ℂ) * (sym (β I) i j * m j)
  have h3 := norm_le_norm_sub_add _ ((starRingEnd ℂ) a) |>.trans (add_le_add h2 (Complex.norm_conj a).le)
  nlinarith [im_le_norm a, norm_nonneg a]

theorem inverse_diagonal_bound_posdef {Y covering_property_fast_growing_bounds_algebraic : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) (log_height_nonneg_2 : covering_property_fast_growing_bounds_algebraic.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ m, m ≠ 0 → m ⬝ᵥ covering_property_fast_growing_bounds_algebraic *ᵥ m ≤ κ * (m ⬝ᵥ Y *ᵥ m)) (i : Fin g) : Y⁻¹ i i ≤ κ * covering_property_fast_growing_bounds_algebraic⁻¹ i i := by
  have e : ∀ Z : Matrix (Fin g) (Fin g) ℝ, Z.PosDef → Z *ᵥ (fun j => Z⁻¹ j i) = Pi.single i 1 := fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
    funext j
    have := congrFun (congrFun (mul_nonsing_inv Z one_point_weighted_sum_probabilistic_independence_bounds.det_pos.ne'.isUnit) j) i
    rw [one_apply] at this
    rw [Pi.single_apply]
    exact this
  have h1 := h (fun j => Y⁻¹ j i) fun h0 => hY.inv.diag_pos.ne' (congrFun h0 i)
  have h2 := log_height_nonneg_2.posSemidef.dotProduct_mulVec_nonneg ((fun j => Y⁻¹ j i) - κ • fun j => covering_property_fast_growing_bounds_algebraic⁻¹ j i)
  have h3 : (fun j => covering_property_fast_growing_bounds_algebraic⁻¹ j i) ⬝ᵥ covering_property_fast_growing_bounds_algebraic *ᵥ (fun j => Y⁻¹ j i) = Y⁻¹ i i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show covering_property_fast_growing_bounds_algebraicᵀ = covering_property_fast_growing_bounds_algebraic from log_height_nonneg_2.1.eq, e covering_property_fast_growing_bounds_algebraic log_height_nonneg_2, single_dotProduct, one_mul]
  rw [e Y hY, dotProduct_single, mul_one] at h1
  simp only [star_trivial, mulVec_sub, mulVec_smul, e covering_property_fast_growing_bounds_algebraic log_height_nonneg_2, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, h3, dotProduct_single, smul_eq_mul, mul_one, Pi.sub_apply, Pi.smul_apply] at h2
  exact le_of_mul_le_mul_left (by linarith) hκ

theorem offdiag_bound_posdef {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef) (i j : n) :
    |H i j| ≤ H i i + H j j := by
  have h1 := hH.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hH.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have h3 : H j i = H i j := hH.1.apply i j
  have h4 := hH.diag_pos (i := i)
  have h5 := hH.diag_pos (i := j)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem conjunction_implies_matrix_entry_growth_bound : main_implication_matrix_bound := by
  intro delta_x_expansion_sum delta_eq_difference h_main_implication unit_shift_lemma g β hβ hm
  have hI : I ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]
  have low : ∀ β : ℂ → upper_triangle_function g, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g) → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i,
      upper_to_real_block (β u) (.inr i) (.inl i) ≤ entropy_bound_function u * upper_to_real_block (β I) (.inr i) (.inl i) := fun β hβ hm u hu i =>
    inverse_diagonal_bound_posdef (hm hu).2 (hm hI).2 (by linarith [one_le_bound_B_on_upper_half_plane hu]) (fun m h0 => (quadratic_form_inequalities unit_shift_lemma hβ hm m h0 hu).1) i
  let γ : multiplicative_submultiplicative g := SymplecticGroup.symJ (Fin g) ℤ
  have left_kernel_of_one_minus_eps : coord_is_special ℝ γ = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [γ, coord_is_special, Matrix.J, one_apply]
  have hJ' : coord_is_special ℝ γ⁻¹ = -Matrix.J (Fin g) ℝ := by
    have h1 : coord_is_special ℝ γ * coord_is_special ℝ γ⁻¹ = 1 := by
      have := (Matrix.map_mul (f := Int.castRingHom ℝ) (L := γ.1) (M := (γ⁻¹).1)).symm
      rw [← Submonoid.coe_mul, mul_inv_cancel] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    rw [← Matrix.inv_eq_right_inv h1, left_kernel_of_one_minus_eps, J_inv]
  let H : ℂ → matrix_over g ℝ := fun u => -(Matrix.J (Fin g) ℝ * upper_to_real_block (β u))
  have e1 : ∀ u i b, H u (.inl i) b = upper_to_real_block (β u) (.inr i) b := fun u i b => by
    simp [H, Matrix.mul_apply, Matrix.J, one_apply]
  have e2 : ∀ u i b, H u (.inr i) b = -upper_to_real_block (β u) (.inl i) b := fun u i b => by
    simp [H, Matrix.mul_apply, Matrix.J, one_apply]
  have g_inverse_lipschitz : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i, upper_to_real_block (extend_action γ (β u)) (.inr i) (.inl i) = H u (.inr i) (.inr i) := fun u hu i => by
    rw [((h_main_implication g).2.2 γ).2 _ (hm hu), conjugate_by_gamma_group_action_analytic_solution, left_kernel_of_one_minus_eps, hJ', e2]
    simp [Matrix.mul_apply, Matrix.J, one_apply]
  have hd : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ a, H u a a ≤ entropy_bound_function u * H I a a := by
    rintro u hu (i | i)
    · rw [e1, e1]
      exact low β hβ hm u hu i
    · rw [← g_inverse_lipschitz u hu, ← g_inverse_lipschitz I hI]
      exact low _ (((h_main_implication g).2.2 γ).1.comp hβ hm) (fun z hz => ((delta_eq_difference g).2.2.2 γ _ (hm hz)).2.1) u hu i
  have A : ∀ p, ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖β u p‖ ≤ C * entropy_bound_function u := fun p => by
    have to_mvpolynomial : ∀ (τ : triplet_structure g) (a b : Fin g), ∑ i, ∑ j, ((Pi.single a 1 + Pi.single b 1 : Fin g → ℝ) i : ℂ) *
        (τ i j * (Pi.single a 1 + Pi.single b 1 : Fin g → ℝ) j) = τ a a + τ a b + (τ b a + τ b b) := fun τ a b => by
      simp [Pi.single_apply, apply_ite ofReal, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have F : ∀ a b : Fin g, ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical,
        ‖sym (β u) a a + sym (β u) a b + (sym (β u) b a + sym (β u) b b)‖ ≤ C * entropy_bound_function u := fun a b =>
      ⟨_, fun u hu => to_mvpolynomial _ a b ▸ (quadratic_form_inequalities unit_shift_lemma hβ hm _ (fun h => by
        have := congrFun h a
        simp only [Pi.add_apply, Pi.single_apply, if_true, Pi.zero_apply] at this
        split_ifs at this <;> norm_num at this) hu).2⟩
    obtain ⟨C1, h1⟩ := F p.1.1 p.1.2
    obtain ⟨main_rank_bound, h2⟩ := F p.1.1 p.1.1
    obtain ⟨ring_hom_commutes, h3⟩ := F p.1.2 p.1.2
    refine ⟨(4 * C1 + main_rank_bound + ring_hom_commutes) / 8, fun u hu => ?_⟩
    have h4 : sym (β u) p.1.1 p.1.2 = β u p := congrFun (sym_inv_x (β u)) p
    have h5 : sym (β u) p.1.2 p.1.1 = β u p := (congrFun (congrFun (sym_matrix_is_symmetric (β u)) _) _).trans h4
    have reduction_coordinate_height_dichotomy := h1 u hu
    have h7 := h2 u hu
    have z_sub_x_ne_zero := h3 u hu
    rw [h4, h5] at reduction_coordinate_height_dichotomy
    generalize sym (β u) p.1.1 p.1.1 = x, sym (β u) p.1.2 p.1.2 = y, β u p = z at *
    have h_sub_ne_zero := (norm_sub_le (4 * (x + z + (z + y)) - (x + x + (x + x))) (y + y + (y + y))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [show 4 * (x + z + (z + y)) - (x + x + (x + x)) - (y + y + (y + y)) = 8 * z by ring, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_ofNat] at h_sub_ne_zero
    linarith
  choose C hC using A
  obtain ⟨C1, h1⟩ := (Set.finite_range C).bddAbove
  obtain ⟨main_rank_bound, h2⟩ := (Set.finite_range fun a => H I a a).bddAbove
  refine ⟨max C1 (2 * main_rank_bound), fun u hu => ?_⟩
  have hk := zero_le_one.trans (one_le_bound_B_on_upper_half_plane hu)
  have hH : ∀ a b, |H u a b| ≤ max C1 (2 * main_rank_bound) * entropy_bound_function u := fun a b => by
    have h3 := mul_le_mul_of_nonneg_left (h2 ⟨a, rfl⟩) hk
    have h4 := mul_le_mul_of_nonneg_left (h2 ⟨b, rfl⟩) hk
    have h5 := mul_le_mul_of_nonneg_right (le_max_right C1 (2 * main_rank_bound)) hk
    linarith [offdiag_bound_posdef (H := H u) (delta_x_expansion_sum g _ (hm hu)).2.1.2.2 a b, hd u hu a, hd u hu b]
  refine ⟨fun p => (hC p u hu).trans (mul_le_mul_of_nonneg_right ((h1 ⟨p, rfl⟩).trans (le_max_left _ _)) hk), ?_⟩
  rintro (i | i) b
  · rw [← abs_neg, ← e2]
    exact hH _ _
  · rw [← e1]
    exact hH _ _

end theta_series_lie_algebra.good_uniformization_hypotheses
