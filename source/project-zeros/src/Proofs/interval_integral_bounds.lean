module

public import Proofs.windowed_grid_function
public import Proofs.step_exp_integral
public import Proofs.prime_sum_explicit_formula
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open scoped BigOperators

namespace spectral_character_approximation.smoothed_integral_transform_2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

namespace integrability_sum_exchange

theorem D_measurable_along_path {η' : ℝ} {f : ℝ → ℝ} (hst : lift_extension_condition η' f) : Measurable f := by
  have h : f = fun u => (fun k : ℤ => f (η' * k)) ⌊u / η'⌋ := funext hst
  have hm : Measurable fun u : ℝ => ⌊u / η'⌋ := Int.measurable_floor.comp (measurable_id.div_const η')
  have h2 := (measurable_of_countable (fun k : ℤ => f (η' * k))).comp hm
  rw [h]
  exact h2

theorem interval_integrable_finite_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) MeasureTheory.volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  funext u
  simp [Finset.sum_apply]

theorem interval_integrable_dominated {g h : ℝ → ℝ} (hg : Measurable g) (hh : Continuous h) (hb : ∀ u, |g u| ≤ h u) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  IntervalIntegrable.mono_fun' (hh.intervalIntegrable a b) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hb u)

theorem triple_sum_exchange_integrability_sum_exchange {α δ ε : Type*} (X : Finset α) (T : Finset δ) (K : δ → Finset ε) (f : α → δ → ε → ℝ) :
    ∑ x ∈ X, ∑ τ ∈ T, ∑ t ∈ K τ, f x τ t = ∑ τ ∈ T, ∑ t ∈ K τ, ∑ x ∈ X, f x τ t := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

theorem quintuple_sum_exchange {α β γ δ ε : Type*} (A : Finset α) (B : α → Finset β) (C : Finset γ) (T : Finset δ)
    (K : δ → Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, ∑ τ ∈ T, ∑ t ∈ K τ, f a b c τ t =
      ∑ τ ∈ T, ∑ t ∈ K τ, ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B a, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => triple_sum_exchange_integrability_sum_exchange C T K _
    _ = ∑ a ∈ A, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => triple_sum_exchange_integrability_sum_exchange (B a) T K _
    _ = _ := triple_sum_exchange_integrability_sum_exchange A T K _

end integrability_sum_exchange

theorem lower_bound_sieve_main (sh : G → ℕ → ℝ) (h_approx_cond_14 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |explicit_formula_smooth_sum sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (h_lift_mem_span : l < L) (one_point_weighted_sum_probabilistic_independence_bounds : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_good_step_2 : ∀ τ, lift_extension_condition η' (F τ))
    (left_kernel_of_one_minus_eps : ∀ τ, step_function_discontinuity_count η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (h_find_spec : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (h_good_step : ∀ τ, lift_extension_condition η' (P τ)) :
    weighted_integral_sum_spectral_character_approximation l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      smoothed_integral_transform sh K₀ Z (2 * L) F P := by
  classical
  choose K Δ hKc hK h_frobenius_defect_eq using fun τ =>
    step_function_exp_integral.step_function_decomposition_step_function_exp_integral hη hl (hF0 τ) (hFn τ) (hFs τ) (h_good_step_2 τ) (left_kernel_of_one_minus_eps τ)
  have moller_character_formula : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have l_pos : 0 < L := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have valuation_compat_3 : 0 ≤ |C| := abs_nonneg C
  have sum_abs_nonneg : ∀ τ, ∑ t ∈ K τ, Δ τ t = 0 := by
    intro τ
    have h := (h_frobenius_defect_eq τ l).symm
    rw [hFs τ l (Or.inr le_rfl)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t ht => (if_pos (hK τ t ht).2.1).symm
  have top_val_eq : weighted_integral_sum_spectral_character_approximation l F = ∑ τ, ∑ t ∈ K τ, Δ τ t * Real.exp (-t) := by
    unfold weighted_integral_sum_spectral_character_approximation
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← step_function_exp_integral.sum_step_exp_integral hl (fun t ht => ⟨(hK τ t ht).1, (hK τ t ht).2.1⟩) (sum_abs_nonneg τ)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [h_frobenius_defect_eq τ x]
  have integral_sum_nonneg : 0 ≤ weighted_integral_sum_spectral_character_approximation l F := by
    unfold weighted_integral_sum_spectral_character_approximation
    exact Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hl fun u _ => mul_nonneg (hF0 τ u) (Real.exp_pos _).le
  have h_measurable_5 : ∀ τ, Measurable (F τ) := fun τ => integrability_sum_exchange.D_measurable_along_path (h_good_step_2 τ)
  have p_eq_maximal_ideal : ∀ τ, Measurable (P τ) := fun τ => integrability_sum_exchange.D_measurable_along_path (h_good_step τ)
  have discr_abs_eq_nat_abs : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have poly_bound_2 : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], h_find_spec τ u⟩
  have hg : ∀ (s : ℝ) (τ σ : G),
      IntervalIntegrable (fun u => F τ (u - s) * P σ u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) := by
    intro s τ σ
    have h1 := h_measurable_5 τ
    have h2 := p_eq_maximal_ideal σ
    refine integrability_sum_exchange.interval_integrable_dominated (h := fun u => (n : ℝ) * n * Real.exp (-u)) (by fun_prop) (by fun_prop) ?_ _ _
    intro u
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (discr_abs_eq_nat_abs τ _) (poly_bound_2 σ u) (abs_nonneg _) quadratic_form_real_part_nonnegativity) (Real.exp_pos _).le
  have hPi : ∀ τ, IntervalIntegrable (P τ) MeasureTheory.volume 0 (2 * L) := fun τ =>
    integrability_sum_exchange.interval_integrable_dominated (h := fun _ => (n : ℝ)) (p_eq_maximal_ideal τ) continuous_const (poly_bound_2 τ) _ _
  have h_valuation_ge_one : ∀ τ (a b : ℝ), IntervalIntegrable (P τ) MeasureTheory.volume a b := fun τ a b =>
    integrability_sum_exchange.interval_integrable_dominated (h := fun _ => (n : ℝ)) (p_eq_maximal_ideal τ) continuous_const (poly_bound_2 τ) _ _
  have hA : smoothed_integral_transform sh K₀ Z (2 * L) F P = ∫ u in (0 : ℝ)..2 * L,
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u) := by
    unfold smoothed_integral_transform
    rw [intervalIntegral.integral_finsetSum fun p _ => integrability_sum_exchange.interval_integrable_finite_sum _ fun j _ =>
      (integrability_sum_exchange.interval_integrable_finite_sum _ fun c _ => (integrability_sum_exchange.interval_integrable_finite_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (integrability_sum_exchange.interval_integrable_finite_sum _ fun c _ => (integrability_sum_exchange.interval_integrable_finite_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun c _ =>
      (integrability_sum_exchange.interval_integrable_finite_sum _ fun τ _ => hg _ τ _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun τ _ => hg _ τ _]
  have hB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) =
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have key : ∀ (x : ℝ) (σ : G), ∑ τ, F τ x * P (σ * τ) u * Real.exp (-u) =
        ∑ τ, ∑ t ∈ K τ, if t ≤ x then Δ τ t * (P (σ * τ) u * Real.exp (-u)) else 0 := by
      intro x σ
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [h_frobenius_defect_eq τ x, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have last_component_7 : ∀ τ, ∀ t ∈ K τ,
        (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
          Real.log p * ∑ c : G, sh c p *
            (if t ≤ u - j * Real.log p then Δ τ t * (P (c ^ j * τ) u * Real.exp (-u)) else 0)) =
          ∑ σ : G, Δ τ t * (P (σ * τ) u * Real.exp (-u)) * explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) := by
      intro τ t ht
      have h_radial_scaling_diff : Real.exp (u - t) ≤ Z :=
        (Real.exp_le_exp.2 (by linarith [hu.2, (hK τ t ht).1])).trans one_point_weighted_sum_probabilistic_independence_bounds
      exact prime_sum_explicit_formula.explicit_formula_prime_sum_explicit sh K₀ h_radial_scaling_diff fun σ => Δ τ t * (P (σ * τ) u * Real.exp (-u))
    simp_rw [key]
    rw [← Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (last_component_7 τ)]
    simp only [Finset.mul_sum]
    exact integrability_sum_exchange.quintuple_sum_exchange _ _ _ _ _ _
  set schwarz_lemma_monotonicity : ℝ := |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * J * Real.exp (-(L - l) / 10) with h_e_eq_zero
  have h_degree_le : 0 ≤ schwarz_lemma_monotonicity := by positivity
  have hCB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      weighted_integral_sum_spectral_character_approximation l F * (∑ τ, P τ u) / Fintype.card G - schwarz_lemma_monotonicity ≤
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have log_bound_8 : weighted_integral_sum_spectral_character_approximation l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
        Δ τ t * (P (σ * τ) u * Real.exp (-u)) * (Real.exp (u - t) / Fintype.card G) := by
      have hP : ∀ τ, ∑ σ : G, P (σ * τ) u = ∑ σ, P σ u := fun τ =>
        Equiv.sum_comp (Equiv.mulRight τ) (fun σ => P σ u)
      rw [top_val_eq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : Real.exp (-u) * Real.exp (u - t) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hP τ, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← he]
      ring
    have log_height_bound : ∀ τ, ∀ t ∈ K τ, ∀ σ : G,
        |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤
          n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
      intro τ t ht σ
      obtain ⟨height_of_finite_family_nonneg, main_result_with_hypotheses_padic_matrix_lie_algebra, hΔ⟩ := hK τ t ht
      have hR : 0 ≤ (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) := by positivity
      rcases lt_or_ge u L with hul | hul
      · rw [hPs (σ * τ) u (Or.inl hul)]
        simpa using hR
      have hξ : 1 ≤ Real.exp (u - t) := Real.one_le_exp (by linarith)
      have hch := hC σ _ hξ
      have house_pow_le_pow_house : Real.exp (u - t) ^ (9 / 10 : ℝ) = Real.exp ((u - t) * (9 / 10)) := by
        rw [← Real.exp_mul]
      rw [house_pow_le_pow_house] at hch
      have exp_nilpotent_intertiner : Real.exp (-u) * Real.exp ((u - t) * (9 / 10)) ≤ Real.exp (-(L - l) / 10) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hX : Real.exp (-u) * |explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G| ≤
          |C| * Real.exp (-(L - l) / 10) := by
        calc _ ≤ Real.exp (-u) * (C * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
          _ ≤ Real.exp (-u) * (|C| * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = |C| * (Real.exp (-u) * Real.exp ((u - t) * (9 / 10))) := by ring
          _ ≤ |C| * Real.exp (-(L - l) / 10) := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner valuation_compat_3
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_of_nonneg (hP0 _ _)]
      have h_sigma_tau := h_find_spec (σ * τ) u
      have h_pow_ne_zero_4 := hP0 (σ * τ) u
      calc |Δ τ t| * (P (σ * τ) u * Real.exp (-u)) *
            |explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|
          = |Δ τ t| * (P (σ * τ) u * (Real.exp (-u) *
            |explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|)) := by ring
        _ ≤ n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
          gcongr
    have hdiff : (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t))) -
        weighted_integral_sum_spectral_character_approximation l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G) := by
      rw [log_bound_8]
      simp only [mul_sub, Finset.sum_sub_distrib]
    have habs : |∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤ schwarz_lemma_monotonicity := by
      calc _ ≤ ∑ τ, ∑ t ∈ K τ, ∑ σ : G, |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
                Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ τ : G, ∑ t ∈ K τ, ∑ _σ : G, (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) :=
            Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun t ht =>
              Finset.sum_le_sum fun σ _ => log_height_bound τ t ht σ
        _ ≤ ∑ alg_hom : G, (J : ℝ) * ((Fintype.card G : ℝ) * (n * (n * (|C| * Real.exp (-(L - l) / 10))))) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : ((K τ).card : ℝ) ≤ J := by exact_mod_cast hKc τ
            gcongr
        _ = schwarz_lemma_monotonicity := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_e_eq_zero]
            ring
    have := neg_abs_le (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (explicit_formula_smooth_sum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G))
    linarith
  have alg_indep_c : IntervalIntegrable (fun u =>
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) :=
    integrability_sum_exchange.interval_integrable_finite_sum _ fun p _ => integrability_sum_exchange.interval_integrable_finite_sum _ fun j _ =>
      (integrability_sum_exchange.interval_integrable_finite_sum _ fun c _ => (integrability_sum_exchange.interval_integrable_finite_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _
  have he_applied : IntervalIntegrable (fun u => weighted_integral_sum_spectral_character_approximation l F * (∑ τ, P τ u) / Fintype.card G - schwarz_lemma_monotonicity)
      MeasureTheory.volume 0 (2 * L) :=
    ((((integrability_sum_exchange.interval_integrable_finite_sum _ fun τ _ => hPi τ).const_mul (weighted_integral_sum_spectral_character_approximation l F)).div_const _).sub
      intervalIntegrable_const)
  have ideal_restriction_norm_bound : ∫ u in (0 : ℝ)..2 * L, (weighted_integral_sum_spectral_character_approximation l F * (∑ τ, P τ u) / Fintype.card G - schwarz_lemma_monotonicity) ≤
      smoothed_integral_transform sh K₀ Z (2 * L) F P := by
    rw [hA]
    refine intervalIntegral.integral_mono_on (by linarith) he_applied alg_indep_c fun u hu => ?_
    rw [hB u hu]
    exact hCB u hu
  have complex_sign_to_zmod2 : ∫ u in (0 : ℝ)..2 * L, (weighted_integral_sum_spectral_character_approximation l F * (∑ τ, P τ u) / Fintype.card G - schwarz_lemma_monotonicity) =
      weighted_integral_sum_spectral_character_approximation l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G - 2 * L * schwarz_lemma_monotonicity := by
    rw [intervalIntegral.integral_sub (((integrability_sum_exchange.interval_integrable_finite_sum _ fun τ _ => hPi τ).const_mul _).div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun τ _ => hPi τ, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hsplit : ∑ τ, ∫ u in L..2 * L, P τ u ≤ ∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u := by
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (h_valuation_ge_one τ 0 L) (h_valuation_ge_one τ L (2 * L))]
    have : 0 ≤ ∫ u in (0 : ℝ)..L, P τ u := intervalIntegral.integral_nonneg l_pos.le fun u _ => hP0 τ u
    linarith
  have hJ1 : (J : ℝ) ≤ J + 1 := by linarith
  have h_sum_bound_3 : 2 * L * schwarz_lemma_monotonicity ≤ 2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L *
      Real.exp (-(L - l) / 10) := by
    rw [h_e_eq_zero]
    have h0 : 0 ≤ 2 * L * (|C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.exp (-(L - l) / 10)) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ1 h0]
  have hmono : weighted_integral_sum_spectral_character_approximation l F * (∑ τ, ∫ u in L..2 * L, P τ u) / Fintype.card G ≤
      weighted_integral_sum_spectral_character_approximation l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G := by
    gcongr
  linarith

end spectral_character_approximation.smoothed_integral_transform_2
