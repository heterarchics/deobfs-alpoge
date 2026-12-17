module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_3.heights_valuations_kahler
private lemma finite_place_int_le_one_integral_point_heights (w : FinitePlace ℚ) (z : ℤ) : w (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun a b => FinitePlace.add_le w a b)

private lemma finite_place_gcd_bound (w : FinitePlace ℚ) {power_series_var power_series_y R : ℤ}
    (log_height_division_bound : ∀ q : ℤ, q ∣ power_series_var → q ∣ power_series_y → q ∣ R) : w (R : ℚ) ≤ max (w (power_series_var : ℚ)) (w (power_series_y : ℚ)) := by
  obtain ⟨k, hk⟩ := log_height_division_bound _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd power_series_var power_series_y : ℤ) : ℚ) = power_series_var * power_series_var.gcdA power_series_y + power_series_y * power_series_var.gcdB power_series_y := by
    exact_mod_cast Int.gcd_eq_gcd_ab power_series_var power_series_y
  calc w (R : ℚ) = w ((Int.gcd power_series_var power_series_y : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd power_series_var power_series_y : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (finite_place_int_le_one_integral_point_heights w k) (apply_nonneg                 w _)
    _ = w ((power_series_var : ℚ) * power_series_var.gcdA power_series_y + power_series_y * power_series_var.gcdB power_series_y) := by rw [mul_one, hb]
    _ ≤ max (w ((power_series_var : ℚ) * power_series_var.gcdA power_series_y)) (w ((power_series_y : ℚ) * power_series_var.gcdB power_series_y)) := FinitePlace.add_le w _ _
    _ ≤ max (w (power_series_var : ℚ)) (w (power_series_y : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (finite_place_int_le_one_integral_point_heights w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (finite_place_int_le_one_integral_point_heights                 w _))

private lemma finite_place_product_one_integral_point_heights (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := finite_place_int_le_one_integral_point_heights w a
  have hb := finite_place_int_le_one_integral_point_heights w b
  have ha0 := apply_nonneg w (a : ℚ)
  have corollary_Q := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma finite_place_add_one (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (finite_place_int_le_one_integral_point_heights w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma descent_local_bound (w : FinitePlace ℚ) {x y power_series_var power_series_y c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_congruence : x * power_series_var + y * power_series_y = c) (log_height_division_bound : ∀ q : ℤ, q ∣ power_series_var → q ∣ power_series_y → q ∣ R) :
    ∃ i : Fin 4, ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have h_choose_r : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (h_choose_r.trans_le hle), hu, Real.log_le_log h_choose_r hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := finite_place_int_le_one_integral_point_heights w x
  have hy1 := finite_place_int_le_one_integral_point_heights w y
  have hR1 := finite_place_int_le_one_integral_point_heights w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * power_series_var + y * power_series_y := by exact_mod_cast h_congruence.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * power_series_var)   ((y : ℚ) * power_series_y)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * power_series_var) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_le_one_integral_point_heights                     w _))
    have hY : w ((y : ℚ) * power_series_y) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_le_one_integral_point_heights                     w _))
    have house_one_le_one_house_function_and_theta_polynomials : w ((x : ℚ) * power_series_var) = 1 ∨ w ((y : ℚ)  * power_series_y) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases house_one_le_one_house_function_and_theta_polynomials with h | h
    · obtain ⟨hxu, h_diff_at_2⟩ := finite_place_product_one_integral_point_heights                     w h
      by_cases h_y_le_u_sq : w (y : ℚ) = 1
      · refine ⟨1, fun _ => h_y_le_u_sq, ?_⟩
        show w (R : ℚ) ≤ w (-(power_series_var : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, h_diff_at_2,    h_y_le_u_sq, div_one]
        exact hR1
      · have hy' := finite_place_add_one w h_y_le_u_sq
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(power_series_var : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, h_diff_at_2,    hy', div_one]
        exact hR1
    · obtain ⟨h_y_le_u_sq, phi_x_none_eq⟩ := finite_place_product_one_integral_point_heights                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((power_series_y : ℚ) / x)
        rw [map_div₀, phi_x_none_eq, hxu, div_one]
        exact hR1
      · have hx' := finite_place_add_one w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((power_series_y : ℚ) / (x + 1))
        rw [map_div₀, phi_x_none_eq, hx', div_one]
        exact hR1
  · have key := finite_place_gcd_bound w log_height_division_bound
    by_cases hxy : w (power_series_var : ℚ) ≤ w (power_series_y : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((power_series_y : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(power_series_var : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma archimedean_four_way_log_bound {n : ℕ} (hn : 1 ≤ n) {x y power_series_var power_series_y : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (log_height_eq_2 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(power_series_var : ℝ)| |(power_series_y : ℝ)|) :
    ∃ i : Fin 4, ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have h_extra_42 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have is_step_fn : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans h_extra_42
  have omega1_relation : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have h_min_spec : (0 : ℝ) ≤ max |(power_series_var : ℝ)| |(power_series_y : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have h_bound_ge : 0 < B * max |(power_series_var : ℝ)| |(power_series_y : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans log_height_eq_2)
  have hG : (0 : ℝ) < max |(power_series_var : ℝ)| |(power_series_y : ℝ)| := by
    rcases h_min_spec.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_bound_ge; exact absurd h_bound_ge (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have nonvanishing_log_representation : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(power_series_var : ℝ)| |(power_series_y : ℝ)|) := by
    have h := Real.log_le_log (pow_pos omega1_relation _) log_height_eq_2
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(power_series_var : ℝ)| |(power_series_y : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG omega1_relation) ht
    rw [Real.log_div hG.ne' omega1_relation.ne'] at h1
    linarith
  by_cases h : |(power_series_var : ℝ)| ≤ |(power_series_y : ℝ)|
  · have hq : max |(power_series_var : ℝ)| |(power_series_y : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((power_series_y : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) h_extra_42
    refine ⟨0, ?_, main _ hq⟩
    show (power_series_y : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG omega1_relation))
  · have hq : max |(power_series_var : ℝ)| |(power_series_y : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(power_series_var : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) is_step_fn
    refine ⟨1, ?_, main _ hq⟩
    show -(power_series_var : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG omega1_relation))

theorem product_formula_main_bound {n : ℕ} (hn : 1 ≤ n) {x y power_series_var power_series_y c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (h_congruence : x * power_series_var + y * power_series_y = c) (log_height_division_bound : ∀ q : ℤ, q ∣ power_series_var → q ∣ power_series_y → q ∣ R)
    (log_height_eq_2 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(power_series_var : ℝ)| |(power_series_y : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        normalized_log_sum_heights_valuations_kahler (fun v => ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] (a v))
          (fun w => ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, h_log_lower, hi₀⟩ := archimedean_four_way_log_bound hn hx hy log_height_eq_2
  choose b hb using fun w : FinitePlace ℚ => descent_local_bound w hx hy hR h_congruence log_height_division_bound
  refine ⟨fun _ => i₀, b, fun _ => h_log_lower, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have period_pair_lattice : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have h_log_pow_eq : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 period_pair_lattice), FinitePlace.prod_eq_inv_abs_norm period_pair_lattice,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] (b w))) := by
    rw [← h_log_pow_eq]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport period_pair_lattice) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have h_nonzero_conductor : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [normalized_log_sum_heights_valuations_kahler, Fintype.sum_unique, h_nonzero_conductor, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem thue_four_variable_bound {n : ℕ} (hn : 1 ≤ n) {x y power_series_var power_series_y c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_congruence : x * power_series_var + y * power_series_y = c) (log_height_division_bound : ∀ q : ℤ, q ∣ power_series_var → q ∣ power_series_y → q ∣ R)
    (log_height_eq_2 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(power_series_var : ℝ)| |(power_series_y : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        normalized_log_sum_heights_valuations_kahler (fun v => ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] (a v))
          (fun w => ![(power_series_y : ℚ) / x, -power_series_var / y, power_series_y / (x + 1), -power_series_var / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := product_formula_main_bound hn hx hy hR h_congruence log_height_division_bound log_height_eq_2
  exact ⟨a, b, h⟩
end valuation_height_bounds_3.Integral
