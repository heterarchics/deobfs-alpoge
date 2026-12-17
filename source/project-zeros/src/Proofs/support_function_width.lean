module

public import Proofs.trig_integral_bounds

@[expose] public section

open Bornology Real
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem width_triangle_sum_formula (p q r : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range ![p, q, r]) θ + support_function_set (Set.range ![p, q, r]) (θ + π) =
      (|support_function_theta θ (p - q)| + |support_function_theta θ (q - r)| + |support_function_theta θ (r - p)|) / 2 := by
  rw [support_function_triple, support_function_triple, shift_pi, shift_pi, shift_pi, sub_support_function_geometry,
    sub_support_function_geometry, sub_support_function_geometry]
  rcases abs_cases (support_function_theta θ p - support_function_theta θ q) with ⟨h1, h_coeff_eq_5⟩ | ⟨h1, h_coeff_eq_5⟩ <;>
  rcases abs_cases (support_function_theta θ q - support_function_theta θ r) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (support_function_theta θ r - support_function_theta θ p) with ⟨h3, h_g3_fixed⟩ | ⟨h3, h_g3_fixed⟩ <;>
  rw [h1, h2, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem width_four_points_cos_nonneg_support_function_geometry_3 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    support_function_set (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (support_function_theta θ !₂[a', 0]) (support_function_theta θ !₂[c', L]) := by
  refine le_antisymm (support_function_le_of_pointwise_bound fun i => ?_) (max_le
    (support_function_ge_support_point ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (support_function_ge_support_point ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  fin_cases i <;> simp [support_function_of_interval, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc h])

theorem width_four_points_cos_nonpos_support_function_geometry_3 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    support_function_set (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (support_function_theta θ !₂[a, 0]) (support_function_theta θ !₂[c, L]) := by
  refine le_antisymm (support_function_le_of_pointwise_bound fun i => ?_) (max_le
    (support_function_ge_support_point ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (support_function_ge_support_point ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  fin_cases i <;> simp [support_function_of_interval, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonpos_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonpos_right hc h])

theorem width_add_bottom_points_no_change (k : V → euclidean_plane) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    support_function_set (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = support_function_set (Set.range k) θ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨i', hi'⟩ := ha'
  have : Nonempty V := ⟨i⟩
  refine le_antisymm (support_function_le_of_pointwise_bound ?_) (support_function_le_of_pointwise_bound fun v =>
    support_function_ge_support_point (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl v) θ)
  rintro (v | j)
  · exact support_function_ge_support_point k v θ
  · fin_cases j
    · refine le_trans ?_ (support_function_ge_support_point k i θ)
      simp [support_function_of_interval, support_function_theta, hi]
      nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]
    · refine le_trans ?_ (support_function_ge_support_point k i' θ)
      simp [support_function_of_interval, support_function_theta, hi']
      nlinarith [mul_le_mul_of_nonneg_right (h i') hθ]

theorem width_add_bottom_points_sin_nonpos (k : V → euclidean_plane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    support_function_set (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (support_function_theta θ !₂[a, -d]) (support_function_theta θ !₂[a', -d]) := by
  refine le_antisymm (support_function_le_of_pointwise_bound ?_)
    (max_le (support_function_ge_support_point (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
      (support_function_ge_support_point (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, support_function_of_interval, support_function_of_interval, support_function_theta, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · right; nlinarith [mul_le_mul_of_nonneg_right h2 hc]
    · left; nlinarith [mul_le_mul_of_nonpos_right h1 hc]
  · fin_cases j <;> simp

theorem projection_bounded_by_segment_endpoints {p : euclidean_plane} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    support_function_theta θ p ≤ max (support_function_theta θ 0) (support_function_theta θ !₂[0, H]) := by
  rw [support_function_at_zero, support_function_of_interval, support_function_theta, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right; nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  · left; nlinarith [mul_le_mul_of_nonpos_right h1 hs]

theorem width_option_elim_reduction (y : V → euclidean_plane) {u v : V} {H : ℝ} (hu : y u = 0) (boolean_component_weight : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : euclidean_plane)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    support_function_set (Set.range fun o : Option V => o.elim b y) θ - support_function_set (Set.range y) θ =
      support_function_set (Set.range ![0, !₂[0, H], b]) θ - support_function_set (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (support_function_theta θ 0) (support_function_theta θ !₂[0, H]) ≤ support_function_set (Set.range y) θ :=
    max_le (by rw [← hu]; exact support_function_ge_support_point y u θ) (by rw [← boolean_component_weight]; exact support_function_ge_support_point y v θ)
  rw [support_function_option_elim, support_function_triple, support_function_pair]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := projection_bounded_by_segment_endpoints (θ := θ) (p := b) (H := H) (by nlinarith [hb.1]) hb.2.1 hb.2.2
    rw [max_eq_right (hb'.trans hM), ← max_assoc, max_eq_left hb', sub_self, sub_self]
  · have hS : support_function_set (Set.range y) θ = max (support_function_theta θ 0) (support_function_theta θ !₂[0, H]) :=
      le_antisymm (support_function_le_of_pointwise_bound fun w => projection_bounded_by_segment_endpoints (θ := θ) (p := y w) (H := H)
        (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2) hM
    rw [hS, max_comm (support_function_theta θ b), max_assoc]

theorem s_cos_le_sin {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  have h0 : 0 ≤ θ := (le_min hs (by positivity)).trans h1
  rcases eq_or_lt_of_le h2 with rfl | h2
  · simp
  have h_bound_cond : s ≤ θ := by
    rcases le_total s (π / 2) with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1; linarith
  have := h_bound_cond.trans (le_tan h0 h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩)] at this

theorem projection_bounded_by_vertical_segment {p : euclidean_plane} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    support_function_theta θ p ≤ support_function_theta θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  have h_aux_2 := le_min (div_nonneg hϖ hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  rw [support_function_theta, support_function_of_interval, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    have := s_cos_le_sin (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hc]
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := s_cos_le_sin (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem width_option_le_sum_elim (base : V → euclidean_plane) (k : V' → euclidean_plane) (t : euclidean_plane) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    support_function_set (Set.range fun o : Option V => o.elim t base) θ ≤
      support_function_set (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine support_function_le_of_pointwise_bound ?_
  rintro (_ | v)
  · show support_function_theta θ t ≤ _
    simpa only [Sum.elim_inr, hi, add_zero] using
      support_function_ge_support_point (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact support_function_ge_support_point (Sum.elim base fun i => t + k i) (.inl v) θ

theorem width_option_plus_k_le_sum_elim [Nonempty V'] (base : V → euclidean_plane) (k : V' → euclidean_plane) (t : euclidean_plane)
    (h : ∀ v, support_function_theta θ (base v) ≤ support_function_theta θ t) :
    support_function_set (Set.range fun o : Option V => o.elim t base) θ + support_function_set (Set.range k) θ ≤
      support_function_set (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : support_function_set (Set.range fun o : Option V => o.elim t base) θ ≤ support_function_theta θ t :=
    support_function_le_of_pointwise_bound fun o => by cases o; exacts [le_rfl, h _]
  have h2 : support_function_set (Set.range k) θ ≤
      support_function_set (Set.range (Sum.elim base fun i => t + k i)) θ - support_function_theta θ t :=
    support_function_le_of_pointwise_bound fun i => by
      rw [le_sub_iff_add_le, add_comm, ← add_support_function_geometry]
      exact support_function_ge_support_point (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem width_bounded_by_norm [Nonempty V'] {k : V' → euclidean_plane} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    support_function_set (Set.range k) θ ≤ δ :=
  support_function_le_of_pointwise_bound fun i => (le_abs_self _).trans ((support_function_bounded_by_norm θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem width_bounded_by_delta_times_s [Nonempty V'] {k : V' → euclidean_plane} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : support_function_set (Set.range k) θ ≤ δ * s := by
  refine support_function_le_of_pointwise_bound fun i => ?_
  obtain ⟨h_coeff_zero, hi⟩ := hk i
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have h_coeff_eq_5 : |k i 1| ≤ δ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h_coeff_eq_5
  rw [support_function_theta]
  nlinarith [mul_le_mul_of_nonneg_right h_coeff_zero hc, mul_le_mul_of_nonneg_right (le_abs_self (k i 1)) hs,
    mul_le_mul_of_nonneg_right h_coeff_eq_5 hs, mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) hδ]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
