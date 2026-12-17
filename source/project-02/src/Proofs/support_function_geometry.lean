module

public import Proofs.sin_cos_integral_bounds

@[expose] public section

open Bornology Real
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem max_min_abs_identity (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem width_three_points_identity (p q r : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range ![p, q, r]) θ + support_function_set (Set.range ![p, q, r]) (θ + π) =
      (|support_function_theta θ (p - q)| + |support_function_theta θ (q - r)| + |support_function_theta θ (r - p)|) / 2 := by
  simp only [support_of_triple, shift_pi, sub_support_function_geometry, max_min_abs_identity]

theorem width_four_points_cos_nonneg_support_function_geometry_2 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    support_function_set (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (support_function_theta θ !₂[a', 0]) (support_function_theta θ !₂[c', L]) := by
  refine le_antisymm (support_of_range_le_uniform_bound fun i => ?_) (max_le
    (support_le_sup_of_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (support_le_sup_of_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : support_function_theta θ !₂[a, 0] ≤ support_function_theta θ !₂[a', 0] := by
    simpa only [basis_pair_support_function_geometry, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : support_function_theta θ !₂[c, L] ≤ support_function_theta θ !₂[c', L] := by
    simpa only [basis_pair_support_function_geometry, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem width_four_points_cos_nonpos_support_function_geometry_2 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    support_function_set (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (support_function_theta θ !₂[a, 0]) (support_function_theta θ !₂[c, L]) := by
  refine le_antisymm (support_of_range_le_uniform_bound fun i => ?_) (max_le
    (support_le_sup_of_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (support_le_sup_of_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : support_function_theta θ !₂[a', 0] ≤ support_function_theta θ !₂[a, 0] := by
    simpa only [basis_pair_support_function_geometry, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : support_function_theta θ !₂[c', L] ≤ support_function_theta θ !₂[c, L] := by
    simpa only [basis_pair_support_function_geometry, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem support_expansion_lower_bound_invariant (k : V → euclidean_plane) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    support_function_set (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = support_function_set (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → support_function_theta θ !₂[x, -d] ≤ support_function_set (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (support_le_sup_of_range k i θ)
    rw [basis_pair_support_function_geometry, support_function_theta]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (support_of_range_le_uniform_bound ?_)
    (support_of_range_le_uniform_bound fun i => support_le_sup_of_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact support_le_sup_of_range k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem support_expansion_upper_bound_formula (k : V → euclidean_plane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    support_function_set (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (support_function_theta θ !₂[a, -d]) (support_function_theta θ !₂[a', -d]) := by
  refine le_antisymm (support_of_range_le_uniform_bound ?_) (max_le
    (support_le_sup_of_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (support_le_sup_of_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, basis_pair_support_function_geometry, basis_pair_support_function_geometry, support_function_theta]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem support_point_bound_by_origin_and_height {p : euclidean_plane} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    support_function_theta θ p ≤ max (support_function_theta θ 0) (support_function_theta θ !₂[0, H]) := by
  rw [zero_support_function_geometry, basis_pair_support_function_geometry, support_function_theta]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem option_elim_support_difference_equals_three_point (y : V → euclidean_plane) {u v : V} {H : ℝ} (hu : y u = 0) (frame_derivative_formula : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : euclidean_plane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    support_function_set (Set.range fun o : Option V => o.elim b y) θ - support_function_set (Set.range y) θ =
      support_function_set (Set.range ![0, !₂[0, H], b]) θ - support_function_set (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have h_edge_surj : max (support_function_theta θ 0) (support_function_theta θ !₂[0, H]) ≤ support_function_set (Set.range y) θ :=
    max_le (hu ▸ support_le_sup_of_range y u θ) (frame_derivative_formula ▸ support_le_sup_of_range y v θ)
  rw [support_of_option_range, support_of_triple, support_of_pair, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := support_point_bound_by_origin_and_height (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans h_edge_surj), max_eq_left hle, sub_self, sub_self]
  · have heq : support_function_set (Set.range y) θ = max (support_function_theta θ 0) (support_function_theta θ !₂[0, H]) :=
      le_antisymm (support_of_range_le_uniform_bound fun w =>
        support_point_bound_by_origin_and_height (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) h_edge_surj
    rw [heq, max_comm]

theorem s_cos_le_sin_for_small_angle {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have h_bound_cond_2 : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := h_bound_cond_2.trans (le_tan (hs.trans h_bound_cond_2) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem support_point_on_axis_le_vertical {p : euclidean_plane} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    support_function_theta θ p ≤ support_function_theta θ !₂[0, H] := by
  rw [basis_pair_support_function_geometry, support_function_theta, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have eventually_near_zero_3 := s_cos_le_sin_for_small_angle (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at eventually_near_zero_3
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans eventually_near_zero_3
  · have eventually_near_zero_3 := s_cos_le_sin_for_small_angle (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at eventually_near_zero_3
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem option_elim_support_le_sum_elim (base : V → euclidean_plane) (k : V' → euclidean_plane) (t : euclidean_plane) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    support_function_set (Set.range fun o : Option V => o.elim t base) θ ≤ support_function_set (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine support_of_range_le_uniform_bound ?_
  rintro (_ | v)
  · simpa [hi] using support_le_sup_of_range (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact support_le_sup_of_range (Sum.elim base fun i => t + k i) (.inl v) θ

theorem option_elim_plus_k_support_le_sum_elim [Nonempty V'] (base : V → euclidean_plane) (k : V' → euclidean_plane) (t : euclidean_plane)
    (h : ∀ v, support_function_theta θ (base v) ≤ support_function_theta θ t) :
    support_function_set (Set.range fun o : Option V => o.elim t base) θ + support_function_set (Set.range k) θ ≤
      support_function_set (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : support_function_set (Set.range fun o : Option V => o.elim t base) θ ≤ support_function_theta θ t := by
    refine support_of_range_le_uniform_bound ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : support_function_set (Set.range k) θ ≤ support_function_set (Set.range (Sum.elim base fun i => t + k i)) θ - support_function_theta θ t :=
    support_of_range_le_uniform_bound fun i => by
      rw [le_sub_iff_add_le', ← add_support_function_geometry]
      exact support_le_sup_of_range (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem support_bounded_by_norm [Nonempty V'] {k : V' → euclidean_plane} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    support_function_set (Set.range k) θ ≤ δ :=
  support_of_range_le_uniform_bound fun i => (le_abs_self _).trans ((support_function_bounded_by_norm θ _).trans (hk i))

omit [Fintype V'] in
theorem support_bounded_by_delta_times_s [Nonempty V'] {k : V' → euclidean_plane} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : support_function_set (Set.range k) θ ≤ δ * s := by
  refine support_of_range_le_uniform_bound fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have from_membership : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul from_membership ((sin_le h0).trans h1) hs hδ
  rw [support_function_theta]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
