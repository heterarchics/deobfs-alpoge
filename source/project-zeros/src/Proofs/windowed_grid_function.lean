module

public import Proofs.explicit_formula_smooth_sum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Proofs.periodic_step_function

@[expose] public section

noncomputable section

open scoped BigOperators

namespace spectral_character_approximation

open periodic_step_function_grid_properties

variable {G : Type*} [Group G] [Fintype G]

def box_expand (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun τ u =>
  if L ≤ ⌊u / η'⌋ * η' ∧ (⌊u / η'⌋ + 1) * η' ≤ 2 * L then
    n - max (F τ (⌊u / η'⌋ * η' - L)) (F τ ((⌊u / η'⌋ + 1) * η' - L))
  else 0

def grid_count_param (η' : ℝ) : ℕ := ⌊Real.log 2 / η'⌋₊

def grid_index_bound (η' L : ℝ) : ℕ := ⌈L / (η' * grid_count_param η')⌉₊ + 1

def indexed_windowed_function (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) : G → ℝ → ℝ := fun τ u =>
  if ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ) = i then box_expand η' L n F τ u else 0

private theorem windowed_at_grid_point {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ} (hη : 0 < η') (τ : G) (k : ℤ) :
    box_expand η' L n F τ ((k : ℝ) * η') = if L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ ((k : ℝ) * η' - L)) (F τ (((k : ℝ) + 1) * η' - L)) else 0 := by
  simp only [box_expand, floor_integer_multiple_div hη]

section Block

variable {η' l L : ℝ} {n J : ℕ} {F : G → ℝ → ℝ}

theorem windowed_nonneg (hFn : ∀ τ u, F τ u ≤ n) (τ : G) (u : ℝ) : 0 ≤ box_expand η' L n F τ u := by
  simp only [box_expand]
  split_ifs
  · exact sub_nonneg.2 (max_le (hFn τ _) (hFn τ _))
  · exact le_rfl

theorem windowed_le_n (hF0 : ∀ τ u, 0 ≤ F τ u) (τ : G) (u : ℝ) : box_expand η' L n F τ u ≤ n := by
  simp only [box_expand]
  split_ifs
  · exact sub_le_self _ ((hF0 τ _).trans (le_max_left _ _))
  · exact Nat.cast_nonneg n

theorem windowed_vanishes_outside (hη : 0 < η') (τ : G) {u : ℝ} (hu : u < L ∨ 2 * L ≤ u) : box_expand η' L n F τ u = 0 := by
  simp only [box_expand]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := floor_div_eta_bounds hη u
  rcases hu with hu | hu <;> linarith

theorem windowed_step_function_property (hη : 0 < η') (τ : G) : lift_extension_condition η' (box_expand η' L n F τ) := by
  intro u
  simp only [box_expand, floor_eta_times_floor_div hη]

theorem windowed_integer_valued (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n) (h_rank_function : ∀ τ u, ∃ m : ℕ, F τ u = m)
    (τ : G) (u : ℝ) : ∃ m : ℕ, box_expand η' L n F τ u = m := by
  simp only [box_expand]
  split_ifs
  · obtain ⟨m1, hm1⟩ := h_rank_function τ (⌊u / η'⌋ * η' - L)
    obtain ⟨double_poly_map, exponential_inverse_for_level_two⟩ := h_rank_function τ ((⌊u / η'⌋ + 1) * η' - L)
    have h1 : (m1 : ℝ) ≤ n := by rw [← hm1]; exact hFn τ _
    have h2 : (double_poly_map : ℝ) ≤ n := by rw [← exponential_inverse_for_level_two]; exact hFn τ _
    have hmax : max m1 double_poly_map ≤ n := max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨n - max m1 double_poly_map, ?_⟩
    rw [hm1, exponential_inverse_for_level_two, Nat.cast_sub hmax, Nat.cast_max]
  · exact ⟨0, by simp⟩

theorem shifted_sum_bound (hη : 0 < η') (hFn : ∀ τ u, F τ u ≤ n) (h_good_step_2 : ∀ τ, lift_extension_condition η' (F τ)) (τ : G) (u : ℝ) :
    F τ u + box_expand η' L n F τ (u + L) ≤ n := by
  simp only [box_expand]
  split_ifs with h
  · obtain ⟨c1, c2⟩ := floor_div_eta_bounds hη (u + L)
    have hs := eta_periodic_step_function_value hη (h_good_step_2 τ) (a := (⌊(u + L) / η'⌋ : ℝ) * η' - L) (u := u)
      (by linarith) (by linarith)
    have e : (⌊(u + L) / η'⌋ : ℝ) * η' - L + η' = ((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L := by ring
    rw [e] at hs
    rcases hs with hs | hs
    · rw [hs]
      linarith [le_max_left (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
    · rw [hs]
      linarith [le_max_right (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
  · rw [add_zero]
    exact hFn τ u

private theorem integral_lower_bound_spectral_character_approximation (hη : 0 < η') (hl : 0 ≤ l) (h_lift_mem_span : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_good_step_2 : ∀ τ, lift_extension_condition η' (F τ))
    (left_kernel_of_one_minus_eps : ∀ τ, step_function_discontinuity_count η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    (n : ℝ) * L - (∫ u in (0 : ℝ)..l, F τ u) - n * η' * (J + 4) ≤ ∫ u in L..2 * L, box_expand η' L n F τ u := by
  have h_analytic_transcendence := left_kernel_of_one_minus_eps τ
  unfold step_function_discontinuity_count at h_analytic_transcendence
  obtain ⟨computable_predicate_equivalences, h_scaled_product_cont⟩ : ∃ computable_predicate_equivalences : Finset ℤ, computable_predicate_equivalences = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_scaled_product_cont] at h_analytic_transcendence
  obtain ⟨B, b_def⟩ : ∃ B : Finset ℤ,
      B = insert ⌊L / η'⌋ (insert ⌊2 * L / η'⌋ (computable_predicate_equivalences.image (· - ⌊-L / η'⌋))) := ⟨_, rfl⟩
  have hBc : (B.card : ℝ) ≤ J + 4 := by
    have h1 : B.card ≤ computable_predicate_equivalences.card + 2 := by
      rw [b_def]
      exact insert_image_card_bound _ _ _ _
    have h2 : B.card ≤ J + 4 := by omega
    exact_mod_cast h2
  have h_measurable_5 : Measurable (F τ) := implies_measurable (h_good_step_2 τ)
  have interval_integrable_2 : IntervalIntegrable (fun u => F τ (u - L)) MeasureTheory.volume L (2 * L) :=
    bounded_measurable_interval_integrable_periodic_step_function_grid_properties (h_measurable_5.comp (measurable_id.sub_const L)) n
      (fun u => by show |F τ (u - L)| ≤ n; rw [abs_of_nonneg (hF0 τ _)]; exact hFn τ _) _ _
  have ib : IntervalIntegrable (fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      MeasureTheory.volume L (2 * L) :=
    bounded_measurable_interval_integrable_periodic_step_function_grid_properties (implies_measurable (η' := η') (f := fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      (fun u => by simp only [floor_eta_times_floor_div hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have inner_product_form : IntervalIntegrable (box_expand η' L n F τ) MeasureTheory.volume L (2 * L) :=
    bounded_measurable_interval_integrable_periodic_step_function_grid_properties (implies_measurable (windowed_step_function_property hη τ)) n
      (fun u => by rw [abs_of_nonneg (windowed_nonneg hFn τ u)]; exact windowed_le_n hF0 τ u) _ _
  have existence_special_eigenvector : ∀ u ∈ Set.Icc L (2 * L),
      ((n : ℝ) - F τ (u - L)) - n * (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ box_expand η' L n F τ u := by
    intro u hu
    by_cases hk : ⌊u / η'⌋ ∈ B
    · rw [if_pos hk, mul_one]
      linarith [hF0 τ (u - L), windowed_nonneg (η' := η') (L := L) hFn τ u]
    · rw [if_neg hk, mul_zero, sub_zero]
      rw [b_def] at hk
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hk
      obtain ⟨from_membership, transfer_prop_a, k_at_least_three⟩ := hk
      obtain ⟨c1, c2⟩ := floor_div_eta_bounds hη u
      have lo : ⌊L / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.1 hη.le)
      have hi : ⌊u / η'⌋ ≤ ⌊2 * L / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.2 hη.le)
      have lo' : ⌊L / η'⌋ + 1 ≤ ⌊u / η'⌋ := by omega
      have hi' : ⌊u / η'⌋ + 1 ≤ ⌊2 * L / η'⌋ := by omega
      obtain ⟨h_floor_bounds, J_fast_growing_bounds_algebraic⟩ := floor_bounds_grid_interval hη lo' hi'
      have hnj : F τ ((⌊u / η'⌋ : ℝ) * η' - L) = F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L) := by
        by_contra kernel_nonzero_2
        refine k_at_least_three (⌊u / η'⌋ + ⌊-L / η'⌋) ?_ (by ring)
        rw [h_scaled_product_cont]
        exact support_finite_finset_membership hη hFs τ (shifted_discontinuity_implies_grid_discontinuity hη (h_good_step_2 τ) L _ kernel_nonzero_2)
      simp only [box_expand]
      rw [if_pos ⟨h_floor_bounds, J_fast_growing_bounds_algebraic⟩]
      rcases eta_periodic_step_function_value hη (h_good_step_2 τ) (a := (⌊u / η'⌋ : ℝ) * η' - L) (u := u - L)
        (by linarith) (by linarith) with h | h
      · have h_deriv_on_ratfunc : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, ← hnj, max_self]
        linarith
      · have e : (⌊u / η'⌋ : ℝ) * η' - L + η' = ((⌊u / η'⌋ : ℝ) + 1) * η' - L := by ring
        rw [e] at h
        have h_deriv_on_ratfunc : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, hnj, max_self]
        linarith
  have hmono := intervalIntegral.integral_mono_on (by linarith : L ≤ 2 * L)
    ((intervalIntegrable_const.sub interval_integrable_2).sub (ib.const_mul (n : ℝ))) inner_product_form existence_special_eigenvector
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub interval_integrable_2) (ib.const_mul (n : ℝ)),
    intervalIntegral.integral_sub intervalIntegrable_const interval_integrable_2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hshift : ∫ u in L..2 * L, F τ (u - L) = ∫ u in (0 : ℝ)..l, F τ u :=
    shifted_integral_equals_original (h_good_step_2 τ) (M := n) (fun u => by rw [abs_of_nonneg (hF0 τ u)]; exact hFn τ u)
      (fun u hu => hFs τ u (Or.inr hu)) h_lift_mem_span
  have h_linear_comb_integral := multi_floor_indicator_integral_bound hη (by linarith : L ≤ 2 * L) B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast : (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤
      n * η' * (J + 4) := by
    calc (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ n * (η' * B.card) :=
          mul_le_mul_of_nonneg_left h_linear_comb_integral hn
      _ ≤ n * (η' * (J + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc hη.le) hn
      _ = n * η' * (J + 4) := by ring
  rw [hshift] at hmono
  linarith

theorem summed_integral_lower_bound (hη : 0 < η') (hl : 0 ≤ l) (h_lift_mem_span : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_good_step_2 : ∀ τ, lift_extension_condition η' (F τ))
    (left_kernel_of_one_minus_eps : ∀ τ, step_function_discontinuity_count η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) :
    (Fintype.card G : ℝ) * n * L - top_val l F - Fintype.card G * n * η' * (J + 4) ≤
      ∑ τ : G, ∫ u in L..2 * L, box_expand η' L n F τ u := by
  have hs := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) =>
    integral_lower_bound_spectral_character_approximation hη hl h_lift_mem_span hF0 hFn hFs h_good_step_2 left_kernel_of_one_minus_eps τ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold top_val
  linarith

theorem shifted_function_complexity_bound (hη : 0 < η') (hl : 0 ≤ l) (h_lift_mem_span : l ≤ L) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0)
    (h_good_step_2 : ∀ τ, lift_extension_condition η' (F τ)) (left_kernel_of_one_minus_eps : ∀ τ, step_function_discontinuity_count η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    step_function_discontinuity_count η' (box_expand η' L n F τ) (⌊L / η'⌋ - 1) (⌈2 * L / η'⌉ + 1) ≤ 2 * J + 4 := by
  have h_analytic_transcendence := left_kernel_of_one_minus_eps τ
  unfold step_function_discontinuity_count at h_analytic_transcendence ⊢
  obtain ⟨computable_predicate_equivalences, h_scaled_product_cont⟩ : ∃ computable_predicate_equivalences : Finset ℤ, computable_predicate_equivalences = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_scaled_product_cont] at h_analytic_transcendence
  refine (Finset.card_le_card (t := computable_predicate_equivalences.image (· - ⌊-L / η'⌋) ∪ computable_predicate_equivalences.image (· - ⌊-L / η'⌋ - 1) ∪
    {⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1}) ?_).trans ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have e := windowed_at_grid_point (L := L) (n := n) (F := F) hη τ (k + 1)
    push_cast at e
    rw [windowed_at_grid_point hη τ k, e] at hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h1 h2 h2
    · by_cases hAB : F τ ((k : ℝ) * η' - L) = F τ (((k : ℝ) + 1) * η' - L)
      · have hBC : F τ (((k : ℝ) + 1) * η' - L) ≠ F τ (((k : ℝ) + 1 + 1) * η' - L) := by
          intro hBC
          apply hk
          rw [hAB, hBC]
        have hj := shifted_discontinuity_implies_grid_discontinuity hη (h_good_step_2 τ) L (k + 1) (by push_cast; exact hBC)
        exact Or.inl (Or.inr ⟨k + 1 + ⌊-L / η'⌋, by rw [h_scaled_product_cont]; exact support_finite_finset_membership hη hFs τ hj, by ring⟩)
      · exact Or.inl (Or.inl ⟨k + ⌊-L / η'⌋, by
          rw [h_scaled_product_cont]; exact support_finite_finset_membership hη hFs τ (shifted_discontinuity_implies_grid_discontinuity hη (h_good_step_2 τ) L k hAB), by ring⟩)
    · have := floor_eq_succ_from_interval hη h1 h2
      right; right; omega
    · have := ceil_eq_succ_from_interval hη h1 h2
      right; left; omega
    · exact absurd rfl hk
  · have h1 := Finset.card_union_le (computable_predicate_equivalences.image (· - ⌊-L / η'⌋) ∪ computable_predicate_equivalences.image (· - ⌊-L / η'⌋ - 1))
      ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ)
    have h2 := Finset.card_union_le (computable_predicate_equivalences.image (· - ⌊-L / η'⌋)) (computable_predicate_equivalences.image (· - ⌊-L / η'⌋ - 1))
    have h3 := Finset.card_image_le (s := computable_predicate_equivalences) (f := (· - ⌊-L / η'⌋))
    have h4 := Finset.card_image_le (s := computable_predicate_equivalences) (f := (· - ⌊-L / η'⌋ - 1))
    have h5 : ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega

end Block

theorem step_size_positive_and_log_bound {η' : ℝ} (hη : 0 < η') (eta_le_one : η' ≤ 1 / 10) :
    0 < grid_count_param η' ∧ η' * grid_count_param η' ≤ Real.log 2 := by
  have nonvanishing_log_representation : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log 2 / η' := by rw [le_div_iff₀ hη]; linarith
  refine ⟨Nat.floor_pos.2 h1, ?_⟩
  have h2 : (grid_count_param η' : ℝ) ≤ Real.log 2 / η' := Nat.floor_le (le_trans zero_le_one h1)
  calc η' * (grid_count_param η' : ℝ) ≤ η' * (Real.log 2 / η') := mul_le_mul_of_nonneg_left h2 hη.le
    _ = Real.log 2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hη.ne']

theorem grid_count_bound {η' L : ℝ} (hη : 0 < η') (eta_le_one : η' ≤ 1 / 10) (hL : 2 ≤ L) :
    (grid_index_bound η' L : ℝ) ≤ 3 * L := by
  obtain ⟨hW, -⟩ := step_size_positive_and_log_bound hη eta_le_one
  have nonvanishing_log_representation : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hWl : Real.log 2 / η' < (grid_count_param η' : ℝ) + 1 := Nat.lt_floor_add_one _
  have h_eta_in_w : (59 : ℝ) / 100 ≤ η' * grid_count_param η' := by
    have := (div_lt_iff₀ hη).1 hWl
    nlinarith
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ η' * grid_count_param η'))
  have hq : L / (η' * grid_count_param η') ≤ L / (59 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) h_eta_in_w
  unfold grid_index_bound
  push_cast
  have : L / (59 / 100) = 100 / 59 * L := by ring
  linarith

section monotone_column_assignment

variable {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ}

theorem shift_decomposition_sum (hη : 0 < η') (eta_le_one : η' ≤ 1 / 10) (hL : 0 ≤ L) (τ : G) (u : ℝ) :
    ∑ i ∈ Finset.range (grid_index_bound η' L), indexed_windowed_function η' L n F i τ u = box_expand η' L n F τ u := by
  by_cases hp : box_expand η' L n F τ u = 0
  · rw [hp]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold indexed_windowed_function
    split_ifs
    · exact hp
    · rfl
  · obtain ⟨hW, -⟩ := step_size_positive_and_log_bound hη eta_le_one
    have opaque_X_property_from_group_data : L ≤ (⌊u / η'⌋ : ℝ) * η' ∧ ((⌊u / η'⌋ : ℝ) + 1) * η' ≤ 2 * L := by
      by_contra hc
      exact hp (by simp only [box_expand]; rw [if_neg hc])
    have h_final_4 : (0 : ℤ) < (grid_count_param η' : ℤ) := by exact_mod_cast hW
    have hWr : (0 : ℝ) < (grid_count_param η' : ℝ) := by exact_mod_cast hW
    have h_pair_elim : ⌈L / η'⌉ ≤ ⌊u / η'⌋ := Int.ceil_le.2 ((div_le_iff₀ hη).2 opaque_X_property_from_group_data.1)
    have zero_character_bounded_denominator : 0 ≤ (⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ) := Int.ediv_nonneg (by omega) h_final_4.le
    have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (grid_count_param η' : ℤ)
    have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_final_4.ne'
    have hqW : (grid_count_param η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ) : ℤ) : ℝ) ≤ L / η' := by
      have h1 : (grid_count_param η' : ℤ) * ((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ)) ≤ ⌊u / η'⌋ - ⌈L / η'⌉ := by
        linarith
      have h_coeff_eq_5 : (grid_count_param η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ) : ℤ) : ℝ) ≤
          (⌊u / η'⌋ : ℝ) - ⌈L / η'⌉ := by exact_mod_cast h1
      have h2 : L / η' ≤ (⌈L / η'⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌊u / η'⌋ : ℝ) + 1 ≤ 2 * L / η' := (le_div_iff₀ hη).2 opaque_X_property_from_group_data.2
      have h4 : 2 * L / η' = 2 * (L / η') := by ring
      linarith
    have h_prime_le_2 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ) : ℤ) : ℝ) ≤ L / (η' * grid_count_param η') := by
      rw [← div_div, le_div_iff₀ hWr, mul_comm]
      exact hqW
    have hmem : ((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ)).toNat ∈ Finset.range (grid_index_bound η' L) := by
      rw [Finset.mem_range]
      unfold grid_index_bound
      have h5 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ)).toNat : ℝ) ≤ ⌈L / (η' * grid_count_param η')⌉₊ := by
        have reduction_coordinate_height_dichotomy : (((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ)).toNat : ℝ) =
            (((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg zero_character_bounded_denominator
        rw [reduction_coordinate_height_dichotomy]
        exact h_prime_le_2.trans (Nat.le_ceil _)
      have h7 : ((⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ)).toNat ≤ ⌈L / (η' * grid_count_param η')⌉₊ := by
        exact_mod_cast h5
      omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · unfold indexed_windowed_function
      rw [if_pos ⟨h_pair_elim, (Int.toNat_of_nonneg zero_character_bounded_denominator).symm⟩]
    · intro i _ hi
      unfold indexed_windowed_function
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      rw [h]
      simp

theorem component_regularity (hη : 0 < η') (i : ℕ) (τ : G) : lift_extension_condition η' (indexed_windowed_function η' L n F i τ) := by
  intro u
  simp only [indexed_windowed_function, box_expand, floor_eta_times_floor_div hη]

theorem component_vanishing_outside_interval (hη : 0 < η') (eta_le_one : η' ≤ 1 / 10) (i : ℕ) (τ : G) {u : ℝ}
    (hu : u < (⌈L / η'⌉ + i * grid_count_param η') * η' ∨ (⌈L / η'⌉ + (i + 1) * grid_count_param η') * η' ≤ u) :
    indexed_windowed_function η' L n F i τ u = 0 := by
  obtain ⟨hW, -⟩ := step_size_positive_and_log_bound hη eta_le_one
  unfold indexed_windowed_function
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have h_final_4 : (0 : ℤ) < (grid_count_param η' : ℤ) := by exact_mod_cast hW
  have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (grid_count_param η' : ℤ)
  have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_final_4.ne'
  have eval_rename_sum_inr_eq_aeval_map := Int.emod_lt_of_pos (⌊u / η'⌋ - ⌈L / η'⌉) h_final_4
  rw [h2] at e1
  have hm : (grid_count_param η' : ℤ) * (i : ℤ) = (i : ℤ) * (grid_count_param η' : ℤ) := mul_comm _ _
  have lo : ⌈L / η'⌉ + (i : ℤ) * (grid_count_param η' : ℤ) ≤ ⌊u / η'⌋ := by linarith
  have hi : ⌊u / η'⌋ + 1 ≤ ⌈L / η'⌉ + ((i : ℤ) + 1) * (grid_count_param η' : ℤ) := by linarith
  have lo' : ((⌈L / η'⌉ : ℝ) + (i : ℝ) * (grid_count_param η' : ℝ)) ≤ ⌊u / η'⌋ := by exact_mod_cast lo
  have hi' : (⌊u / η'⌋ : ℝ) + 1 ≤ (⌈L / η'⌉ : ℝ) + ((i : ℝ) + 1) * (grid_count_param η' : ℝ) := by
    exact_mod_cast hi
  obtain ⟨c1, c2⟩ := floor_div_eta_bounds hη u
  rcases hu with hu | hu
  · have := mul_le_mul_of_nonneg_right lo' hη.le
    linarith
  · have := mul_le_mul_of_nonneg_right hi' hη.le
    linarith

theorem components_disjoint_support {i i' : ℕ} (hi : i ≠ i') (τ : G) (u : ℝ) :
    indexed_windowed_function η' L n F i τ u = 0 ∨ indexed_windowed_function η' L n F i' τ u = 0 := by
  unfold indexed_windowed_function
  by_cases h : ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (grid_count_param η' : ℤ) = i
  · right
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact hi (by exact_mod_cast h.2.symm.trans h')
  · left
    rw [if_neg h]

end monotone_column_assignment

end spectral_character_approximation
