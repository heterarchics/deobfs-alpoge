module
public import Proofs.orbit_prime_divisors
public import Proofs.height_ratio_normalization
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Module diophantine_approximation_height_bounds rigid_pair bounded_height_framework.V.algebraic_independence_bounding

variable {F : Type} [Field F] {d : ℕ}

private theorem iterate_succ_eq_apply_algebraic_height_bounds_2 (f : rigid_pair F d) (α : Fin 2 → F) (m : ℕ) :
    f.iterate_apply α (m + 1) = f.apply (f.iterate_apply α m) :=
  Function.iterate_succ_apply' _ _ _

private theorem iterate_zero_injective (f : rigid_pair F d) {α : Fin 2 → F}
    (hα : ¬ f.has_degenerate_pair α) {m k : ℕ} (hm : f.iterate_apply α m 1 = 0) (hk : f.iterate_apply α k 1 = 0) :
    m = k := by
  by_contra kernel_nonzero
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · exact hα ⟨m, k, h, by simp [cross_product_2d_valuation_height_bounds_5, hm, hk]⟩
  · exact hα ⟨k, m, h, by simp [cross_product_2d_valuation_height_bounds_5, hm, hk]⟩

private theorem iterate_val_injective (f : rigid_pair F d) {α : Fin 2 → F} (hα : ¬ f.has_degenerate_pair α)
    {m k : ℕ} (hm : f.iterate_apply α m 1 ≠ 0) (hk : f.iterate_apply α k 1 ≠ 0)
    (h : ratio_of_pair (f.iterate_apply α m) = ratio_of_pair (f.iterate_apply α k)) : m = k := by
  rw [ratio_of_pair, ratio_of_pair, div_eq_div_iff hm hk] at h
  by_contra kernel_nonzero
  rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
  · exact hα ⟨m, k, hlt, by rw [cross_product_2d_valuation_height_bounds_5]; linear_combination h⟩
  · exact hα ⟨k, m, hlt, by rw [cross_product_2d_valuation_height_bounds_5]; linear_combination -h⟩

variable [NumberField F]

private theorem nonneg_algebraic_height_bounds_2 (x : Fin 2 → F) : 0 ≤ normalized_log_height_resultant_iteration x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

section Growth

variable {f : rigid_pair F d} {α : Fin 2 → F} {C : ℝ} (hd : 2 ≤ d)
  (h : ∀ x, d * normalized_log_height_resultant_iteration x ≤ normalized_log_height_resultant_iteration (f.apply x) + C)
include hd h

private theorem g_dominates_double (m : ℕ) :
    2 * normalized_log_height_resultant_iteration (f.iterate_apply α m) ≤ normalized_log_height_resultant_iteration (f.iterate_apply α (m + 1)) + C := by
  rw [iterate_succ_eq_apply_algebraic_height_bounds_2]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h (f.iterate_apply α m), nonneg_algebraic_height_bounds_2 (f.iterate_apply α m)]

private theorem max_coeff_sum_le (N : ℕ) :
    ∑ m ∈ Finset.range N, normalized_log_height_resultant_iteration (f.iterate_apply α m) ≤
      normalized_log_height_resultant_iteration (f.iterate_apply α N) - normalized_log_height_resultant_iteration (f.iterate_apply α 0) + N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [g_dominates_double hd h (α := α) N]

private theorem power_bound_from_cubic (m k : ℕ) :
    2 ^ k * (normalized_log_height_resultant_iteration (f.iterate_apply α m) - C) ≤ normalized_log_height_resultant_iteration (f.iterate_apply α (m + k)) - C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc]
    linarith [g_dominates_double hd h (α := α) (m + k)]

end Growth

private theorem height_bounded_implies_n_le_G {G : ℕ → ℕ} (hpc : bounded_log_height_encard G) {g : ℕ} (hF : finrank ℚ F ≤ g)
    {f : rigid_pair F d} {α : Fin 2 → F} (hα : ¬ f.has_degenerate_pair α) {C n : ℕ}
    (hn : ∀ m ≤ n, normalized_log_height_resultant_iteration (f.iterate_apply α m) ≤ C + 1) : n ≤ G (C + 1 + g) := by
  classical
  set S := (Finset.range (n + 1)).filter fun m => f.iterate_apply α m 1 ≠ 0
  have hT : ((Finset.range (n + 1)).filter fun m => ¬ f.iterate_apply α m 1 ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm k hk => ?_
    simp only [Finset.mem_filter, not_not] at hm hk
    exact iterate_zero_injective f hα hm.2 hk.2
  have hS := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (fun m => f.iterate_apply α m 1 ≠ 0)
  have hinj : Set.InjOn (fun m => ratio_of_pair (f.iterate_apply α m)) S := fun m hm k hk main_conjunction_third_group_holds =>
    iterate_val_injective f hα (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hk).2 main_conjunction_third_group_holds
  have hsub : (↑(S.image fun m => ratio_of_pair (f.iterate_apply α m)) : Set F) ⊆
      {x : F | ht x ≤ ((C + 1 + g : ℕ) : ℝ)} := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Set.mem_ofPred_eq]
    rw [height_of_ratio_equals_normalized_log_height F _ hm.2]
    have := hn m (by omega)
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hcard := (Set.encard_le_encard hsub).trans (hpc (C + 1 + g) F (by omega))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hcard
  have := ENat.natCast_le_natCast.1 hcard
  rw [Finset.card_range] at hS
  change S.card + _ = n + 1 at hS
  omega

theorem lift_preserves_sum_bound_algebraic_height_bounds_2_3 : lift_preserves_sum_bound_algebraic_height_bounds_2_2 := by
  intro G G' hGG' ideal_restriction_norm_bound hpc g F _ _ d f α hF hd hf _ hα N
  have hG := hGG'.1
  have low_bound_apply := ideal_restriction_norm_bound g F d f (by omega) hf
  set K := G (G g + 1 + g)
  have h1 : G g ≤ G^[1] g := by simp
  have h0 : 1 ≤ G^[1] g := by
    have := hG.grows_at_least_b_plus_two g
    rw [Function.iterate_one]
    omega
  have hK : K + 1 ≤ G' g := by
    have h2 : G g + 1 ≤ G^[2] g := hG.c_plus_8_le_C h1 h0
    have h3 : G g + 1 + g ≤ G^[3] g := hG.c_plus_8_le_C h2 (hG.le_iterate_self 2 g)
    exact hGG'.le (hG.c_plus_8_le_C (hG.iterate_bound_apply_g h3) (hG.up h0 (by norm_num))) (by norm_num)
  have w_height_gap : 1 < normalized_log_height_resultant_iteration (f.iterate_apply α (K + 1)) - G g := by
    by_contra hle
    refine absurd (height_bounded_implies_n_le_G hpc hF hα (n := K + 1) (C := G g) fun m hm => ?_) (by omega)
    have house_pow_le_pow_house := power_bound_from_cubic hd low_bound_apply (α := α) m (K + 1 - m)
    rw [Nat.add_sub_cancel' hm] at house_pow_le_pow_house
    have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ 2 ^ (K + 1 - m) := one_le_pow₀ one_le_two
    nlinarith [nonneg_algebraic_height_bounds_2 (f.iterate_apply α m)]
  refine ⟨(max_coeff_sum_le hd low_bound_apply N).trans ?_, fun hN => ?_⟩
  · have h_obtained_14 : (G g : ℝ) ≤ G' g := by exact_mod_cast hGG'.le h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h_obtained_14 (Nat.cast_nonneg (α := ℝ) N)
    linarith [nonneg_algebraic_height_bounds_2 (f.iterate_apply α         0)]
  · have house_pow_le_pow_house := power_bound_from_cubic hd low_bound_apply (α := α) (K + 1) (N - (K + 1))
    rw [Nat.add_sub_cancel' (by omega)] at house_pow_le_pow_house
    have h2 : (2 : ℝ) ^ (N - G' g) ≤ 2 ^ (N - (K + 1)) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℝ) < 2 ^ (N - (K + 1)) := by positivity
    have := mul_lt_mul_of_pos_left w_height_gap hpos
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]

end valuation_height_bounds_4.algebraic_height_bounds
