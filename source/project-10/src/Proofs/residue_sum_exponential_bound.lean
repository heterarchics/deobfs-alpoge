module

public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Finset

private noncomputable def residue_indicator_minus_mean (m : ℕ) (a A : ℤ) : ℝ :=
  (if A ≡ a [ZMOD m] then 1 else 0) - 1 / (m : ℝ)

private theorem residue_sum_bounded {m : ℕ} (hm : 1 ≤ m) (a p q : ℤ) :
    |∑ A ∈ Icc p q, residue_indicator_minus_mean m a A| ≤ 1 := by
  unfold residue_indicator_minus_mean
  rcases lt_or_ge q p with hqp | hpq
  · simp [Icc_eq_empty_of_lt hqp]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hcard := Int.Ico_filter_modEq_card p (q + 1) hm' a
  rw [Ico_add_one_right_eq_Icc] at hcard
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hceil : ⌈((p : ℚ) - a) / m⌉ ≤ ⌈((q : ℚ) + 1 - a) / m⌉ :=
    Int.ceil_mono (by gcongr; linarith)
  have hN : ((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℤ) =
      ⌈((q : ℚ) + 1 - a) / m⌉ - ⌈((p : ℚ) - a) / m⌉ := by
    rw [hcard]
    push_cast
    exact max_eq_left (sub_nonneg.2 hceil)
  have h_log_le_transfer : ((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℚ) =
      ⌈((q : ℚ) + 1 - a) / m⌉ - ⌈((p : ℚ) - a) / m⌉ := by
    exact_mod_cast hN
  have hlen : ((q : ℚ) + 1 - a) / m - ((p : ℚ) - a) / m = ((q : ℚ) + 1 - p) / m := by ring
  have hQ : |((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℚ) - ((q : ℚ) + 1 - p) / m| ≤ 1 := by
    rw [h_log_le_transfer, abs_le]
    constructor <;> linarith [Int.le_ceil (((q : ℚ) + 1 - a) / m),
      Int.ceil_lt_add_one (((q : ℚ) + 1 - a) / m), Int.le_ceil (((p : ℚ) - a) / m),
      Int.ceil_lt_add_one (((p : ℚ) - a) / m)]
  have hR := (Rat.cast_le (K := ℝ)).2 hQ
  push_cast at hR
  have path_length_bound : ((q + 1 - p).toNat : ℝ) = (q : ℝ) + 1 - p := by
    have : ((q + 1 - p).toNat : ℤ) = q + 1 - p := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [sum_sub_distrib, sum_boole, sum_const, Int.card_Icc, nsmul_eq_mul]
  convert hR using 2
  rw [path_length_bound]
  ring

private theorem partial_summation_monotone {f h : ℤ → ℝ} {M : ℝ}
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ M) (hh : ∀ p q, |∑ A ∈ Icc p q, h A| ≤ 1) {l r : ℤ}
    (hmono : ∀ A B, l ≤ A → A ≤ B → B ≤ r → f A ≤ f B) :
    |∑ A ∈ Icc l r, f A * h A| ≤ 2 * M := by
  rcases lt_or_ge r l with lead_neq_r | hlr
  · simp only [Icc_eq_empty_of_lt lead_neq_r, sum_empty, abs_zero]
    linarith [hf l]
  have key : ∀ n, l ≤ n → n ≤ r →
      |∑ A ∈ Icc l n, f A * h A - f n * ∑ A ∈ Icc l n, h A| ≤ f n - f l := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      intro hnr
      have reduce_polynomial_identity_to_S := sub_nonneg.2 (hmono n (n + 1) hn (by omega) hnr)
      have decay_bounds := ih (by omega)
      have h_tau_eq : |(f (n + 1) - f n) * ∑ A ∈ Icc l n, h A| ≤ f (n + 1) - f n := by
        rw [abs_mul, abs_of_nonneg reduce_polynomial_identity_to_S]
        exact mul_le_of_le_one_right reduce_polynomial_identity_to_S (hh l n)
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by rw [mem_Icc]; omega),
        sum_insert (by rw [mem_Icc]; omega)]
      rw [abs_le] at decay_bounds h_tau_eq ⊢
      constructor <;> linarith
  have hr := key r hlr le_rfl
  have multi_index_state_construction : |f r * ∑ A ∈ Icc l r, h A| ≤ f r := by
    rw [abs_mul, abs_of_nonneg (hf r).1]
    exact mul_le_of_le_one_right (hf r).1 (hh l r)
  rw [abs_le] at hr multi_index_state_construction ⊢
  constructor <;> linarith [hf l, hf r]

private theorem sum_negation_reindex (F : ℤ → ℝ) (p q : ℤ) :
    ∑ A ∈ Icc p q, F (-A) = ∑ A ∈ Icc (-q) (-p), F A :=
  sum_nbij' (fun A ↦ -A) (fun A ↦ -A)
    (fun A hA ↦ by simp only [mem_Icc] at hA ⊢; omega)
    (fun A hA ↦ by simp only [mem_Icc] at hA ⊢; omega)
    (fun A _ ↦ neg_neg A) (fun A _ ↦ neg_neg A) fun _ _ ↦ rfl

private theorem partial_summation_antitone {f h : ℤ → ℝ} {M : ℝ}
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ M) (hh : ∀ p q, |∑ A ∈ Icc p q, h A| ≤ 1) {l r : ℤ}
    (hanti : ∀ A B, l ≤ A → A ≤ B → B ≤ r → f B ≤ f A) :
    |∑ A ∈ Icc l r, f A * h A| ≤ 2 * M := by
  have hrefl := sum_negation_reindex (fun A ↦ f A * h A) (-r) (-l)
  simp only [neg_neg] at hrefl
  rw [← hrefl]
  refine partial_summation_monotone (f := fun A ↦ f (-A)) (h := fun A ↦ h (-A))
    (fun A ↦ hf (-A)) (fun p q ↦ ?_) fun A B hA hAB hB ↦
      hanti (-B) (-A) (by omega) (by omega) (by omega)
  simp only [sum_negation_reindex h]
  exact hh _ _

theorem main_result_exponential_sum_bound : exponential_sum_bound_weierstrass_curve_modular_arithmetic := by
  intro g M c hg h_tau_eq h_frobenius_defect_eq m hm a l r
  have hsum : ∑ A ∈ Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Icc l r, g A) / m =
      ∑ A ∈ Icc l r, g A * residue_indicator_minus_mean m a A := by
    rw [sum_filter, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ ↦ ?_
    unfold residue_indicator_minus_mean
    split_ifs <;> ring
  have ideal_restriction_norm_bound : (Icc l r).filter (· ≤ ⌊c⌋) = Icc l (min r ⌊c⌋) := by
    ext A
    simp only [mem_filter, mem_Icc]
    omega
  have h_pow_bound_5 : (Icc l r).filter (fun A ↦ ¬A ≤ ⌊c⌋) = Icc (max l (⌊c⌋ + 1)) r := by
    ext A
    simp only [mem_filter, mem_Icc]
    omega
  have hsplit : ∑ A ∈ Icc l r, g A * residue_indicator_minus_mean m a A =
      ∑ A ∈ Icc l (min r ⌊c⌋), g A * residue_indicator_minus_mean m a A +
        ∑ A ∈ Icc (max l (⌊c⌋ + 1)) r, g A * residue_indicator_minus_mean m a A := by
    rw [← sum_filter_add_sum_filter_not (Icc l r) (· ≤ ⌊c⌋), ideal_restriction_norm_bound, h_pow_bound_5]
  have hh := residue_sum_bounded hm a
  have h_u_mem : ∀ A : ℤ, 0 ≤ g A ∧ g A ≤ M := fun A ↦ hg A
  have h1 := partial_summation_monotone (f := fun A : ℤ ↦ g A) h_u_mem hh
    (l := l) (r := min r ⌊c⌋) fun A B _ hAB hB ↦
      h_tau_eq (Set.mem_Iic.2 (Int.le_floor.1 (by omega))) (Set.mem_Iic.2 (Int.le_floor.1 (by omega)))
        (by exact_mod_cast hAB)
  have h2 := partial_summation_antitone (f := fun A : ℤ ↦ g A) h_u_mem hh
    (l := max l (⌊c⌋ + 1)) (r := r) fun A B hA hAB _ ↦
      h_frobenius_defect_eq (Set.mem_Ici.2 (Int.floor_lt.1 (by omega)).le)
        (Set.mem_Ici.2 (Int.floor_lt.1 (by omega)).le) (by exact_mod_cast hAB)
  rw [hsum, hsplit]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
