import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {R : Type} [CommRing R]

private theorem hahn_series_mul_coeff_below_sum {u v : R⸨X⸩} {p q : ℤ} (hu : ∀ m < p, u.coeff m = 0)
    (frame_derivative_formula : ∀ m < q, v.coeff m = 0) :
    (∀ m < p + q, (u * v).coeff m = 0) ∧ (u * v).coeff (p + q) = u.coeff p * v.coeff q := by
  have hle : ∀ {m : ℤ} {nat_log_eval : ℤ × ℤ},
      nat_log_eval ∈ Finset.antidiagonal u.isPWO_support v.isPWO_support m → p ≤ nat_log_eval.1 ∧ q ≤ nat_log_eval.2 ∧ nat_log_eval.1 + nat_log_eval.2 = m := by
    intro m nat_log_eval h
    rw [Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨not_lt.1 fun hlt => h1 (hu _ hlt), not_lt.1 fun hlt => h2 (frame_derivative_formula _ hlt), h3⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
    obtain ⟨h1, h2, h3⟩ := hle hij
    omega
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_single (p, q) (fun nat_log_eval hij kernel_nonzero => ?_) (fun hnot => ?_)
    · obtain ⟨h1, h2, h3⟩ := hle hij
      exact absurd (Prod.ext (by omega) (by omega)) kernel_nonzero
    · by_contra h
      apply hnot
      rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, rfl⟩

private theorem hahn_series_pow_coeff_below {u : R⸨X⸩} {p : ℤ} (hu : ∀ m < p, u.coeff m = 0) (k : ℕ) :
    (∀ m < k * p, (u ^ k).coeff m = 0) ∧ (u ^ k).coeff (k * p) = u.coeff p ^ k := by
  induction k with
  | zero =>
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul] at hm
      simp [HahnSeries.coeff_one, hm.ne]
    · simp [HahnSeries.coeff_one]
  | succ k ih =>
    have h := hahn_series_mul_coeff_below_sum ih.1 hu
    have e : ((k + 1 : ℕ) : ℤ) * p = k * p + p := by push_cast; ring
    rw [e, pow_succ, pow_succ, ← ih.2]
    exact h

private theorem hahn_series_binomial_like_sum_coeff {u v : R⸨X⸩} {p : ℤ} (hu : ∀ m < p, u.coeff m = 0)
    (frame_derivative_formula : ∀ m < p, v.coeff m = 0) (hu1 : u.coeff p = 1) (hv1 : v.coeff p = 1) (k : ℕ) :
    (∀ m < ((k : ℤ) - 1) * p, (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)).coeff m = 0) ∧
      (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)).coeff (((k : ℤ) - 1) * p) = k := by
  have log_height_bound : ∀ i ∈ Finset.range k, (∀ m < ((k : ℤ) - 1) * p, (u ^ i * v ^ (k - 1 - i)).coeff m = 0) ∧
      (u ^ i * v ^ (k - 1 - i)).coeff (((k : ℤ) - 1) * p) = 1 := by
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    have h := hahn_series_mul_coeff_below_sum (hahn_series_pow_coeff_below hu i).1 (hahn_series_pow_coeff_below frame_derivative_formula (k - 1 - i)).1
    have e : (i : ℤ) * p + ((k - 1 - i : ℕ) : ℤ) * p = ((k : ℤ) - 1) * p := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, (hahn_series_pow_coeff_below hu i).2, (hahn_series_pow_coeff_below frame_derivative_formula (k - 1 - i)).2, hu1, hv1, one_pow, one_pow,
      one_mul]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => (log_height_bound i hi).1 m hm
  · rw [HahnSeries.coeff_sum, Finset.sum_congr rfl fun i hi => (log_height_bound i hi).2]
    simp

private def subring_hahn_series_coeffwise (S : Subring R) : Subring R⸨X⸩ where
  carrier := {u | bounded_support_step (S : Set R) u}
  mul_mem' {u v} hu frame_derivative_formula n := by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun nat_log_eval _ => S.mul_mem (hu _) (frame_derivative_formula _)
  one_mem' n := by
    rw [HahnSeries.coeff_one]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  add_mem' {u v} hu frame_derivative_formula n := by
    rw [HahnSeries.coeff_add]
    exact S.add_mem (hu n) (frame_derivative_formula n)
  zero_mem' n := S.zero_mem
  neg_mem' {u} hu n := by
    rw [HahnSeries.coeff_neg]
    exact S.neg_mem (hu n)

private theorem aeval_preserves_coeffwise_subring {S : Subring R} {F : MvPolynomial (Fin 2) R} (hF : ∀ m, F.coeff m ∈ S)
    {y t : R⸨X⸩} (hy : bounded_support_step (S : Set R) y) (ht : bounded_support_step (S : Set R) t) :
    bounded_support_step (S : Set R) (MvPolynomial.aeval ![y, t] F) := by
  change MvPolynomial.aeval ![y, t] F ∈ subring_hahn_series_coeffwise S
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · intro n
    rw [hahn_algebra_map_single_zero, HahnSeries.coeff_single]
    split_ifs
    exacts [hF d, S.zero_mem]
  · fin_cases i
    exacts [hy, ht]

private theorem multinomial_coefficient_bound {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F) :
    F.coeff (Finsupp.single 1 a) = 1 ∧
      ∀ d ∈ F.support, d 1 ≠ 0 → d ≠ Finsupp.single 1 a → d 0 * a + d 1 * b < a * b := by
  classical
  have kernel_nonzero : (Finsupp.single 0 b : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 a := by
    intro h
    have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp at this
    omega
  refine ⟨?_, fun d hd moller_column_decomposition hda => ?_⟩
  · have h : Finsupp.single 1 a ∉ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support := by
      intro hmem
      have := hF.2 _ hmem
      simp at this
    rw [MvPolynomial.notMem_support_iff] at h
    simp [MvPolynomial.coeff_X_pow, kernel_nonzero] at h
    linear_combination h
  · apply hF.2
    have hdb : Finsupp.single 0 b ≠ d := by
      intro h
      apply moller_column_decomposition
      rw [← h]
      simp
    rw [MvPolynomial.mem_support_iff]
    simpa [MvPolynomial.coeff_X_pow, Ne.symm hda, hdb] using MvPolynomial.mem_support_iff.1 hd

private theorem scaled_coefficient_in_subring {S : Subring R} {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (ha : 0 < a) (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F) (formally_smooth_4 : ∀ m, F.coeff m ∈ S)
    (hyS : bounded_support_step (S : Set R) y) {n : ℤ} (hn : -(b : ℤ) < n) (h_witness_5 : ∀ m < n, z.coeff m ∈ S) :
    (a : R) * z.coeff n ∈ S := by
  classical
  set t : R⸨X⸩ := HahnSeries.truncLT n z with ht
  have htS : bounded_support_step (S : Set R) t := by
    intro m
    rw [ht, HahnSeries.coeff_truncLT]
    split_ifs with h
    exacts [h_witness_5 m h, S.zero_mem]
  have htv : ∀ m < -(b : ℤ), t.coeff m = 0 := by
    intro m hm
    rw [ht, HahnSeries.coeff_truncLT]
    split_ifs
    exacts [hz.2 m hm, rfl]
  have height_eq_one_when_in_ring : t.coeff (-(b : ℤ)) = 1 := by rw [ht, HahnSeries.coeff_truncLT_of_lt hn, hz.1]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ m < n, (z - t).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, ht, HahnSeries.coeff_truncLT_of_lt hm, sub_self]
  have lift_zeros_mod_nilpotent : (z - t).coeff n = z.coeff n := by
    rw [HahnSeries.coeff_sub, ht, HahnSeries.coeff_truncLT_of_le le_rfl, sub_zero]
  have hyv : ∀ m < -(a : ℤ), y.coeff m = 0 := hy.2
  let G : ℕ → R⸨X⸩ := fun k => ∑ i ∈ Finset.range k, z ^ i * t ^ (k - 1 - i)
  have hG := hahn_series_binomial_like_sum_coeff hz.2 htv hz.1 height_eq_one_when_in_ring
  have hdiff : MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, t] F =
      ∑ d ∈ F.support, algebraMap R R⸨X⸩ (F.coeff d) * (y ^ d 0 * G (d 1) * (z - t)) := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc (y ^ d 0), geom_sum₂_mul]
    ring
  set N : ℤ := n - ((a : ℤ) - 1) * b with hN
  have hcoeff : (MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, t] F).coeff N = a * z.coeff n := by
    obtain ⟨hFa, ideal_restriction_norm_bound⟩ := multinomial_coefficient_bound ha hF
    rw [hdiff, HahnSeries.coeff_sum]
    simp only [hahn_algebra_map_single_zero, HahnSeries.coeff_single_zero_mul]
    rw [Finset.sum_eq_single (Finsupp.single 1 a)]
    · have h := hahn_series_mul_coeff_below_sum (hG a).1 homogeneous_form_eval_diophantine_approximation_main_2
      have e : N = ((a : ℤ) - 1) * (-(b : ℤ)) + n := by rw [hN]; ring
      have h0 : (Finsupp.single 1 a : Fin 2 →₀ ℕ) 0 = 0 := by simp
      rw [hFa, one_mul, h0, pow_zero, one_mul, Finsupp.single_eq_same, e]
      exact h.2.trans (by rw [(hG a).2, lift_zeros_mod_nilpotent])
    · intro d hd hda
      by_cases moller_column_decomposition : d 1 = 0
      · simp [G, moller_column_decomposition]
      · have hw := ideal_restriction_norm_bound d hd moller_column_decomposition hda
        have h := hahn_series_mul_coeff_below_sum
          (hahn_series_mul_coeff_below_sum (hahn_series_pow_coeff_below hyv (d 0)).1 (hG (d 1)).1).1 homogeneous_form_eval_diophantine_approximation_main_2
        have hlt : N < (d 0 : ℤ) * -(a : ℤ) + ((d 1 : ℤ) - 1) * -(b : ℤ) + n := by
          have hw' : ((d 0 : ℤ) * a + (d 1 : ℤ) * b) < (a : ℤ) * b := by exact_mod_cast hw
          rw [hN]
          nlinarith
        rw [h.1 N hlt, mul_zero]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.1 hnot, zero_mul]
  have h0 : (MvPolynomial.aeval ![y, z] F).coeff N = 0 := by rw [hF.1]; rfl
  rw [← hcoeff, HahnSeries.coeff_sub, h0, zero_sub]
  exact S.neg_mem (aeval_preserves_coeffwise_subring formally_smooth_4 hyS htS N)

theorem pair_property_holds_jacobian_chart_compatibility_lifting : Pair := by
  intro R _ S a b y z F ha haS hy hz hF formally_smooth_4 hyS
  obtain ⟨u, hu⟩ := haS.exists_left_inv
  have hu' : (u : R) * a = 1 := by simpa using congrArg Subtype.val hu
  have key : ∀ k : ℕ, ∀ m < -(b : ℤ) + k, z.coeff m ∈ S := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [hz.2 m (by simpa using hm)]
      exact S.zero_mem
    | succ k ih =>
      intro m hm
      have hm' : m < -(b : ℤ) + k + 1 := by push_cast at hm; omega
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hm') with h | h
      · exact ih m h
      · subst h
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [hz.1]
        · have hmem := scaled_coefficient_in_subring ha hy hz hF formally_smooth_4 hyS (by omega) ih
          have e : z.coeff (-(b : ℤ) + k) = (u : R) * ((a : R) * z.coeff (-(b : ℤ) + k)) := by
            rw [← mul_assoc, hu', one_mul]
          rw [e]
          exact S.mul_mem u.2 hmem
  intro n
  exact key ((n + b).toNat + 1) n (by omega)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
