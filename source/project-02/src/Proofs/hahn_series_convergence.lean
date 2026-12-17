import Mathlib

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.hahn_series_convergence

noncomputable def ring_hom_from_pq (y : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, y.coeff n * s ^ n

def hahn_series_convergent_unit_disc (y : ℂ⸨X⸩) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖

private lemma hahn_series_bounded_below (y : ℂ⸨X⸩) : ∃ N : ℤ, ∀ n < N, y.coeff n = 0 := by
  by_cases hy : y = 0
  · exact ⟨0, fun n _ => by simp [hy]⟩
  · exact ⟨y.order, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

theorem bounded_coefficients_implies_convergent (y : ℂ⸨X⸩) (hy : ∀ n, ‖y.coeff n‖ ≤ 1) :
    hahn_series_convergent_unit_disc y := by
  intro s hs hs1
  obtain ⟨N, hN⟩ := hahn_series_bounded_below y
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg s) hs1)
    rw [norm_mul, zpow_natCast, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hy _)
  · refine summable_of_ne_finset_zero (s := Finset.range (Int.toNat (-N) + 1)) (fun n hn => ?_)
    have hlt : -(n : ℤ) < N := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp [hN _ hlt]

private lemma hahn_series_mul_coeff_has_sum (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    HasSum (fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)) ((a * b).coeff n * s ^ n) := by
  classical
  set S := Finset.antidiagonal a.isPWO_support b.isPWO_support n
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p ∉ S.subtype (fun p : ℤ × ℤ => p.1 + p.2 = n),
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2) = 0 := by
    rintro ⟨p, hp⟩ hpS
    simp only [Finset.mem_subtype, S, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  convert hasSum_sum_of_ne_finset_zero house_zero_eq_zero_house_function_and_theta_polynomials using 1
  swap
  · infer_instance
  rw [Finset.sum_subtype_eq_sum_filter
      (f := fun q : ℤ × ℤ => a.coeff q.1 * s ^ q.1 * (b.coeff q.2 * s ^ q.2)),
    Finset.filter_true_of_mem, HahnSeries.coeff_mul, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_antidiagonal.mp hp).2.2
    rw [← hp', zpow_add₀ hs]
    ring
  · intro p hp
    exact (Finset.mem_antidiagonal.mp hp).2.2

private lemma hahn_series_mul_coeff_norm_bound (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    ‖(a * b).coeff n * s ^ n‖ ≤ ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  classical
  have h := hahn_series_mul_coeff_has_sum a b hs n
  rw [← h.tsum_eq]
  have hsum : Summable fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      ‖(a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)‖ := by
    refine summable_of_ne_finset_zero
      (s := (Finset.antidiagonal a.isPWO_support b.isPWO_support n).subtype
        (fun p : ℤ × ℤ => p.1 + p.2 = n)) (fun p hpS => ?_)
    obtain ⟨p, hp⟩ := p
    simp only [Finset.mem_subtype, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  simp only [norm_mul]

private lemma hahn_series_convolution_summable {a b : ℂ⸨X⸩} {s : ℂ} (ha : Summable fun n : ℤ => ‖a.coeff n * s ^ n‖)
    (hb : Summable fun n : ℤ => ‖b.coeff n * s ^ n‖) :
    Summable fun n : ℤ => ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  have H_product_rule : Summable fun q : ℤ × ℤ => ‖a.coeff q.1 * s ^ q.1‖ * ‖b.coeff q.2 * s ^ q.2‖ :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h_sig_le_lam := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).summable_iff.mpr H_product_rule
  exact h_sig_le_lam.sigma

private lemma hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation (c : ℂ) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c).coeff n = if n = 0 then c else 0 := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.coeff_single]

def convergent_hahn_series_subalgebra : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {y | hahn_series_convergent_unit_disc y}
  mul_mem' := by
    intro a b ha hb s hs hs1
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hahn_series_mul_coeff_norm_bound a b hs)
      (hahn_series_convolution_summable (ha s hs hs1) (hb s hs hs1))
  add_mem' := by
    intro a b ha hb s hs hs1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((ha s hs hs1).add (hb s hs hs1))
    simp only [HahnSeries.coeff_add, add_mul]
    exact norm_add_le _ _
  algebraMap_mem' := by
    intro c s hs hs1
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    rw [Finset.mem_singleton] at hn
    simp [hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation, hn]

theorem mem_convergent_hahn_series_iff {y : ℂ⸨X⸩} : y ∈ convergent_hahn_series_subalgebra ↔ hahn_series_convergent_unit_disc y := Iff.rfl

private lemma convergent_hahn_series_has_sum {y : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    HasSum (fun n : ℤ => y.coeff n * s ^ n) (ring_hom_from_pq y s) :=
  (hy s hs hs1).of_norm.hasSum

private lemma hahn_series_eval_mul {a b : ℂ⸨X⸩} (ha : a ∈ convergent_hahn_series_subalgebra) (hb : b ∈ convergent_hahn_series_subalgebra) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : ring_hom_from_pq (a * b) s = ring_hom_from_pq a s * ring_hom_from_pq b s := by
  have H_product_rule := tsum_mul_tsum_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
    (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  unfold ring_hom_from_pq
  rw [H_product_rule]
  have hsum : Summable fun q : ℤ × ℤ => (a.coeff q.1 * s ^ q.1) * (b.coeff q.2 * s ^ q.2) :=
    summable_mul_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
      (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  have h_sig_le_lam := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).hasSum_iff.mpr hsum.hasSum
  exact (HasSum.sigma h_sig_le_lam (fun n => hahn_series_mul_coeff_has_sum a b hs n)).tsum_eq

noncomputable def eval_sum_hom_to_A (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : convergent_hahn_series_subalgebra →ₐ[ℂ] ℂ where
  toFun y := ring_hom_from_pq y s
  map_one' := by
    change ring_hom_from_pq 1 s = 1
    unfold ring_hom_from_pq
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [HahnSeries.coeff_one, hn]
  map_mul' a b := hahn_series_eval_mul a.2 b.2 hs hs1
  map_zero' := by simp [ring_hom_from_pq]
  map_add' a b := by
    change ring_hom_from_pq (a.1 + b.1) s = ring_hom_from_pq a.1 s + ring_hom_from_pq b.1 s
    unfold ring_hom_from_pq
    simp only [HahnSeries.coeff_add, add_mul]
    exact ((convergent_hahn_series_has_sum a.2 hs hs1).add (convergent_hahn_series_has_sum b.2 hs hs1)).tsum_eq
  commutes' c := by
    change ring_hom_from_pq (algebraMap ℂ ℂ⸨X⸩ c) s = c
    unfold ring_hom_from_pq
    rw [tsum_eq_single 0]
    · simp [hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation]
    · intro n hn
      simp [hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation, hn]

theorem hahn_series_eval_alg_hom_apply (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) (y : convergent_hahn_series_subalgebra) :
    eval_sum_hom_to_A s hs hs1 y = ring_hom_from_pq y s := rfl

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.hahn_series_convergence
