import Proofs.hensel_dvr_implications

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.chart_data_matrix_quadratic_forms

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {L K : Type} [Field L] [Field K] [Algebra L K] {δ : ℕ}
    {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ) (c : K) (X : Fin 3 → K) :
    aeval (fun i => c * X i) G = c ^ δ * aeval X G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : m.degree = δ := by
    rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp hm)
  have h_deriv_degree_le : ∑ i ∈ m.support, m i = δ := by rw [← total_coeff_degree]; rfl
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [h_deriv_degree_le]
  ring

private def is_homogeneous_value {L K : Type} [Field L] [Field K] [Algebra L K] (X : Fin 3 → K) (N : ℕ) (z : K) : Prop :=
  ∃ H : MvPolynomial (Fin 3) L, H.IsHomogeneous N ∧ z = aeval X H

private lemma homogeneous_value_mul_power {L K : Type} [Field L] [Field K] [Algebra L K] {X : Fin 3 → K} {N : ℕ} {z : K}
    (h : is_homogeneous_value (L := L) X N z) (i : Fin 3) (e : ℕ) : is_homogeneous_value (L := L) X (N + e) (z * X i ^ e) := by
  obtain ⟨H, hH, rfl⟩ := h
  exact ⟨H * MvPolynomial.X i ^ e, hH.mul (isHomogeneous_X_pow i e), by simp⟩

private lemma homogeneous_value_add {L K : Type} [Field L] [Field K] [Algebra L K] {X : Fin 3 → K} {N : ℕ} {z w : K}
    (hz : is_homogeneous_value (L := L) X N z) (hw : is_homogeneous_value (L := L) X N w) : is_homogeneous_value (L := L) X N (z + w) := by
  obtain ⟨H, hH, rfl⟩ := hz
  obtain ⟨H', h_apply_27, rfl⟩ := hw
  exact ⟨H + H', hH.add h_apply_27, by simp⟩

private lemma mul_scalar_homogeneous_value_adjoin {L K : Type} [Field L] [Field K] [Algebra L K] {X : Fin 3 → K} {N : ℕ} {z : K}
    (hz : is_homogeneous_value (L := L) X N z) (r : L) : is_homogeneous_value (L := L) X N (algebraMap L K r * z) := by
  obtain ⟨H, hH, rfl⟩ := hz
  refine ⟨C r * H, ?_, by simp⟩
  simpa using (isHomogeneous_C (Fin 3) r).mul hH

theorem adjoin_membership_char {L K : Type} [Field L] [Field K] [Algebra L K] (X : Fin 3 → K) (k : Fin 3)
    (hk : X k ≠ 0) (y : K) :
    y ∈ Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹) ↔
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X k ^ n = aeval X H := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨1, MvPolynomial.X i, isHomogeneous_X L i, by field_simp; simp⟩
    | algebraMap r => exact ⟨0, C r, isHomogeneous_C (Fin 3) r, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨n, H, hH, hx⟩ := hx
      obtain ⟨m, H', h_apply_27, hz⟩ := hz
      refine ⟨n + m, H * MvPolynomial.X k ^ m + H' * MvPolynomial.X k ^ n,
        (hH.mul (isHomogeneous_X_pow k m)).add ?_, ?_⟩
      · rw [add_comm n m]; exact h_apply_27.mul (isHomogeneous_X_pow k n)
      · simp only [map_add, map_mul, map_pow, aeval_X, ← hx, ← hz]; ring
    | mul x z _ _ hx hz =>
      obtain ⟨n, H, hH, hx⟩ := hx
      obtain ⟨m, H', h_apply_27, hz⟩ := hz
      exact ⟨n + m, H * H', hH.mul h_apply_27, by simp only [map_mul, ← hx, ← hz]; ring⟩
  · rintro ⟨n, H, hH, hy⟩
    have complex_sign_to_zmod2 : aeval (fun i => (X k)⁻¹ * X i) H = y := by
      rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hH, ← hy, inv_pow, mul_comm y, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hk), one_mul]
    have hf : (fun i => X i * (X k)⁻¹) = fun i => (X k)⁻¹ * X i := funext fun i => mul_comm _ _
    rw [← complex_sign_to_zmod2, Algebra.adjoin_range_eq_range_aeval, hf]
    exact ⟨H, rfl⟩

theorem iff_two_sided {L : Type} [Field L] (X : Fin 3 → L⸨X⸩) (y : L⸨X⸩) (h0 : (X 0).coeff 0 = 0)
    (h1 : (X 1).coeff 0 = 1) (h2 : (X 2).coeff 0 = 0) : is_integral_over_adjoin X y ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨n, H, hH, he⟩ := h (Pi.single 0 1) (by simp [Fin.sum_univ_three, h0])
      exact ⟨n, H, hH, by simpa [Fin.sum_univ_three] using he⟩
    · obtain ⟨n, H, hH, he⟩ := h (Pi.single 2 1) (by simp [Fin.sum_univ_three, h2])
      exact ⟨n, H, hH, by simpa [Fin.sum_univ_three] using he⟩
  · rintro ⟨⟨n, H, hH, hn⟩, ⟨m, H', h_apply_27, hm⟩⟩ l hl
    have l_ne_one : l 1 = 0 := by simpa [Fin.sum_univ_three, h0, h1, h2] using hl
    have hs : ∀ (r : L) (x : L⸨X⸩), r • x = algebraMap L L⸨X⸩ r * x := fun r x => by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    have hsum : ∑ i, l i • X i = algebraMap L L⸨X⸩ (l 0) * X 0 + algebraMap L L⸨X⸩ (l 2) * X 2 := by
      simp [Fin.sum_univ_three, l_ne_one, hs]
    have log_height_bound : ∀ j ∈ Finset.range (n + m + 1),
        is_homogeneous_value (L := L) X (n + m) (y * (X 0 ^ j * X 2 ^ (n + m - j))) := by
      intro j hj
      have hj : j ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hnj : n ≤ j
      · have h' := homogeneous_value_mul_power (homogeneous_value_mul_power (L := L) ⟨H, hH, hn⟩ 0 (j - n)) 2 (n + m - j)
        have e : n + (j - n) + (n + m - j) = n + m := by omega
        rw [e] at h'
        convert h' using 1
        rw [show X 0 ^ j = X 0 ^ n * X 0 ^ (j - n) by rw [← pow_add]; congr 1; omega]; ring
      · have h' := homogeneous_value_mul_power (homogeneous_value_mul_power (L := L) ⟨H', h_apply_27, hm⟩ 0 j) 2 (n + m - j - m)
        have e : m + j + (n + m - j - m) = n + m := by omega
        rw [e] at h'
        convert h' using 1
        rw [show X 2 ^ (n + m - j) = X 2 ^ m * X 2 ^ (n + m - j - m) by rw [← pow_add]; congr 1; omega]
        ring
    have key : is_homogeneous_value (L := L) X (n + m) (y * (∑ i, l i • X i) ^ (n + m)) := by
      rw [hsum, add_pow, Finset.mul_sum]
      refine Finset.sum_induction _ (is_homogeneous_value (L := L) X (n + m)) (fun a b ha hb => homogeneous_value_add ha hb)
        ⟨0, isHomogeneous_zero _ _ _, by simp⟩ fun j hj => ?_
      have e : y * ((algebraMap L L⸨X⸩ (l 0) * X 0) ^ j * (algebraMap L L⸨X⸩ (l 2) * X 2) ^ (n + m - j) *
          ((n + m).choose j : L⸨X⸩)) = algebraMap L L⸨X⸩ (l 0 ^ j * l 2 ^ (n + m - j) * ((n + m).choose j : L)) *
            (y * (X 0 ^ j * X 2 ^ (n + m - j))) := by
        simp only [map_mul, map_pow, map_natCast]; ring
      rw [e]
      exact mul_scalar_homogeneous_value_adjoin (log_height_bound j hj) _
    obtain ⟨H'', h_double_prime, he⟩ := key
    exact ⟨n + m, H'', h_double_prime, he⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.chart_data_matrix_quadratic_forms
