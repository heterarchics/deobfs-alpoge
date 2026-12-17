module
public import Proofs.formal_group_weierstrass

namespace valuation_height_bounds_4

open Polynomial

variable {k : Type} [Field k]

private noncomputable def homogeneous_form_eval_valuation_height_bounds_5 (m : ℕ) (P N D : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (m + 1), C (P.coeff i) * N ^ i * D ^ (m - i)

private lemma homogeneous_form_aeval_expand {L : Type} [CommRing L] [Algebra k L] (m : ℕ) (P N D : k[X])
    (z : L) : aeval z (homogeneous_form_eval_valuation_height_bounds_5 m P N D) =
      ∑ i ∈ Finset.range (m + 1),
        algebraMap k L (P.coeff i) * aeval z N ^ i * aeval z D ^ (m - i) := by
  simp [homogeneous_form_eval_valuation_height_bounds_5, map_sum]

private lemma homogeneous_form_as_aeval_scaled {L : Type} [Field L] [Algebra k L] {m : ℕ} {P : k[X]}
    (hP : P.natDegree ≤ m) (x : L) {y : L} (hy : y ≠ 0) :
    ∑ i ∈ Finset.range (m + 1), algebraMap k L (P.coeff i) * x ^ i * y ^ (m - i) =
      y ^ m * aeval (x / y) P := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, div_pow, ← pow_mul_pow_sub y hi']
  field_simp

private lemma homogeneous_form_at_zero {L : Type} [CommRing L] [Algebra k L] (m : ℕ) (P : k[X]) (x : L) :
    ∑ i ∈ Finset.range (m + 1), algebraMap k L (P.coeff i) * x ^ i * (0 : L) ^ (m - i) =
      algebraMap k L (P.coeff m) * x ^ m := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)), mul_zero]

private lemma coprime_leading_coeff_nonzero {P Q : k[X]} (h : IsCoprime P Q)
    (hle : Q.natDegree ≤ P.natDegree) :
    P.coeff (max P.natDegree Q.natDegree) ≠ 0 ∨ Q.coeff (max P.natDegree Q.natDegree) ≠ 0 := by
  rw [max_eq_left hle]
  by_cases hP : P = 0
  · subst hP
    have hQ : IsUnit Q := isCoprime_zero_left.mp h
    right
    have h0 : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit hQ
    rw [natDegree_zero, ← h0]
    exact leadingCoeff_ne_zero.mpr hQ.ne_zero
  · exact Or.inl (leadingCoeff_ne_zero.mpr hP)

private lemma coprime_nonzero_coeff_at_max_degree {P Q : k[X]} (h : IsCoprime P Q) :
    P.coeff (max P.natDegree Q.natDegree) ≠ 0 ∨ Q.coeff (max P.natDegree Q.natDegree) ≠ 0 := by
  rcases le_total Q.natDegree P.natDegree with hle | hle
  · exact coprime_leading_coeff_nonzero h hle
  · rw [max_comm]
    exact (coprime_leading_coeff_nonzero h.symm hle).symm

private lemma coprime_homogeneous_form_nonvanishing {L : Type} [Field L] [Algebra k L] {P Q : k[X]}
    (h : IsCoprime P Q) {x y : L} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∑ i ∈ Finset.range (max P.natDegree Q.natDegree + 1),
        algebraMap k L (P.coeff i) * x ^ i * y ^ (max P.natDegree Q.natDegree - i) ≠ 0 ∨
      ∑ i ∈ Finset.range (max P.natDegree Q.natDegree + 1),
        algebraMap k L (Q.coeff i) * x ^ i * y ^ (max P.natDegree Q.natDegree - i) ≠ 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    rw [homogeneous_form_at_zero, homogeneous_form_at_zero]
    rcases coprime_nonzero_coeff_at_max_degree h with hc | hc
    · exact Or.inl (mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero _ hx))
    · exact Or.inr (mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero _ hx))
  · rw [homogeneous_form_as_aeval_scaled (le_max_left _ _) x hy,
      homogeneous_form_as_aeval_scaled (le_max_right _ _) x hy]
    rcases aeval_ne_zero_of_isCoprime h (x / y) with hc | hc
    · exact Or.inl (mul_ne_zero (pow_ne_zero _ hy) hc)
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hy) hc)

private lemma homogeneous_form_degree_bound {m n : ℕ} (P : k[X]) {N D : k[X]}
    (hN : N.natDegree ≤ n) (hD : D.natDegree ≤ n) : (homogeneous_form_eval_valuation_height_bounds_5 m P N D).natDegree ≤ m * n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (P.coeff i) * N ^ i * D ^ (m - i)).natDegree
      ≤ (C (P.coeff i) * N ^ i).natDegree + (D ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ i * n + (m - i) * n :=
        add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le i hN))
          (natDegree_pow_le_of_le _ hD)
    _ = m * n := by rw [← add_mul, Nat.add_sub_cancel' hi']

private lemma homogeneous_form_top_coefficient {m n : ℕ} (P : k[X]) {N D : k[X]} (hN : N.natDegree ≤ n)
    (hD : D.natDegree ≤ n) : (homogeneous_form_eval_valuation_height_bounds_5 m P N D).coeff (m * n) =
      ∑ i ∈ Finset.range (m + 1), algebraMap k k (P.coeff i) * N.coeff n ^ i *
        D.coeff n ^ (m - i) := by
  rw [homogeneous_form_eval_valuation_height_bounds_5, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmn : m * n = i * n + (m - i) * n := by rw [← add_mul, Nat.add_sub_cancel' hi']
  rw [mul_assoc, coeff_C_mul, hmn,
    coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le i hN) (natDegree_pow_le_of_le _ hD),
    coeff_pow_of_natDegree_le hN, coeff_pow_of_natDegree_le hD, Algebra.algebraMap_self,
    RingHom.id_apply, mul_assoc]

private lemma transcendental_coprime_degree_equality {K : Type} [Field K] [Algebra k K] {ξ u v : K}
    (hξ : Transcendental k ξ) {P Q P' Q' : k[X]} (h₁ : IsCoprime P Q) (h₂ : IsCoprime P' Q')
    (huv : u ≠ 0 ∨ v ≠ 0) (h : u * aeval ξ Q = v * aeval ξ P)
    (h' : u * aeval ξ Q' = v * aeval ξ P') :
    max P.natDegree Q.natDegree = max P'.natDegree Q'.natDegree := by
  have coefficients_realizable_as_mvpolynomials : P * Q' = P' * Q := by
    have h0 : aeval ξ (P * Q' - P' * Q) = 0 := by
      rw [map_sub, map_mul, map_mul]
      rcases huv with hu | boolean_component_weight
      · apply mul_left_cancel₀ hu
        linear_combination (aeval ξ P) * h' - (aeval ξ P') * h
      · apply mul_left_cancel₀ boolean_component_weight
        linear_combination -(aeval ξ Q') * h + (aeval ξ Q) * h'
    exact sub_eq_zero.mp (transcendental_iff.mp hξ _ h0)
  have d₁ : P ∣ P' := h₁.dvd_of_dvd_mul_right (Dvd.intro _ coefficients_realizable_as_mvpolynomials)
  have d₂ : P' ∣ P := h₂.dvd_of_dvd_mul_right (Dvd.intro _ coefficients_realizable_as_mvpolynomials.symm)
  have d₃ : Q ∣ Q' := h₁.symm.dvd_of_dvd_mul_right
    (Dvd.intro_left P' (by rw [mul_comm Q' P, coefficients_realizable_as_mvpolynomials]))
  have h_dvd_trans : Q' ∣ Q := h₂.symm.dvd_of_dvd_mul_right
    (Dvd.intro_left P (by rw [coefficients_realizable_as_mvpolynomials, mul_comm]))
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd d₁ d₂)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd d₃ h_dvd_trans))]

public theorem multiplicative_degree_identity_main : multiplicative_degree_identity := by
  intro k K _ _ _ ξ η u v N D N₁ D₁ N₂ D₂ hξ h_nonneg_product_9 h_bound_14 h_bound_49 huv hη hu₁ hu₂
  have hN : N.natDegree ≤ max N.natDegree D.natDegree := le_max_left _ _
  have hD : D.natDegree ≤ max N.natDegree D.natDegree := le_max_right _ _
  set m := max N₁.natDegree D₁.natDegree
  set n := max N.natDegree D.natDegree
  have hcop : IsCoprime (homogeneous_form_eval_valuation_height_bounds_5 m N₁ N D) (homogeneous_form_eval_valuation_height_bounds_5 m D₁ N D) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := k) (K := AlgebraicClosure k) _ _).mpr
      fun z => ?_
    rw [homogeneous_form_aeval_expand, homogeneous_form_aeval_expand]
    exact coprime_homogeneous_form_nonvanishing h_bound_14 (aeval_ne_zero_of_isCoprime h_nonneg_product_9 z)
  have total_coeff_degree : max (homogeneous_form_eval_valuation_height_bounds_5 m N₁ N D).natDegree (homogeneous_form_eval_valuation_height_bounds_5 m D₁ N D).natDegree =
      m * n := by
    refine le_antisymm (max_le (homogeneous_form_degree_bound _ hN hD)
      (homogeneous_form_degree_bound _ hN hD)) ?_
    have key := coprime_homogeneous_form_nonvanishing (L := k) h_bound_14 (coprime_nonzero_coeff_at_max_degree h_nonneg_product_9)
    rw [← homogeneous_form_top_coefficient _ hN hD, ← homogeneous_form_top_coefficient _ hN hD] at key
    rcases key with hc | hc
    · exact le_max_of_le_left (le_natDegree_of_ne_zero hc)
    · exact le_max_of_le_right (le_natDegree_of_ne_zero hc)
  have norm_sum_pos_2 : aeval ξ D ≠ 0 := by
    intro h0
    have hD0 : D = 0 := transcendental_iff.mp hξ D h0
    have valuation_bound_submodule_2 : N = 0 := transcendental_iff.mp hξ N (by rw [← hη, h0, mul_zero])
    rw [hD0, valuation_bound_submodule_2] at h_nonneg_product_9
    exact not_isCoprime_zero_zero h_nonneg_product_9
  have eta_eq_indicator : η = aeval ξ N / aeval ξ D := (eq_div_iff norm_sum_pos_2).mpr hη
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : k[X], P.natDegree ≤ m →
      aeval ξ (homogeneous_form_eval_valuation_height_bounds_5 m P N D) = aeval ξ D ^ m * aeval η P := by
    intro P hP
    rw [homogeneous_form_aeval_expand, homogeneous_form_as_aeval_scaled hP _ norm_sum_pos_2, eta_eq_indicator]
  have hu' : u * aeval ξ (homogeneous_form_eval_valuation_height_bounds_5 m D₁ N D) = v * aeval ξ (homogeneous_form_eval_valuation_height_bounds_5 m N₁ N D) := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2 D₁ (le_max_right _ _), homogeneous_form_eval_diophantine_approximation_main_2 N₁ (le_max_left _ _)]
    linear_combination (aeval ξ D ^ m) * hu₁
  rw [transcendental_coprime_degree_equality hξ h_bound_49 hcop huv hu₂ hu', total_coeff_degree]

end valuation_height_bounds_4
