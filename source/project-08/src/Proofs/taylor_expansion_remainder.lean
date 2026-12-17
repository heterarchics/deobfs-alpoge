module
public import Proofs.bivariate_poly_ring_equiv
public import Proofs.j_invariant_operator

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries valuation_height_bounds_4.bivariate_poly_resultant

variable {K : Type} [Field K]

private noncomputable def mv_polynomial_eval_map (j₀ : K) (ψ : K⟦X⟧) : MvPolynomial (Fin 2) K →ₐ[K] K⟦X⟧ :=
  MvPolynomial.aeval ![C j₀ + X, C j₀ + ψ]

private theorem eval_map_X0 (j₀ : K) (ψ : K⟦X⟧) :
    mv_polynomial_eval_map j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by
  simp [mv_polynomial_eval_map]

private theorem eval_map_X1 (j₀ : K) (ψ : K⟦X⟧) :
    mv_polynomial_eval_map j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by
  simp [mv_polynomial_eval_map]

private theorem eval_map_derivative_chain_rule (j₀ : K) (ψ : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    derivative (mv_polynomial_eval_map j₀ ψ P) = mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 0 P) +
      mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 P) * derivative ψ := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · simp only [map_add, hp, hq]; ring
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, eval_map_X0, hp]; ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, eval_map_X1, hp]; ring

private theorem eval_map_congruence_mod_X_N (j₀ : K) {ψ χ : K⟦X⟧} {N : ℕ} (h : (X : K⟦X⟧) ^ N ∣ ψ - χ)
    (P : MvPolynomial (Fin 2) K) : (X : K⟦X⟧) ^ N ∣ mv_polynomial_eval_map j₀ ψ P - mv_polynomial_eval_map j₀ χ P := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [map_mul, eval_map_X0]
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
    · simp only [map_mul, eval_map_X1]
      have : mv_polynomial_eval_map j₀ ψ p * (C j₀ + ψ) - mv_polynomial_eval_map j₀ χ p * (C j₀ + χ) =
          (mv_polynomial_eval_map j₀ ψ p - mv_polynomial_eval_map j₀ χ p) * (C j₀ + ψ) + mv_polynomial_eval_map j₀ χ p * (ψ - χ) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

private theorem taylor_expansion_remainder_div_t_sq (j₀ : K) (ψ t : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    t ^ 2 ∣ mv_polynomial_eval_map j₀ (ψ + t) P - mv_polynomial_eval_map j₀ ψ P - mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 P) * t := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · have : mv_polynomial_eval_map j₀ (ψ + t) (p + q) - mv_polynomial_eval_map j₀ ψ (p + q) -
        mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 (p + q)) * t =
        (mv_polynomial_eval_map j₀ (ψ + t) p - mv_polynomial_eval_map j₀ ψ p - mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 p) * t) +
        (mv_polynomial_eval_map j₀ (ψ + t) q - mv_polynomial_eval_map j₀ ψ q - mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 q) * t) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  · obtain ⟨r, hr⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨r * (C j₀ + X), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, eval_map_X0,
        smul_eq_mul]
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, map_zero, mul_zero, zero_add]
      linear_combination (C j₀ + X) * hr
    · refine ⟨mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 p) + r * (C j₀ + ψ + t), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, eval_map_X1,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      linear_combination (C j₀ + ψ + t) * hr

private noncomputable def wronskian_like_operator (A P : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 1 A * (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P) -
    (m : MvPolynomial (Fin 2) K) * P * (MvPolynomial.pderiv 1 A *
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A) -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))

private noncomputable def neg_partial_x0 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.pderiv 0 A

private noncomputable def p_star (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  wronskian_like_operator A (neg_partial_x0 A) 1

private noncomputable def p_double_star (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  wronskian_like_operator A (p_star A) 3

private noncomputable def j_invariant_numerator_polynomial (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a := MvPolynomial.pderiv 1 A
  (2 * neg_partial_x0 A * p_double_star A - 3 * p_star A ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    neg_partial_x0 A ^ 4 * a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
    neg_partial_x0 A ^ 2 * a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem deriv_reduces_x_power_divisibility {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f) :
    (X : K⟦X⟧) ^ (n - 1) ∣ derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

private theorem derivative_commutation_identity (A P : MvPolynomial (Fin 2) K) (j₀ : K) (ψ d : K⟦X⟧) (m : ℕ) :
    mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 3) * derivative d -
        mv_polynomial_eval_map j₀ ψ (wronskian_like_operator A P (m + 1)) =
      mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) ^ 2 *
          derivative (mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mv_polynomial_eval_map j₀ ψ P) +
        mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) * mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 P) *
          derivative (mv_polynomial_eval_map j₀ ψ A) -
        (m + 1) * (mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) *
            mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A)) -
          mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 0 A) *
            mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))) *
          (mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mv_polynomial_eval_map j₀ ψ P) -
        (m + 1) * mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A)) *
          derivative (mv_polynomial_eval_map j₀ ψ A) *
          (mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mv_polynomial_eval_map j₀ ψ P +
            mv_polynomial_eval_map j₀ ψ P) := by
  rw [map_sub, Derivation.leibniz, derivative_pow, eval_map_derivative_chain_rule j₀ ψ P,
    eval_map_derivative_chain_rule j₀ ψ A, eval_map_derivative_chain_rule j₀ ψ (MvPolynomial.pderiv 1 A)]
  simp only [wronskian_like_operator, map_sub, map_mul, map_natCast, smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem j_invariant_divisibility_bound (A : MvPolynomial (Fin 2) K) (j₀ : K) (ψ : K⟦X⟧) {M : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mv_polynomial_eval_map j₀ ψ A) :
    (X : K⟦X⟧) ^ (M - 3) ∣ mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) ^ 6 * j_invariant_differential_operator j₀ ψ -
      mv_polynomial_eval_map j₀ ψ (j_invariant_numerator_polynomial A) := by
  set a := mv_polynomial_eval_map j₀ ψ (MvPolynomial.pderiv 1 A) with ha
  set p1 := mv_polynomial_eval_map j₀ ψ (neg_partial_x0 A) with hp1
  set p2 := mv_polynomial_eval_map j₀ ψ (p_star A) with hp2
  set two_pow_le_ack_three := mv_polynomial_eval_map j₀ ψ (p_double_star A) with hp3
  have hE : (X : K⟦X⟧) ^ (M - 1) ∣ derivative (mv_polynomial_eval_map j₀ ψ A) := deriv_reduces_x_power_divisibility hM
  have he1 : a ^ (0 + 1) * derivative ψ - p1 = derivative (mv_polynomial_eval_map j₀ ψ A) := by
    rw [eval_map_derivative_chain_rule, hp1, neg_partial_x0, map_neg, ha]; ring
  have h1 : (X : K⟦X⟧) ^ (M - 1) ∣ a ^ (0 + 1) * derivative ψ - p1 := he1 ▸ hE
  have h2 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 := by
    have hs := derivative_commutation_identity A (neg_partial_x0 A) j₀ ψ (derivative ψ) 0
    rw [← ha, ← hp1] at hs
    rw [hp2, p_star, show (2 + 1 : ℕ) = 0 + 3 from rfl, hs]
    have hd := deriv_reduces_x_power_divisibility h1
    have h_k_exists_2 : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (mv_polynomial_eval_map j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h_coeff_eq_4 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
      (pow_dvd_pow _ (by omega)).trans h1
    have hd' : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (a ^ (0 + 1) * derivative ψ - p1) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right h_k_exists_2 _))
      (dvd_mul_of_dvd_right h_coeff_eq_4 _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h_k_exists_2 _) _)
  have h3 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (4 + 1) * derivative (derivative (derivative ψ)) - two_pow_le_ack_three := by
    have hs := derivative_commutation_identity A (p_star A) j₀ ψ (derivative (derivative ψ)) 2
    rw [← ha, ← hp2] at hs
    rw [hp3, p_double_star, show (4 + 1 : ℕ) = 2 + 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, hs]
    have hd := deriv_reduces_x_power_divisibility h2
    have h_k_exists_2 : (X : K⟦X⟧) ^ (M - 3) ∣ derivative (mv_polynomial_eval_map j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h2' : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
      (pow_dvd_pow _ (by omega)).trans h2
    have hd' : (X : K⟦X⟧) ^ (M - 3) ∣
        derivative (a ^ (2 + 1) * derivative (derivative ψ) - p2) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right h_k_exists_2 _))
      (dvd_mul_of_dvd_right h2' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h_k_exists_2 _) _)
  have lift_seq_one : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
    (pow_dvd_pow _ (by omega)).trans h1
  have t_sq_le_iterate_113 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
    (pow_dvd_pow _ (by omega)).trans h2
  set e1 := a ^ (0 + 1) * derivative ψ - p1 with h_e1_def
  set e2 := a ^ (2 + 1) * derivative (derivative ψ) - p2 with e2_def
  set eval_rename_sum_inr_eq_aeval_map := a ^ (4 + 1) * derivative (derivative (derivative ψ)) - two_pow_le_ack_three with h_eval_eq_aeval
  have hx : mv_polynomial_eval_map j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by simp [mv_polynomial_eval_map]
  have hy : mv_polynomial_eval_map j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by simp [mv_polynomial_eval_map]
  set x := C j₀ + (X : K⟦X⟧) with hxd
  set y := C j₀ + ψ with h_directed
  have key : a ^ 6 * j_invariant_differential_operator j₀ ψ - mv_polynomial_eval_map j₀ ψ (j_invariant_numerator_polynomial A) =
      e1 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (2 * two_pow_le_ack_three + 2 * eval_rename_sum_inr_eq_aeval_map) +
          (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) * a ^ 2 *
            (4 * p1 ^ 3 + 6 * p1 ^ 2 * e1 + 4 * p1 * e1 ^ 2 + e1 ^ 3) -
          (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) * a ^ 4 * (2 * p1 + e1)) +
        e2 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (-3) * (2 * p2 + e2)) +
        eval_rename_sum_inr_eq_aeval_map * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * 2 * p1) := by
    simp only [j_invariant_numerator_polynomial, j_invariant_differential_operator, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy,
      ← ha, ← hp1, ← hp2, ← hp3, h_e1_def, e2_def, h_eval_eq_aeval]
    ring
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left lift_seq_one _) (dvd_mul_of_dvd_left t_sq_le_iterate_113 _))
    (dvd_mul_of_dvd_left h3 _)

private theorem constant_degree_of_zero_at_least_two (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem constant_degree_of_zero (i : Fin 2) (n : ℕ) :
    (n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem variable_degree_bound_valuation_height_bounds_5 (i k : Fin 2) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).degreeOf i ≤ if i = k then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private theorem quartic_j_factor_degree_bound (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 * (MvPolynomial.X k - 1728) ^ 2).degreeOf i ≤
      if i = k then 4 else 0 := by
  have h1 := variable_degree_bound_valuation_height_bounds_5 (K := K) i k
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 2) K) - 1728).degreeOf i ≤
      if i = k then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [constant_degree_of_zero_at_least_two]; omega))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h2)
  split_ifs at h3 h4 ⊢ <;> omega

private theorem quadratic_1968_factor_degree_bound (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 - 1968 * MvPolynomial.X k +
      2654208).degreeOf i ≤ if i = k then 2 else 0 := by
  have h1 := variable_degree_bound_valuation_height_bounds_5 (K := K) i k
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_mul_le i (1968 : MvPolynomial (Fin 2) K)
    (MvPolynomial.X k)).trans (Nat.add_le_add_left h1 _)
  rw [constant_degree_of_zero_at_least_two] at h4
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [constant_degree_of_zero_at_least_two]; omega))
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    split_ifs at h3 h4 ⊢ <;> omega

private theorem wronskian_operator_degree_bound {A P : MvPolynomial (Fin 2) K} {δ d : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) (hP : P.degreeOf i ≤ d) (m : ℕ) :
    (wronskian_like_operator A P m).degreeOf i ≤ 2 * δ + d := by
  have ha := (pderiv_degreeOf_leq_degreeOf i 1 A).trans (hA i)
  have hx := (pderiv_degreeOf_leq_degreeOf i 0 A).trans (hA i)
  have hax := ((pderiv_degreeOf_leq_degreeOf i 0 _).trans (pderiv_degreeOf_leq_degreeOf i 1 A)).trans (hA i)
  have hay := ((pderiv_degreeOf_leq_degreeOf i 1 _).trans (pderiv_degreeOf_leq_degreeOf i 1 A)).trans (hA i)
  have hpx := (pderiv_degreeOf_leq_degreeOf i 0 P).trans hP
  have hpy := (pderiv_degreeOf_leq_degreeOf i 1 P).trans hP
  unfold wronskian_like_operator
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have := (MvPolynomial.degreeOf_sub_le i (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P)
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P)).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hpx))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hpy)))
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (m : MvPolynomial (Fin 2) K) P).trans
      (Nat.add_le_add_right (le_of_eq (constant_degree_of_zero i m)) _)
    have h2 := (MvPolynomial.degreeOf_sub_le i
      (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A))
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hax))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hay)))
    omega

private theorem j_numerator_degree_bound {A : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) : (j_invariant_numerator_polynomial A).degreeOf i ≤ 6 * δ + 4 := by
  have ha := (pderiv_degreeOf_leq_degreeOf i 1 A).trans (hA i)
  have h1 : (neg_partial_x0 A).degreeOf i ≤ δ := by
    unfold neg_partial_x0
    rw [MvPolynomial.degreeOf_neg]
    exact (pderiv_degreeOf_leq_degreeOf i 0 A).trans (hA i)
  have h2 : (p_star A).degreeOf i ≤ 2 * δ + δ := wronskian_operator_degree_bound hA i h1 1
  have h3 : (p_double_star A).degreeOf i ≤ 2 * δ + (2 * δ + δ) := wronskian_operator_degree_bound hA i h2 3
  have qx := quartic_j_factor_degree_bound (K := K) i 0
  have h_eq_4 := quartic_j_factor_degree_bound (K := K) i 1
  have sum_x_coords := quadratic_1968_factor_degree_bound (K := K) i 0
  have cross_term_matrix := quadratic_1968_factor_degree_bound (K := K) i 1
  have hxy : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  unfold j_invariant_numerator_polynomial
  simp only
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have u1 : (2 * neg_partial_x0 A * p_double_star A).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i (2 * neg_partial_x0 A) (p_double_star A)).trans
          (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le i 2 (neg_partial_x0 A)).trans
            (Nat.add_le_add (le_of_eq (constant_degree_of_zero_at_least_two i 2)) h1)) h3)
        omega
      have primrec_snd_unpair : (3 * p_star A ^ 2).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i 3 (p_star A ^ 2)).trans
          (Nat.add_le_add (le_of_eq (constant_degree_of_zero_at_least_two i 3))
            ((MvPolynomial.degreeOf_pow_le i (p_star A) 2).trans (Nat.mul_le_mul_left 2 h2)))
        omega
      have t1 := (MvPolynomial.degreeOf_sub_le i (2 * neg_partial_x0 A * p_double_star A)
        (3 * p_star A ^ 2)).trans (max_le u1 primrec_snd_unpair)
      have t2 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add qx h_eq_4)
      rcases hxy with rfl | rfl <;> simp at t2 <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
          ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 h1))
          ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 ha)))) cross_term_matrix)
      rcases hxy with rfl | rfl <;> simp at t1 qx <;> omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h1))
        ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 ha)))) sum_x_coords)
    rcases hxy with rfl | rfl <;> simp at t1 h_eq_4 <;> omega

private theorem power_series_divisibility_approximation (j₀ : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) {M k : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mv_polynomial_eval_map j₀ φ A) (hk : k ≤ M) {w : K⟦X⟧} (hw : IsUnit w)
    (ha : mv_polynomial_eval_map j₀ φ (MvPolynomial.pderiv 1 A) = X ^ k * w) :
    ∃ ψ : K⟦X⟧, (X : K⟦X⟧) ^ (M - k) ∣ ψ - φ ∧ (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mv_polynomial_eval_map j₀ ψ A := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨r, hr⟩ := taylor_expansion_remainder_div_t_sq j₀ φ (-(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧))) A
  refine ⟨φ + -(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧)), ⟨-(e * (↑(v⁻¹) : K⟦X⟧)), by ring⟩,
    ⟨(e * (↑(v⁻¹) : K⟦X⟧)) ^ 2 * r, ?_⟩⟩
  have block_action_eq : (X : K⟦X⟧) ^ M = X ^ k * X ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have boolean_component_weight : (↑v : K⟦X⟧) * (↑(v⁻¹) : K⟦X⟧) = 1 := Units.mul_inv v
  rw [he, ha, block_action_eq] at hr
  have h2 : (X : K⟦X⟧) ^ (2 * (M - k)) = (X ^ (M - k)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2]
  linear_combination hr - X ^ k * X ^ (M - k) * e * boolean_component_weight

theorem vanishing_implies_zero_instance : vanishing_implies_zero_valuation_height_bounds_5 := by
  intro K _ _ j₀ u φ A δ sieve_bound hu hφ hA total_coeff_degree hdvd
  change (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ mv_polynomial_eval_map (j₀ : K) φ A at hdvd
  change mv_polynomial_eval_map (j₀ : K) φ A = 0
  have sym_implies := j_invariant_operator_vanishes hφ
  have ratfunc_eval_quot : ∀ (ψ : K⟦X⟧) (R : Polynomial K), mv_polynomial_eval_map (j₀ : K) ψ
      (Polynomial.aeval (MvPolynomial.X 0) R) = Polynomial.aeval (C (j₀ : K) + X) R := by
    intro ψ R
    rw [← Polynomial.aeval_algHom_apply]
    simp [mv_polynomial_eval_map]
  have helim : ∀ {B : MvPolynomial (Fin 2) K} {b N : ℕ}, 0 < A.degreeOf 1 → ¬ A ∣ B →
      (∀ i, B.degreeOf i ≤ b) → (X : K⟦X⟧) ^ N ∣ mv_polynomial_eval_map (j₀ : K) φ A →
      (X : K⟦X⟧) ^ N ∣ mv_polynomial_eval_map (j₀ : K) φ B → N ≤ 2 * δ * b := by
    intro B b N hpos hAB hb h_norm_convergence hNB
    obtain ⟨R, r_nonneg, h_has_fderiv, U, V, hUV⟩ := bivariate_resultant_bound hA hpos hAB total_coeff_degree hb
    have hN : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C (j₀ : K) + X) R := by
      rw [← ratfunc_eval_quot φ R, hUV, map_add, map_mul, map_mul]
      exact dvd_add (dvd_mul_of_dvd_right h_norm_convergence _) (dvd_mul_of_dvd_right hNB _)
    exact (power_series_X_divisibility_degree_bound _ r_nonneg hN).trans h_has_fderiv
  by_cases h1 : A.degreeOf 1 = 0
  · exfalso
    obtain ⟨R, h_sign_order_bounds, rfl⟩ := mv_poly_degree_zero_in_var1_is_univariate h1
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hA
    rw [ratfunc_eval_quot] at hdvd
    have := power_series_X_divisibility_degree_bound _ hR hdvd
    have := total_coeff_degree 0
    nlinarith
  have hpos : 0 < A.degreeOf 1 := Nat.pos_of_ne_zero h1
  have hδ : 1 ≤ δ := hpos.trans_le (total_coeff_degree 1)
  have is_integral_y : ¬ (X : K⟦X⟧) ^ (2 * δ * δ + 1) ∣
      mv_polynomial_eval_map (j₀ : K) φ (MvPolynomial.pderiv 1 A) := by
    intro h
    have := helim hpos (irreducible_not_divides_pderiv hA hpos)
      (fun i => (pderiv_degreeOf_leq_degreeOf i 1 A).trans (total_coeff_degree i))
      ((pow_dvd_pow _ (by nlinarith)).trans hdvd) h
    omega
  obtain ⟨k, hk, w, hw, ha⟩ := power_series_X_factorization is_integral_y
  by_cases hB : A ∣ j_invariant_numerator_polynomial A
  · have step : ∀ M, 60 * δ ^ 2 + 1 ≤ M → (X : K⟦X⟧) ^ M ∣ mv_polynomial_eval_map (j₀ : K) φ A →
        (X : K⟦X⟧) ^ (M + 1) ∣ mv_polynomial_eval_map (j₀ : K) φ A := by
      intro M hM h_in_z_a
      have h_degree_bound_18 : 8 * k + 5 ≤ M := by nlinarith
      obtain ⟨ψ, hψφ, h_psi_eq_phi⟩ := power_series_divisibility_approximation (j₀ : K) φ A h_in_z_a (by omega) hw ha
      obtain ⟨w', hw', ha'⟩ : ∃ w' : K⟦X⟧, IsUnit w' ∧
          mv_polynomial_eval_map (j₀ : K) ψ (MvPolynomial.pderiv 1 A) = X ^ k * w' := by
        obtain ⟨r, hr⟩ := eval_map_congruence_mod_X_N (j₀ : K) hψφ (MvPolynomial.pderiv 1 A)
        refine ⟨w + X ^ (M - k - k) * r, ?_, ?_⟩
        · rw [PowerSeries.isUnit_iff_constantCoeff] at hw ⊢
          have : M - k - k ≠ 0 := by omega
          simpa [map_add, map_mul, map_pow, constantCoeff_X, zero_pow this] using hw
        · have e : (X : K⟦X⟧) ^ (M - k) = X ^ k * X ^ (M - k - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hr
          linear_combination hr + ha
      have happ := j_invariant_divisibility_bound A (j₀ : K) ψ h_psi_eq_phi
      obtain ⟨carlson_lucks_ideal, quotient_group_bound⟩ := hB
      have h_dvd_eval : (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mv_polynomial_eval_map (j₀ : K) ψ (j_invariant_numerator_polynomial A) := by
        rw [quotient_group_bound, map_mul]
        exact dvd_mul_of_dvd_left h_psi_eq_phi _
      have reduction_coordinate_height_dichotomy : (X : K⟦X⟧) ^ (2 * (M - k) - 3) ∣ (X ^ k * w') ^ 6 * j_invariant_differential_operator (j₀ : K) ψ := by
        rw [← ha']
        have := dvd_add happ ((pow_dvd_pow X (Nat.sub_le _ 3)).trans h_dvd_eval)
        simpa using this
      have h_x_pow_div : (X : K⟦X⟧) ^ (2 * (M - k) - 3 - 6 * k) ∣ j_invariant_differential_operator (j₀ : K) ψ := by
        have e1 : 2 * (M - k) - 3 = 6 * k + (2 * (M - k) - 3 - 6 * k) := by omega
        rw [e1, pow_add, mul_pow, ← pow_mul, mul_comm k 6, mul_assoc] at reduction_coordinate_height_dichotomy
        have a6_ne_zero := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp reduction_coordinate_height_dichotomy
        exact ((hw'.pow 6).dvd_mul_left).mp a6_ne_zero
      have hc := PowerSeries.X_pow_dvd_iff.mp hψφ
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      simp only [map_sub, sub_eq_zero] at h0 h1
      have psi_zero_eq : constantCoeff ψ = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hφ.1]
      have h_cont_diff_local_inverse : coeff 1 ψ = u := by rw [h1, hφ.2.1]
      have huniq := hensel_lift_full_step sieve_bound hu hφ.1 hφ.2.1 psi_zero_eq h_cont_diff_local_inverse sym_implies h_x_pow_div
      have hdiff := eval_map_congruence_mod_X_N (j₀ : K) huniq A
      have hfin : (X : K⟦X⟧) ^ (M + 1) ∣
          mv_polynomial_eval_map (j₀ : K) ψ A - (mv_polynomial_eval_map (j₀ : K) ψ A - mv_polynomial_eval_map (j₀ : K) φ A) :=
        dvd_sub ((pow_dvd_pow X (by omega)).trans h_psi_eq_phi) ((pow_dvd_pow X (by omega)).trans hdiff)
      simpa using hfin
    have cubic_diophantine_bound_for_helper_fn : ∀ n, (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1 + n) ∣ mv_polynomial_eval_map (j₀ : K) φ A := by
      intro n
      induction n with
      | zero => simpa using hdvd
      | succ n ih => simpa [add_assoc] using step _ (by omega) ih
    ext n
    have := PowerSeries.X_pow_dvd_iff.mp (cubic_diophantine_bound_for_helper_fn n)
    simpa using this n (by omega)
  · have hres := j_invariant_divisibility_bound A (j₀ : K) φ hdvd
    rw [sym_implies, mul_zero, zero_sub, dvd_neg] at hres
    have := helim hpos hB (j_numerator_degree_bound total_coeff_degree)
      ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hdvd) hres
    have h3 : 3 ≤ 60 * δ ^ 2 + 1 := by nlinarith
    zify [h3] at this
    nlinarith

end valuation_height_bounds_4
