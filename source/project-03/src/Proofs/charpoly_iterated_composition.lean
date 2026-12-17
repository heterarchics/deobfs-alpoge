module
public import Proofs.bivariate_poly_eval

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private lemma scaled_derivative_monic_degree [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r + 1) :
    (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).Monic ∧
      (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree = r := by
  have hle : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree ≤ r :=
    (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le B).trans (by omega))
  have hc : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).coeff r = 1 := by
    rw [coeff_C_mul, coeff_derivative, show B.coeff (r + 1) = 1 by rw [← hr]; exact hB,
      one_mul, show ((r : R) + 1) = algebraMap ℚ R (r + 1) by simp, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one r hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

theorem is_monic_linear_recurrence_and_polynomial_bounds (r : ℕ) (B : R[X]) : (charpoly_modular_matrix r B).Monic :=
  Matrix.charpoly_monic _

theorem nat_degree [Nontrivial R] (r : ℕ) (B : R[X]) : (charpoly_modular_matrix r B).natDegree = r := by
  rw [charpoly_modular_matrix, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem monic_and_degree [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) : (iterated_composition r B).Monic ∧ (iterated_composition r B).natDegree = r.factorial := by
  induction r generalizing B with
  | zero => simp [iterated_composition]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (is_monic_linear_recurrence_and_polynomial_bounds r B) (nat_degree r B)
    rw [iterated_composition]
    refine ⟨h1.comp hB (by omega), ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [h1.leadingCoeff, hB.leadingCoeff]), h2, hr,
      Nat.factorial_succ, mul_comm]

theorem commutes_with_map_linear_recurrence_and_polynomial_bounds_2 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic) (hr : B.natDegree = r + 1)
    (f : R →+* S) : charpoly_modular_matrix r (B.map f) = (charpoly_modular_matrix r B).map f := by
  rw [charpoly_modular_matrix, charpoly_modular_matrix, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← coeff_map,
    map_modByMonic f (scaled_derivative_monic_degree hB hr).1, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, derivative_map,
    RingHom.map_rat_algebraMap f]

theorem commutes_with_map_linear_recurrence_and_polynomial_bounds_3 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) : iterated_composition r (B.map f) = (iterated_composition r B).map f := by
  induction r generalizing B with
  | zero => simp [iterated_composition]
  | succ r ih =>
    rw [iterated_composition, iterated_composition, commutes_with_map_linear_recurrence_and_polynomial_bounds_2 hB hr,
      ih (is_monic_linear_recurrence_and_polynomial_bounds r B) (nat_degree r B), Polynomial.map_comp]

theorem commutes_with_map_linear_recurrence_and_polynomial_bounds_4 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) (i : Fin r) :
    iterated_eval_sequence r (B.map f) i = f (iterated_eval_sequence r B i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [iterated_eval_sequence, Fin.cons_zero]
      rw [commutes_with_map_linear_recurrence_and_polynomial_bounds_2 hB hr, commutes_with_map_linear_recurrence_and_polynomial_bounds_3 (is_monic_linear_recurrence_and_polynomial_bounds r B) (nat_degree r B),
        eval_zero_map]
    | succ i =>
      simp only [iterated_eval_sequence, Fin.cons_succ]
      rw [commutes_with_map_linear_recurrence_and_polynomial_bounds_2 hB hr]
      exact ih (is_monic_linear_recurrence_and_polynomial_bounds r B) (nat_degree r B) i

end

private lemma eval_at_root_of_derivative {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]}
    (hB : B.Monic) (hr : B.natDegree = r + 1) {b : k} (hb : (derivative B).eval b = 0) :
    (charpoly_modular_matrix r B).eval (B.eval b) = 0 := by
  obtain ⟨hD, norm_quotient_ge_one⟩ := scaled_derivative_monic_degree hB hr
  rw [charpoly_modular_matrix, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  set D := C (algebraMap ℚ k ((r + 1 : ℚ)⁻¹)) * derivative B with h_disc_eq
  have h_param_power_bound : D.eval b = 0 := by simp [h_disc_eq, hb]
  have hD1 : D ≠ 1 := fun h => by simp [h] at h_param_power_bound
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h =>
    hD1 (eq_one_of_monic_natDegree_zero hD (norm_quotient_ge_one.trans h))
  refine ⟨fun i => b ^ (i : ℕ), fun h => by simpa using congr_fun h ⟨0, hr0⟩, ?_⟩
  ext j
  have lin_diff_eq : ((B * X ^ (j : ℕ)) %ₘ D).eval b = B.eval b * b ^ (j : ℕ) := by
    have h := congr_arg (eval b) (modByMonic_add_div (B * X ^ (j : ℕ)) D)
    rwa [eval_add, eval_mul, h_param_power_bound, zero_mul, add_zero, eval_mul, eval_pow, eval_X] at h
  have hsum : ∑ i : Fin r, b ^ (i : ℕ) * ((B * X ^ (j : ℕ)) %ₘ D).coeff i =
      B.eval b * b ^ (j : ℕ) := by
    rw [← lin_diff_eq, eval_eq_sum_range' ((natDegree_modByMonic_lt _ hD hD1).trans_eq norm_quotient_ge_one),
      ← Fin.sum_univ_eq_sum_range (fun i => ((B * X ^ (j : ℕ)) %ₘ D).coeff i * b ^ i)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  rw [sub_eq_zero, mul_comm]
  exact hsum.symm

theorem eval_decomposition_linear_recurrence_and_polynomial_bounds {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (b : k)
    (hb : B.eval b = 0 ∨ (derivative (iterated_composition r B)).eval b = 0) :
    ∃ i, (iterated_composition r B).eval b = iterated_eval_sequence r B i := by
  induction r generalizing B b with
  | zero => simp [eq_one_of_monic_natDegree_zero hB hr, iterated_composition] at hb
  | succ r ih =>
    have hS := is_monic_linear_recurrence_and_polynomial_bounds r B
    have map_r_eq_s := nat_degree r B
    rw [iterated_composition, derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hb
    rw [iterated_composition, eval_comp]
    rcases hb with hb | hb | hb
    · exact ⟨0, by simp [iterated_eval_sequence, hb]⟩
    · obtain ⟨i, hi⟩ := ih hS map_r_eq_s (B.eval b) (Or.inl (eval_at_root_of_derivative hB hr hb))
      exact ⟨i.succ, by simp [iterated_eval_sequence, hi]⟩
    · obtain ⟨i, hi⟩ := ih hS map_r_eq_s (B.eval b) (Or.inr hb)
      exact ⟨i.succ, by simp [iterated_eval_sequence, hi]⟩

theorem universal_polynomial_expressions (r : ℕ) :
    ∃ (p : ℕ → MvPolynomial (Fin r) ℚ) (a : Fin r → MvPolynomial (Fin r) ℚ),
      ∀ (F : Type) [Field F] [CharZero F] (B : F[X]), B.Monic → B.natDegree = r →
        (∀ j, (iterated_composition r B).coeff j = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (p j)) ∧
          ∀ i, iterated_eval_sequence r B i = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (a i) := by
  set U : (MvPolynomial (Fin r) ℚ)[X] :=
    X ^ r + ∑ i : Fin r, C (MvPolynomial.X i) * X ^ (i : ℕ) with hU
  have total_coeff_degree := degree_sum_fin_lt (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℚ))
  have h_nat_degree_bound_3 : U.Monic := monic_X_pow_add total_coeff_degree
  have logHeight_nat_bound : U.natDegree = r := by
    rw [hU, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨fun j => (iterated_composition r U).coeff j, iterated_eval_sequence r U, fun F _ _ B hB hr => ?_⟩
  set f : MvPolynomial (Fin r) ℚ →+* F := (MvPolynomial.aeval (R := ℚ) fun i : Fin r => B.coeff i).toRingHom with hf
  have is_unit_preserved_under_ring_map : U.map f = B := by
    conv_rhs => rw [hB.as_sum, hr]
    simp [hU, hf, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (B.coeff i) * X ^ i)]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · conv_lhs => rw [← is_unit_preserved_under_ring_map]
    rw [commutes_with_map_linear_recurrence_and_polynomial_bounds_3 h_nat_degree_bound_3 logHeight_nat_bound f, coeff_map]
    rfl
  · conv_lhs => rw [← is_unit_preserved_under_ring_map]
    rw [commutes_with_map_linear_recurrence_and_polynomial_bounds_4 h_nat_degree_bound_3 logHeight_nat_bound f]
    rfl

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
