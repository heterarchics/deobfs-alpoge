import Proofs.polynomial_integer_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.W
open Polynomial Finset
variable {ι : Type} {a b : ℕ} {P Q : (MvPolynomial ι ℤ)[X]}
def definable_by_bounded_degree_polynomials (a : ℕ) (P : (MvPolynomial ι ℤ)[X]) : Prop := P.natDegree ≤ a ∧ ∀ (H : ℤ) (v : ι → ℤ), 2 ≤ H → (∀ i, |v i| ≤ H) →
  ∀ s, |MvPolynomial.eval v (P.coeff s)| ≤ H ^ a
theorem definable_by_bounded_degree_polynomials.le (h : definable_by_bounded_degree_polynomials a P) (l : a ≤ b) : definable_by_bounded_degree_polynomials b P := ⟨h.1.trans l, fun H v p q s => (h.2 H v p q s).trans (pow_le_pow_right₀ (by omega) l)⟩
theorem definable_by_bounded_degree_polynomials.neg_2 (h : definable_by_bounded_degree_polynomials a P) : definable_by_bounded_degree_polynomials a (-P) := ⟨by simpa using h.1, fun H v p q s => by simpa using h.2 H v p q s⟩
theorem bounded_coefficients_zero : definable_by_bounded_degree_polynomials a (0 : (MvPolynomial ι ℤ)[X]) := ⟨by simp, fun H v p _ s => by simpa using pow_nonneg (by omega) a⟩
theorem bounded_coefficients_one : definable_by_bounded_degree_polynomials 0 (1 : (MvPolynomial ι ℤ)[X]) := ⟨by simp, fun H v p _ s => by rw [coeff_one]; split_ifs <;> simp⟩
theorem bounded_coefficients_monomial (i : ι) (k : ℕ) : definable_by_bounded_degree_polynomials (k + 1) (C (.X i) * X ^ k) := ⟨(natDegree_C_mul_X_pow_le _ _).trans k.le_succ, fun H v p q s => by
  rw [coeff_C_mul_X_pow]; split_ifs
  exacts [by simpa using (q i).trans (le_self_pow₀ (by omega) k.succ_ne_zero), by simpa using pow_nonneg (by omega) _]⟩
theorem one_X_explicit_bound_construction (i : ι) : definable_by_bounded_degree_polynomials 1 (C (.X i)) := by simpa using bounded_coefficients_monomial i 0
theorem nat_succ_le_pow {H : ℤ} (p : 2 ≤ H) (n : ℕ) : ((n + 1 : ℕ) : ℤ) ≤ H ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two p n)
theorem definable_by_bounded_degree_polynomials.mul (h : definable_by_bounded_degree_polynomials a P) (h' : definable_by_bounded_degree_polynomials b Q) : definable_by_bounded_degree_polynomials (a + b + (a + b)) (P * Q) := by
  have d := natDegree_mul_le.trans (add_le_add h.1 h'.1)
  refine ⟨d.trans le_self_add, fun H v p q s => ?_⟩
  rcases lt_or_ge (a + b) s with l | l
  · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt l), map_zero, abs_zero]; positivity
  rw [coeff_mul, map_sum, pow_add]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (H ^ (a + b)) fun x _ => ?_).trans ?_)
  · rw [map_mul, abs_mul, pow_add]; exact mul_le_mul (h.2 H v p q _) (h'.2 H v p q _) (abs_nonneg _) (by positivity)
  · rw [Nat.card_antidiagonal, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((nat_succ_le_pow p s).trans (pow_le_pow_right₀ (by omega) l)) (by positivity)
theorem definable_by_bounded_degree_polynomials.pow (h : definable_by_bounded_degree_polynomials a P) (k : ℕ) : definable_by_bounded_degree_polynomials (4 ^ k * a) (P ^ k) := by
  induction k with
  | zero => exact (pow_zero P).symm ▸ bounded_coefficients_one.le (Nat.zero_le _)
  | succ k u => exact (pow_succ P k).symm ▸ (u.mul h).le (by rw [pow_succ]; nlinarith [Nat.one_le_pow k 4 four_pos, Nat.zero_le a])
theorem sum_explicit_bound_construction (n : ℕ) {f : ℕ → (MvPolynomial ι ℤ)[X]} (h : ∀ j < n, definable_by_bounded_degree_polynomials a (f j)) : definable_by_bounded_degree_polynomials (n + a) (∑ j ∈ range n, f j) :=
  ⟨(natDegree_sum_le_of_forall_le _ _ fun j m => (h j (mem_range.1 m)).1).trans le_add_self, fun H v p q s => by
    rw [finset_sum_coeff, map_sum, pow_add]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j m => (h j (mem_range.1 m)).2 H v p q s).trans ?_)
    rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 n.le_succ).trans (nat_succ_le_pow p n)) (by positivity)⟩
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.spectral_four_square in
theorem X_pair (n : ℕ) {p : (ℕ × ℕ) × Fin 4} (h : p ∈ (range n ×ˢ range n) ×ˢ univ) : definable_by_bounded_degree_polynomials (4 ^ n * (22 * n)) (off_diag_param n MvPolynomial.X p) := by
  have h1 := mem_range.1 (mem_product.1 (mem_product.1 h).1).1
  have h2 := mem_range.1 (mem_product.1 (mem_product.1 h).1).2
  have h3 : p.1.1 + p.1.2 + 1 + (n + 2 * (1 + 4 ^ n * (n + 2 * n))) ≤ 4 ^ n * (11 * n) := by
    have : 0 < 4 ^ n := by positivity
    generalize 4 ^ n = a at this
    nlinarith [Nat.le_mul_of_pos_left n this]
  refine definable_by_bounded_degree_polynomials.le ?_ (show _ ≤ _ from (add_le_add h3 h3).trans_eq (by ring))
  unfold off_diag_param inv_apply_2 ev
  refine definable_by_bounded_degree_polynomials.mul (bounded_coefficients_monomial _ _) (sum_explicit_bound_construction n fun k l => definable_by_bounded_degree_polynomials.le (definable_by_bounded_degree_polynomials.mul (one_X_explicit_bound_construction _) (definable_by_bounded_degree_polynomials.pow (definable_by_bounded_degree_polynomials.neg_2 (sum_explicit_bound_construction (a := 2 * n) n fun j m =>
    definable_by_bounded_degree_polynomials.le (bounded_coefficients_monomial _ _) ?_)) k)) ?_)
  · omega
  · have := Nat.mul_le_mul_right (n + 2 * n) (Nat.pow_le_pow_right (n := 4) (by omega) l.le)
    linarith
end fast_growing_bounds_algebraic.W
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.spectral_four_square
open Matrix Polynomial Finset fast_growing_bounds_algebraic.W
theorem _root_.fast_growing_bounds_algebraic.W.four_square_existence {R ι : Type} [CommRing R] (s : Finset ι) (x : ι → R) (Z : R → Prop) (z : Z 0) (z' : ∀ a, Z a → Z (-a))
    (h : ∀ i ∈ s, Z (x i)) :
    ∃ r ≤ 2 ^ s.card, 0 < r ∧ ∃ T : sq_matrix r R, (∀ i j, Z (T i j)) ∧ Tᵀ = T ∧ T * T = diagonal fun _ => ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, one_pos, 0, fun _ _ => z, rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, l, height_zero_real, T, h0, h1, h2⟩ := ih fun i m => h i (mem_insert_of_mem m)
    refine ⟨r + r, by rw [card_insert_of_notMem ha]; omega, by omega,
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks T (x a • 1) (x a • 1) (-T)), fun i j => ?_, ?_, ?_⟩
    · have k : ∀ i j, Z ((x a • (1 : sq_matrix r R)) i j) := fun i j => by
        rw [smul_one_eq_diagonal, diagonal_apply]; split_ifs; exacts [h a (mem_insert_self a s), z]
      rw [reindex_apply, submatrix_apply]
      rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
      exacts [h0 i j, k i j, k i j, z' _ (h0 i j)]
    · simp [transpose_reindex, fromBlocks_transpose, h1]
    · have : fromBlocks T (x a • 1) (x a • 1) (-T) * fromBlocks T (x a • 1) (x a • 1) (-T) =
          (∑ i ∈ insert a s, x i ^ 2) • (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) := by
        rw [← smul_one_eq_diagonal] at h2
        rw [fromBlocks_multiply, sum_insert ha, ← fromBlocks_one, fromBlocks_smul]
        congr 1 <;> simp [h2, smul_smul, add_smul, sq, add_comm]
      rw [reindex_apply, submatrix_mul_equiv, this, smul_one_eq_diagonal, submatrix_diagonal_equiv]
      rfl
theorem _root_.fast_growing_bounds_algebraic.W.polynomial_four_square_bound (m : ℕ) : ∃ c ≤ (4 * m + 1) * (m + 1) * (4 ^ (m + 1) * (22 * (m + 1)) + 1) + 4 ^ (m + 1) * (22 * (m + 1)),
    ∃ r ≤ 2 ^ ((m + 1) * (m + 1) * 4), 0 < r ∧ ∀ (β : sq_matrix m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
      0 < x.re ∧ x.re ≤ N) → ∃ (T : sq_matrix r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
        (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
        (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β := by
  obtain ⟨r, nat_literal_bound, height_zero_real, T, spec_condition_a, T1, iterated_tower_bounds⟩ := four_square_existence ((range (m + 1) ×ˢ range (m + 1)) ×ˢ univ) (off_diag_param (m + 1) (MvPolynomial.X (R := ℤ))) _ bounded_coefficients_zero
    (fun _ => definable_by_bounded_degree_polynomials.neg_2) fun _ => X_pair _
  generalize 4 ^ (m + 1) * (22 * (m + 1)) = e at spec_condition_a
  refine ⟨_, le_rfl, r, by simpa using nat_literal_bound, height_zero_real, fun β N h => ?_⟩
  obtain ⟨c, c0, c1, c2⟩ := to_nat_primrec β N h
  set E : ℤ[X] := ev (m + 1) fun j => c (2 * j) with hE
  set O : ℤ[X] := ev (m + 1) fun j => c (2 * j + 1) with hO
  have matrix_right_inverse : aeval β (E - X * O) = 0 := by
    rw [← c2 (2 * (m + 1)) (by omega), shift_odd_indexed_linear_map, hE, hO, ev, ev, mul_sum, map_sub, map_sum, map_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun j _ => ?_
    · rw [C_mul', map_smul, map_pow, aeval_X, (even_two_mul j).neg_pow]
    · rw [mul_left_comm, C_mul', map_smul, ← pow_succ', map_pow, aeval_X, (odd_two_mul_add_one j).neg_pow, smul_neg]
  have mp : ∀ p : ℤ[X], (aeval β p).map (Int.cast : ℤ → ℂ) = aeval (β.map (Int.cast : ℤ → ℂ)) (p.map (algebraMap ℤ ℂ)) :=
    fun p => by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Int.castRingHom ℂ).mapMatrix.toIntAlgHom β p).symm
  have shift_two : 1 ≤ N + 2 := by omega
  obtain ⟨q, q0, q_bracket_bound, pm_identity⟩ := to_nat_primrec (aeval β O) ((N + 2) ^ (4 * m)) fun z hz => by
    haveI : Nontrivial (sq_matrix m ℂ) := by_contra fun s => by
      rw [not_nontrivial_iff_subsingleton] at s
      simp at hz
    rw [mp, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have z0 := spectrum.subset_polynomial_aeval _ ((E - X * O).map (algebraMap ℤ ℂ)) ⟨x, hx, rfl⟩
    rw [← mp, matrix_right_inverse, Matrix.map_zero _ Int.cast_zero, spectrum.zero_eq, Set.mem_singleton_iff] at z0
    obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := h x hx
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = t := ⟨x.re, Complex.ext rfl x1⟩
    have smul_linear_map : ∀ f : ℕ → ℕ, eval (t : ℂ) ((ev (m + 1) fun j => (f j : ℤ)).map (algebraMap ℤ ℂ)) =
        ((∑ j ∈ range (m + 1), f j * t ^ (2 * j) : ℝ) : ℂ) := fun f => by simp [ev, Polynomial.map_sum, eval_finset_sum]
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, eval_sub, eval_mul, eval_X, hE, hO, smul_linear_map] at z0
    simp only [hO, smul_linear_map, Complex.ofReal_re, Complex.ofReal_im, true_and] at c0_prime_bound n0_times_c0_cubed_bound ⊢
    have integer_matrix_one : ∑ j ∈ range (m + 1), (c (2 * j) : ℝ) * t ^ (2 * j) = t * ∑ j ∈ range (m + 1), c (2 * j + 1) * t ^ (2 * j) := by
      exact_mod_cast sub_eq_zero.1 z0
    refine ⟨(mul_pos_iff_of_pos_left c0_prime_bound).1 (integer_matrix_one.symm.ge.trans_lt' (sum_pos' (fun j _ => by positivity) ⟨0, by simp, by simpa using c0⟩)), ?_⟩
    have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
    refine le_trans (sum_le_card_nsmul _ _ ((N + 2 : ℝ) ^ m * (N + 2) ^ (2 * m)) fun j hj =>
      mul_le_mul ?_ ?_ (pow_pos c0_prime_bound _).le (by positivity)) ?_
    · exact_mod_cast (c1 _).trans (Nat.pow_le_pow_left (by omega) m)
    · exact (pow_le_pow_left₀ c0_prime_bound.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by have := mem_range.1 hj; omega))
    · have : ((m + 1 : ℕ) : ℝ) ≤ (N + 2) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left (by omega) m)
      rw [card_range, nsmul_eq_mul, show 4 * m = m + (m + 2 * m) by omega]
      push_cast at this ⊢
      rw [pow_add, pow_add]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  choose a₀ a₁ a₂ a₃ ha using fun p : ℕ × ℕ => Nat.sum_four_squares (c (2 * p.1) * c (2 * p.2 + 1))
  let w : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) × Fin 4 → ℕ := Sum.elim (Sum.elim c q) fun p => ![a₀ p.1, a₁ p.1, a₂ p.1, a₃ p.1] p.2
  set H := (N + 2) ^ ((4 * m + 1) * (m + 1)) with hH
  have hh_decomposition : ∀ k, q k ≤ H := fun k => (q_bracket_bound k).trans (by
    have : (N + 2) ^ (4 * m) + 1 ≤ (N + 2) ^ (4 * m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hH, pow_mul _ (4 * m + 1)]
    exact (Nat.pow_le_pow_left this m).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have cH : ∀ k, c k ≤ H := fun k => (c1 k).trans ((Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right shift_two (by nlinarith)))
  have default_weight_vector : ∀ i, w i ≤ H := by
    rintro ((k | k) | ⟨p, s⟩)
    exacts [cH k, hh_decomposition k, (Nat.pow_le_pow_iff_left two_ne_zero).1 (by
      have := ha p
      have := Nat.mul_le_mul (cH (2 * p.1)) (cH (2 * p.2 + 1))
      rw [sq H]
      fin_cases s <;> simp [w] <;> omega)]
  have H2 : 2 ≤ H := (Nat.le_add_left 2 N).trans (Nat.le_self_pow (by positivity) _)
  have HH : H ^ (e + 1) ≤ (N + 2) ^ ((4 * m + 1) * (m + 1) * (e + 1) + e) := by
    rw [hH, ← pow_mul]; exact Nat.pow_le_pow_right shift_two (Nat.le_add_right _ _)
  let φ := mapRingHom (MvPolynomial.eval fun i => (w i : ℤ))
  refine ⟨T.map φ, q 0, q0, (hh_decomposition 0).trans ((Nat.le_self_pow (by omega) H).trans HH), by rw [← transpose_map, T1],
    fun i j => ⟨natDegree_map_le.trans ((spec_condition_a i j).1.trans (Nat.le_add_left _ _)), fun s => ?_⟩, ?_⟩
  · change |((T i j).map _).coeff s| ≤ _
    rw [coeff_map]
    · refine ((spec_condition_a i j).2 H _ (by exact_mod_cast H2) (fun i => by rw [Nat.abs_cast]; exact_mod_cast default_weight_vector i) s).trans ?_
      exact_mod_cast (Nat.pow_le_pow_right (by omega) (Nat.le_succ e)).trans HH
  set R : ℤ[X] := inv_apply_2 (m + 1) (fun k => c k) fun k => q k with hR
  have matrix_left_inverse : aeval β (O * R - C (q 0 : ℤ)) = 0 := by
    have := pm_identity (m + 1 + 1) (by omega)
    rw [sum_range_succ'] at this
    rw [← neg_eq_zero, ← this, ← map_neg, neg_sub', ← neg_mul, hR, inv_apply_2, ← hO, mul_sum, sub_neg_eq_add, map_add, map_sum, aeval_C,
      pow_zero, Algebra.algebraMap_eq_smul_one]
    congr 1
    exact sum_congr rfl fun k _ => by rw [mul_left_comm, C_mul', map_smul, ← pow_succ', map_pow, map_neg]
  have unit_shift_lemma : φ (∑ p ∈ (range (m + 1) ×ˢ range (m + 1)) ×ˢ univ, off_diag_param (m + 1) MvPolynomial.X p ^ 2) = E * O * R ^ 2 := by
    have : ∀ p, φ (off_diag_param (m + 1) MvPolynomial.X p) = C (w (.inr p) : ℤ) * X ^ (p.1.1 + p.1.2) * R := fun p => by
      simp [φ, off_diag_param, inv_apply_2, ev, hR, w, Polynomial.map_sum]
    rw [map_sum, hE, hO, ev, ev, sum_mul_sum, ← sum_product', sum_mul, sum_product]
    refine sum_congr rfl fun p _ => ?_
    have s := congrArg (fun n : ℕ => (C (n : ℤ) : ℤ[X])) (ha p)
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, map_add, map_pow, map_mul] at s
    simp only [map_pow, this, Fin.sum_univ_four, w, Sum.elim_inr, Matrix.cons_val]
    linear_combination (X ^ (2 * p.1) * X ^ (2 * p.2) * R ^ 2) * s
  rw [← Matrix.map_mul, iterated_tower_bounds, diagonal_map (map_zero _), diagonal_map (map_zero _), unit_shift_lemma,
    show E * O * R ^ 2 = (E - X * O) * (O * R ^ 2) + (O * R - C (q 0 : ℤ)) * (X * (O * R + C (q 0 : ℤ))) + q 0 ^ 2 • X by
      simp only [map_natCast, nsmul_eq_mul, Nat.cast_pow]; ring,
    map_add, map_add, map_mul, matrix_right_inverse, map_mul _ (_ - _), matrix_left_inverse, zero_mul, zero_mul, zero_add, zero_add, map_nsmul, aeval_X]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.spectral_four_square
