import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.iterated_derivative_eval
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.polynomial_degree_bounds_6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.polynomial_height_bounds

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

def sum_of_coefficients (P : Polynomial sc_extended_class) : ℕ := ∑ i ∈ P.support, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i)

theorem height_of_zero_mvpolynomial : mv_polynomial_l1_norm_height_bounds_and_derivations (0 : sc_extended_class) = 0 := by simp [mv_polynomial_l1_norm_height_bounds_and_derivations]

theorem polynomial_valuation_eq_finset_sum (P : Polynomial sc_extended_class) (S : Finset ℕ) (h : P.support ⊆ S) :
    sum_of_coefficients P = ∑ i ∈ S, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i) := by
  unfold sum_of_coefficients
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, height_of_zero_mvpolynomial]

theorem valuation_add_le_polynomial_height_bounds_7 (a b : sc_extended_class) : mv_polynomial_l1_norm_height_bounds_and_derivations (a + b) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations a + mv_polynomial_l1_norm_height_bounds_and_derivations b := by
  have := (sum_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem valuation_mul_le_polynomial_height_bounds_7 (a b : sc_extended_class) : mv_polynomial_l1_norm_height_bounds_and_derivations (a * b) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations a * mv_polynomial_l1_norm_height_bounds_and_derivations b := (product_bound_coeff_and_degree_height_bounds_and_derivations_3 _ a b).1

theorem poly_valuation_add_le (P Q : Polynomial sc_extended_class) : sum_of_coefficients (P + Q) ≤ sum_of_coefficients P + sum_of_coefficients Q := by
  classical
  rw [polynomial_valuation_eq_finset_sum (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    polynomial_valuation_eq_finset_sum P (P.support ∪ Q.support) Finset.subset_union_left,
    polynomial_valuation_eq_finset_sum Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact valuation_add_le_polynomial_height_bounds_7 _ _

theorem poly_valuation_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial sc_extended_class) :
    sum_of_coefficients (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_of_coefficients (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_of_coefficients]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (poly_valuation_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem poly_valuation_monomial_le (n : ℕ) (a : sc_extended_class) : sum_of_coefficients (Polynomial.monomial n a) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations a := by
  classical
  rw [polynomial_valuation_eq_finset_sum _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem poly_valuation_mul_le (P Q : Polynomial sc_extended_class) : sum_of_coefficients (P * Q) ≤ sum_of_coefficients P * sum_of_coefficients Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, sum_of_coefficients (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        poly_valuation_finset_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i) * mv_polynomial_l1_norm_height_bounds_and_derivations (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (poly_valuation_finset_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
            (poly_valuation_monomial_le _ _).trans (valuation_mul_le_polynomial_height_bounds_7 _ _))
    _ = sum_of_coefficients P * sum_of_coefficients Q := by rw [sum_of_coefficients, sum_of_coefficients, Finset.sum_mul_sum]

theorem valuation_one_polynomial_height_bounds_7 : mv_polynomial_l1_norm_height_bounds_and_derivations (1 : sc_extended_class) = 1 := by simp [mv_polynomial_l1_norm_height_bounds_and_derivations]

theorem poly_valuation_C_le (a : sc_extended_class) : sum_of_coefficients (Polynomial.C a) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations a := by
  rw [← Polynomial.monomial_zero_left]; exact poly_valuation_monomial_le _ _

theorem poly_valuation_X_le_one : sum_of_coefficients (Polynomial.X : Polynomial sc_extended_class) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (poly_valuation_monomial_le _ _).trans valuation_one_polynomial_height_bounds_7.le

theorem poly_valuation_pow_le (P : Polynomial sc_extended_class) (i : ℕ) : sum_of_coefficients (P ^ i) ≤ sum_of_coefficients P ^ i := by
  induction i with
  | zero => simpa using (poly_valuation_C_le 1).trans valuation_one_polynomial_height_bounds_7.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (poly_valuation_mul_le _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem poly_valuation_map_le (f : sc_extended_class →+* sc_extended_class) (P : Polynomial sc_extended_class) (d Mf : ℕ)
    (hf : ∀ a : sc_extended_class, a.totalDegree ≤ d → mv_polynomial_l1_norm_height_bounds_and_derivations (f a) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : sum_of_coefficients (P.map f) ≤ sum_of_coefficients P * Mf := by
  rw [polynomial_valuation_eq_finset_sum _ P.support (Polynomial.support_map_subset f P), sum_of_coefficients, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def boolean_formula (P : Polynomial sc_extended_class) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem coeff_degree_bound_mono {P : Polynomial sc_extended_class} {a b a' b' : ℕ} (h : boolean_formula P a b) (ha : a ≤ a') (hb : b ≤ b') :
    boolean_formula P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem coeff_degree_bound_add {P Q : Polynomial sc_extended_class} {a b : ℕ} (hP : boolean_formula P a b) (hQ : boolean_formula Q a b) : boolean_formula (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem pred_base_case_zero (a b : ℕ) : boolean_formula 0 a b := fun n => by simp

theorem pred_sum_of_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial sc_extended_class) {a b : ℕ}
    (h : ∀ i ∈ s, boolean_formula (f i) a b) : boolean_formula (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pred_base_case_zero a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact coeff_degree_bound_add (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pred_mul_adds_first_param {P Q : Polynomial sc_extended_class} {a a' b : ℕ} (hP : boolean_formula P a b) (hQ : boolean_formula Q a' b) :
    boolean_formula (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem pred_const_of_degree_le (p : sc_extended_class) (a b : ℕ) (h : p.totalDegree ≤ a) : boolean_formula (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem pred_const_xpow_of_degree_le (p : sc_extended_class) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    boolean_formula (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem pred_X_polynomial_height_bounds_7 (b : ℕ) : boolean_formula (Polynomial.X : Polynomial sc_extended_class) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem pred_one_polynomial_height_bounds_7 (a b : ℕ) : boolean_formula (1 : Polynomial sc_extended_class) a b := by
  simpa using pred_const_of_degree_le 1 a b (by simp)

theorem pred_pow_scales_first_param {P : Polynomial sc_extended_class} {a b : ℕ} (h : boolean_formula P a b) (i : ℕ) : boolean_formula (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using pred_one_polynomial_height_bounds_7 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact pred_mul_adds_first_param ih h

theorem pred_vanishing_shifts_params {P : Polynomial sc_extended_class} {a b : ℕ} (h : boolean_formula P a b) (h0 : P.coeff 0 = 0) :
    boolean_formula P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem pred_map_ring_hom (f : sc_extended_class →+* sc_extended_class) {P : Polynomial sc_extended_class} {a b : ℕ}
    (hf : ∀ p : sc_extended_class, (f p).totalDegree ≤ p.totalDegree) (h : boolean_formula P a b) : boolean_formula (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem norm_C_le_nat_abs (a : ℤ) : mv_polynomial_l1_norm_height_bounds_and_derivations (C a : sc_extended_class) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, mv_polynomial_l1_norm_height_bounds_and_derivations]
  · rw [MvPolynomial.C_apply, mv_polynomial_l1_norm_height_bounds_and_derivations, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem X_eq_one (i : Fin 10) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : sc_extended_class) = 1 := by
  classical
  simp [mv_polynomial_l1_norm_height_bounds_and_derivations, MvPolynomial.support_X]

theorem norm_and_degree_of_embedding (b : Y) : (bind_substitution b).totalDegree ≤ b.totalDegree ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (bind_substitution b) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations b := by
  have h := bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 5) (Fin 10) b first_half_variable
  refine ⟨h.2 fun i => by simp [first_half_variable], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [first_half_variable, X_eq_one]
  simpa [bind_substitution] using this

theorem iterated_derivative_degree_norm_bound (j : ℕ) (i : Fin 5) : (bind_substitution ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    mv_polynomial_l1_norm_height_bounds_and_derivations (bind_substitution ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := degree_and_height_bound j i
  have h2 := norm_and_degree_of_embedding ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem total_degree_C_mul_le (n : ℕ) (p : sc_extended_class) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem pred_bound (μ T c : ℕ) : boolean_formula (interpolation_polynomial_valuation_height_main μ T c) (2 * μ + 3) 2 := by
  unfold interpolation_polynomial_valuation_height_main
  refine coeff_degree_bound_add (pred_const_of_degree_le _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (pred_sum_of_finset _ _ fun i _ => pred_sum_of_finset _ _ fun j hj => ?_)
  refine pred_const_xpow_of_degree_le _ _ _ _ ((total_degree_C_mul_le _ _).trans ((iterated_derivative_degree_norm_bound j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem poly_x_times_f_is (μ T c : ℕ) : boolean_formula (interpolation_polynomial_valuation_height_main μ T c) (2 * T) 0 := by
  unfold interpolation_polynomial_valuation_height_main
  refine coeff_degree_bound_add (pred_const_of_degree_le _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (pred_sum_of_finset _ _ fun i _ => pred_sum_of_finset _ _ fun j hj => ?_)
  refine pred_const_xpow_of_degree_le _ _ _ _ ((total_degree_C_mul_le _ _).trans ((iterated_derivative_degree_norm_bound j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem norm_monomial_le_coeff_norm (p : sc_extended_class) (m : ℕ) : sum_of_coefficients (Polynomial.C p * Polynomial.X ^ m) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact poly_valuation_monomial_le _ _

theorem norm_f_upper_bound (μ T c : ℕ) :
    sum_of_coefficients (interpolation_polynomial_valuation_height_main μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold interpolation_polynomial_valuation_height_main
  set shift_le_out := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : mv_polynomial_l1_norm_height_bounds_and_derivations (C ((μ.factorial * T.factorial : ℕ) : ℤ) : sc_extended_class) ≤ shift_le_out := by
    refine (norm_C_le_nat_abs _).trans ?_
    simp only [Int.natAbs_natCast, shift_le_out]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have log_height_bound_2 : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      sum_of_coefficients (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        bind_substitution ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)))) * Polynomial.X ^ (j - μ - 1)) ≤ shift_le_out := by
    intro i j hj
    have h_j_not_mem_t : j < T := (Finset.mem_Ioo.1 hj).2
    refine (norm_monomial_le_coeff_norm _ _).trans ((valuation_mul_le_polynomial_height_bounds_7 _ _).trans ?_)
    refine Nat.mul_le_mul ((norm_C_le_nat_abs _).trans ?_) ((iterated_derivative_degree_norm_bound j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) h_j_not_mem_t.le
  refine (poly_valuation_add_le _ _).trans ?_
  refine (Nat.add_le_add ((poly_valuation_C_le _).trans hc0) ((poly_valuation_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (poly_valuation_finset_sum_le _ _).trans (Finset.sum_le_sum (log_height_bound_2 i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem total_degree_mul_const_le (p : sc_extended_class) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem norm_mul_const_right_le (p : sc_extended_class) (n : ℕ) : mv_polynomial_l1_norm_height_bounds_and_derivations (p * C ((n : ℕ) : ℤ)) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations p * n :=
  (valuation_mul_le_polynomial_height_bounds_7 _ _).trans (Nat.mul_le_mul le_rfl ((norm_C_le_nat_abs _).trans (by simp)))

theorem norm_mul_const_left_le (p : sc_extended_class) (n : ℕ) : mv_polynomial_l1_norm_height_bounds_and_derivations (C ((n : ℕ) : ℤ) * p) ≤ n * mv_polynomial_l1_norm_height_bounds_and_derivations p :=
  (valuation_mul_le_polynomial_height_bounds_7 _ _).trans (Nat.mul_le_mul ((norm_C_le_nat_abs _).trans (by simp)) le_rfl)

theorem constructed_poly_degree_bound_polynomial_height_bounds_7 (lam : Fin 10 → sc_extended_class) (μ T' c : ℕ) (N eigenvector_equation : Polynomial sc_extended_class) (α β' : sc_extended_class)
    (a1 b dα n_diagonal_twist diagonal_twist weight_condition_commute_frobenius : ℕ)
    (hX : boolean_formula (Polynomial.X * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ n_diagonal_twist) (hN : boolean_formula N diagonal_twist 0)
    (hP : ∀ n, (eigenvector_equation.coeff n).totalDegree ≤ weight_condition_commute_frobenius) :
    boolean_formula (auxiliary_polynomial_construction_valuation_height_main lam μ T' c N eigenvector_equation α β') (dα + diagonal_twist + (n_diagonal_twist + (weight_condition_commute_frobenius + eigenvector_equation.natDegree * a1))) b := by
  unfold auxiliary_polynomial_construction_valuation_height_main
  refine coeff_degree_bound_add (coeff_degree_bound_mono (a' := dα + diagonal_twist + (n_diagonal_twist + (weight_condition_commute_frobenius + eigenvector_equation.natDegree * a1)))
    (pred_mul_adds_first_param (pred_const_of_degree_le _ dα b ((total_degree_C_mul_le _ _).trans hα)) (coeff_degree_bound_mono hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (coeff_degree_bound_mono (a' := dα + diagonal_twist + (n_diagonal_twist + (weight_condition_commute_frobenius + eigenvector_equation.natDegree * a1)))
    (pred_mul_adds_first_param (pred_const_of_degree_le _ n_diagonal_twist b hβ) (pred_sum_of_finset (a := weight_condition_commute_frobenius + eigenvector_equation.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ eigenvector_equation.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact coeff_degree_bound_mono (pred_mul_adds_first_param (pred_const_of_degree_le _ weight_condition_commute_frobenius b ((total_degree_mul_const_le _ _).trans (hP _))) (pred_pow_scales_first_param hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem constructed_poly_norm_bound_polynomial_height_bounds_7 (lam : Fin 10 → sc_extended_class) (μ T' c : ℕ) (N eigenvector_equation : Polynomial sc_extended_class) (α β' : sc_extended_class) (P : ℕ)
    (hP1 : 1 ≤ P) (norm_map_le_x : sum_of_coefficients (Polynomial.X * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    sum_of_coefficients (auxiliary_polynomial_construction_valuation_height_main lam μ T' c N eigenvector_equation α β') ≤ (T' + μ).factorial ^ eigenvector_equation.natDegree * mv_polynomial_l1_norm_height_bounds_and_derivations α * sum_of_coefficients N +
      mv_polynomial_l1_norm_height_bounds_and_derivations β' * ((∑ n ∈ Finset.range (eigenvector_equation.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (eigenvector_equation.coeff n)) *
        (T' + μ).factorial ^ eigenvector_equation.natDegree * P ^ eigenvector_equation.natDegree) := by
  unfold auxiliary_polynomial_construction_valuation_height_main
  set k := eigenvector_equation.natDegree
  set divisibility_data := (T' + μ).factorial
  refine (poly_valuation_add_le _ _).trans (Nat.add_le_add ((poly_valuation_mul_le _ _).trans (Nat.mul_le_mul
    ((poly_valuation_C_le _).trans ((valuation_mul_le_polynomial_height_bounds_7 _ _).trans (Nat.mul_le_mul ((norm_C_le_nat_abs _).trans (by simp)) le_rfl)))
    le_rfl)) ((poly_valuation_mul_le _ _).trans (Nat.mul_le_mul (poly_valuation_C_le _) ?_)))
  refine (poly_valuation_finset_sum_le _ _).trans ?_
  have h_support_finite_4 : ∀ i ∈ Finset.range (k + 1), divisibility_data ^ (k - i) ≤ divisibility_data ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (eigenvector_equation.coeff (k - i)) * divisibility_data ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (poly_valuation_mul_le _ _).trans (Nat.mul_le_mul ((poly_valuation_C_le _).trans ((norm_mul_const_right_le _ _).trans
            (Nat.mul_le_mul le_rfl (h_support_finite_4 i hi)))) ((poly_valuation_pow_le _ _).trans ?_))
          exact (Nat.pow_le_pow_left norm_map_le_x i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => mv_polynomial_l1_norm_height_bounds_and_derivations (eigenvector_equation.coeff n)) (k + 1)

theorem norm_map_bind_mul_X_le (lam : Fin 10 → sc_extended_class) (M : ℕ) (hM : 1 ≤ M) (is_homogeneous_2 : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ M)
    (μ T c : ℕ) :
    sum_of_coefficients (Polynomial.X * (interpolation_polynomial_valuation_height_main μ T c).map (bind₁ lam)) ≤ sum_of_coefficients (interpolation_polynomial_valuation_height_main μ T c) * M ^ (2 * T) := by
  refine (poly_valuation_mul_le _ _).trans ?_
  refine (Nat.mul_le_mul poly_valuation_X_le_one le_rfl).trans ?_
  rw [one_mul]
  refine poly_valuation_map_le _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using poly_x_times_f_is μ T c n)
  refine ((bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (Fin 10) a lam).1 M hM is_homogeneous_2).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end elliptic_torsion_conjecture.X.polynomial_height_bounds
