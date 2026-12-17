module
public import Proofs.resultant_separation_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Polynomial bounded_height_framework_2.V.primcodable_structure

private structure bounded_size_structure (R : Type) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  degree_bound_neg_number_field_approximation_and_witt_vectors : ∀ a, size (-a) = size a
  sum_relation_from_log_condition : ∀ a b, size (a + b) ≤ size a + size b
  degree_bound_mul_number_field_approximation_and_witt_vectors : ∀ a b, size (a * b) ≤ size a * size b
  size_one : size 1 ≤ 1

variable {R : Type} [CommRing R]

private lemma bounded_size_structure.bounded_size_sub_le (N : bounded_size_structure R) (a b : R) : N.size (a - b) ≤ N.size a + N.size b
    := by
  rw [sub_eq_add_neg, ← N.degree_bound_neg_number_field_approximation_and_witt_vectors b]; exact N.sum_relation_from_log_condition _ _

private lemma bounded_size_structure.perturbed_sum_growth_bound (N : bounded_size_structure R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.sum_relation_from_log_condition _ _).trans (Nat.add_le_add_left ih _)

private lemma bounded_size_structure.bounded_size_finset_prod_le (N : bounded_size_structure R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.size_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (N.degree_bound_mul_number_field_approximation_and_witt_vectors _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma bounded_size_structure.bounded_size_units_smul (N : bounded_size_structure R) (u : ℤˣ) (x : R) : N.size (u • x) =
    N.size x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, N.degree_bound_neg_number_field_approximation_and_witt_vectors]

private def int_nat_abs_bounded_size : bounded_size_structure ℤ where
  size := Int.natAbs
  size_zero := rfl
  degree_bound_neg_number_field_approximation_and_witt_vectors := Int.natAbs_neg
  sum_relation_from_log_condition := Int.natAbs_add_le
  degree_bound_mul_number_field_approximation_and_witt_vectors a b := (Int.natAbs_mul a b).le
  size_one := le_rfl

private def mv_polynomial_weighted_size {σ : Type} (N : R → ℕ) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) : ℕ :=
  ∑ a ∈ P.support, N (P.coeff a) * w a

variable {σ : Type}

private lemma mv_polynomial_weighted_size_support_subset (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) {P : MvPolynomial σ
    R} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mv_polynomial_weighted_size N.size w P = ∑ a ∈ s, N.size (P.coeff a) * w a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]

private lemma coeff_size_weight_le_total_weight (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) (a
    : σ →₀ ℕ) :
    N.size (P.coeff a) * w a ≤ mv_polynomial_weighted_size N.size w P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => N.size (P.coeff a) * w a)
      (fun _ _ => Nat.zero_le _) ha
  · rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma weight_le_total_weight_on_support (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (hN : ∀ r : R, r ≠ 0 → 1
    ≤ N.size r) {P : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ P.support) : w a ≤ mv_polynomial_weighted_size N.size w P :=
  calc w a ≤ N.size (P.coeff a) * w a := Nat.le_mul_of_pos_left _ (hN _ (by simpa using ha))
    _ ≤ _ := coeff_size_weight_le_total_weight N w P a

private lemma total_weight_add_le (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (P Q : MvPolynomial σ R) :
    mv_polynomial_weighted_size N.size w (P + Q) ≤ mv_polynomial_weighted_size N.size w P + mv_polynomial_weighted_size N.size w Q := by
  classical
  rw [mv_polynomial_weighted_size_support_subset N w (MvPolynomial.support_add (p := P) (q := Q)),
    mv_polynomial_weighted_size_support_subset N w (Finset.subset_union_left : P.support ⊆ P.support ∪ Q.support),
    mv_polynomial_weighted_size_support_subset N w (Finset.subset_union_right : Q.support ⊆ P.support ∪ Q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.sum_relation_from_log_condition (P.coeff a) (Q.coeff a))

private lemma total_weight_neg_eq (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) :
    mv_polynomial_weighted_size N.size w (-P) = mv_polynomial_weighted_size N.size w P := by
  simp [mv_polynomial_weighted_size, N.degree_bound_neg_number_field_approximation_and_witt_vectors]

private lemma total_weight_monomial_le (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (a : σ →₀ ℕ) (r : R) :
    mv_polynomial_weighted_size N.size w (MvPolynomial.monomial a r) ≤ N.size r * w a := by
  classical
  rw [mv_polynomial_weighted_size_support_subset N w MvPolynomial.support_monomial_subset]
  simp

private lemma total_weight_finset_sum_le (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) {ι : Type} (s : Finset ι) (f :
    ι → MvPolynomial σ R) :
    mv_polynomial_weighted_size N.size w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_weighted_size N.size w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_weighted_size]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (total_weight_add_le N w _ _).trans (Nat.add_le_add_left ih _)

private lemma total_weight_mul_le (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) ≤ w a *
    w b) (P Q : MvPolynomial σ R) :
    mv_polynomial_weighted_size N.size w (P * Q) ≤ mv_polynomial_weighted_size N.size w P * mv_polynomial_weighted_size N.size w Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have e : mv_polynomial_weighted_size N.size w P * mv_polynomial_weighted_size N.size w Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      (N.size (P.coeff a) * w a) * (N.size (Q.coeff b) * w b) := by
    rw [mv_polynomial_weighted_size, mv_polynomial_weighted_size, Finset.sum_mul_sum]
  rw [h, e]
  refine (total_weight_finset_sum_le N w _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (total_weight_finset_sum_le N w _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (total_weight_monomial_le N w _ _).trans ?_
  calc N.size (P.coeff a * Q.coeff b) * w (a + b)
      ≤ (N.size (P.coeff a) * N.size (Q.coeff b)) * (w a * w b) :=
        Nat.mul_le_mul (N.degree_bound_mul_number_field_approximation_and_witt_vectors _ _) (hw _ _)
    _ = _ := by ring

private lemma total_weight_C_le (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (r : R) : mv_polynomial_weighted_size N.size w
    (MvPolynomial.C r) ≤ N.size r * w 0 := by
  rw [MvPolynomial.C_apply]; exact total_weight_monomial_le N w 0 r

private def bounded_size_structure.lift (N : bounded_size_structure R) (w : (σ →₀ ℕ) → ℕ) (kronecker_delta_index : w 0 ≤ 1) (hw : ∀ a b, w (a +
    b) ≤ w a * w b) :
    bounded_size_structure (MvPolynomial σ R) where
  size := mv_polynomial_weighted_size N.size w
  size_zero := by simp [mv_polynomial_weighted_size]
  degree_bound_neg_number_field_approximation_and_witt_vectors := total_weight_neg_eq N w
  sum_relation_from_log_condition := total_weight_add_le N w
  degree_bound_mul_number_field_approximation_and_witt_vectors := total_weight_mul_le N w hw
  size_one := by
    rw [← MvPolynomial.C_1]
    exact (total_weight_C_le N w 1).trans (by simpa using Nat.mul_le_mul N.size_one kronecker_delta_index)

private def degree_power_weight (t : ℕ) (a : σ →₀ ℕ) : ℕ := t ^ (a.sum fun _ e => e)

private lemma degree_power_weight_zero_le_one (t : ℕ) : degree_power_weight t (0 : σ →₀ ℕ) ≤ 1 := by simp [degree_power_weight]

private lemma degree_power_weight_add_le_mul (t : ℕ) (a b : σ →₀ ℕ) :
    degree_power_weight t (a + b) ≤ degree_power_weight t a * degree_power_weight t b := by
  rw [degree_power_weight, degree_power_weight, degree_power_weight,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]

private def iterate_grow {γ : Type} (t : ℕ) : bounded_size_structure (MvPolynomial γ ℤ) :=
  int_nat_abs_bounded_size.lift (degree_power_weight t) (degree_power_weight_zero_le_one t) (degree_power_weight_add_le_mul t)

private lemma int_norm_nonzero_ge_one (r : ℤ) (hr : r ≠ 0) : 1 ≤ int_nat_abs_bounded_size.size r := Int.natAbs_pos.mpr hr

private lemma mv_polynomial_norm_nonzero_ge_one {γ : Type} (t : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : r ≠ 0) :
    1 ≤ (iterate_grow t).size r := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hr
  have h1 : 1 ≤ degree_power_weight t a := Nat.one_le_pow _ _ ht
  exact (weight_le_total_weight_on_support int_nat_abs_bounded_size (degree_power_weight t) int_norm_nonzero_ge_one
    (by simpa using ha : a ∈ r.support)).trans' h1

private lemma norm_bound_by_valuation {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : bounded_height_number_field_conditions b
    r) :
    (iterate_grow t).size r ≤ 2 ^ b * t ^ b := by
  change ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ (a.sum fun _ e => e) ≤ _
  calc _ ≤ ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ b := Finset.sum_le_sum fun a ha =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht ((MvPolynomial.le_totalDegree ha).trans
            hr.1))
    _ = (∑ a ∈ r.support, (r.coeff a).natAbs) * t ^ b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hr.2

private lemma hasse_deriv_size_le_degree {γ : Type} (t m : ℕ) : (iterate_grow t).size (m : MvPolynomial γ ℤ) ≤ m := by
  have e : (m : MvPolynomial γ ℤ) = MvPolynomial.C (m : ℤ) := (map_natCast _ m).symm
  rw [e]
  exact (total_weight_C_le int_nat_abs_bounded_size (degree_power_weight t) _).trans (by simp [int_nat_abs_bounded_size, degree_power_weight])

private lemma hasse_deriv_coeff_size_bound_height_bound_roth_theorem_2 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (g : Polynomial (MvPolynomial γ ℤ))
    (hg : bounded_univariate_poly_of_mv b g) (m k : ℕ) : (iterate_grow t).size ((hasseDeriv m g).coeff k) ≤ 4 ^ b * t ^ b
        := by
  rw [hasseDeriv_coeff]
  by_cases hk : k + m ≤ b
  · refine ((iterate_grow t).degree_bound_mul_number_field_approximation_and_witt_vectors _ _).trans ?_
    have h1 : (iterate_grow t).size (((k + m).choose m : ℕ) : MvPolynomial γ ℤ) ≤ 2 ^ b :=
      (hasse_deriv_size_le_degree t _).trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by
          norm_num) hk))
    calc _ ≤ 2 ^ b * (2 ^ b * t ^ b) := Nat.mul_le_mul h1 (norm_bound_by_valuation t b ht _ (hg.2 _))
      _ = 4 ^ b * t ^ b := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega), mul_zero, (iterate_grow t).size_zero]
    exact Nat.zero_le _


private lemma bounded_size_structure.norm_pow_le_pow_height_bound_roth_theorem (N : bounded_size_structure R) (a : R) (k : ℕ) :
    N.size (a ^ k) ≤ N.size a ^ k := by
  induction k with
  | zero => simpa using N.size_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.degree_bound_mul_number_field_approximation_and_witt_vectors _ _).trans (Nat.mul_le_mul_right _ ih)

private def weighted_poly_size (N : R → ℕ) (s : ℕ) (p : R[X]) : ℕ := ∑ k ∈ p.support, N (p.coeff k) * s ^ k

private lemma weighted_poly_size_support_subset (N : bounded_size_structure R) (s : ℕ) {p : R[X]} {t : Finset ℕ}
    (h : p.support ⊆ t) : weighted_poly_size N.size s p = ∑ k ∈ t, N.size (p.coeff k) * s ^ k := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]

private lemma weighted_poly_coeff_term_le_total (N : bounded_size_structure R) (s : ℕ) (p : R[X]) (k : ℕ) :
    N.size (p.coeff k) * s ^ k ≤ weighted_poly_size N.size s p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => N.size (p.coeff k) * s ^ k)
      (fun _ _ => Nat.zero_le _) hk
  · rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma weighted_poly_size_add_le (N : bounded_size_structure R) (s : ℕ) (p q : R[X]) :
    weighted_poly_size N.size s (p + q) ≤ weighted_poly_size N.size s p + weighted_poly_size N.size s q := by
  classical
  rw [weighted_poly_size_support_subset N s (Polynomial.support_add (p := p) (q := q)),
    weighted_poly_size_support_subset N s (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    weighted_poly_size_support_subset N s (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.sum_relation_from_log_condition (p.coeff k) (q.coeff k))

private lemma weighted_poly_size_neg (N : bounded_size_structure R) (s : ℕ) (p : R[X]) :
    weighted_poly_size N.size s (-p) = weighted_poly_size N.size s p := by
  simp [weighted_poly_size, N.degree_bound_neg_number_field_approximation_and_witt_vectors]

private lemma weighted_poly_size_monomial (N : bounded_size_structure R) (s k : ℕ) (r : R) :
    weighted_poly_size N.size s (monomial k r) ≤ N.size r * s ^ k := by
  classical
  rw [weighted_poly_size_support_subset N s (Polynomial.support_monomial_subset k r)]
  simp

private lemma weighted_poly_size_finset_sum_le (N : bounded_size_structure R) (s : ℕ) {ι : Type} (u : Finset ι) (f : ι → R[X]) :
    weighted_poly_size N.size s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, weighted_poly_size N.size s (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [weighted_poly_size]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weighted_poly_size_add_le N s _ _).trans (Nat.add_le_add_left ih _)

private lemma weighted_poly_size_mul_le (N : bounded_size_structure R) (s : ℕ) (p q : R[X]) :
    weighted_poly_size N.size s (p * q) ≤ weighted_poly_size N.size s p * weighted_poly_size N.size s q := by
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : weighted_poly_size N.size s p * weighted_poly_size N.size s q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (N.size (p.coeff i) * s ^ i) * (N.size (q.coeff j) * s ^ j) := by
    rw [weighted_poly_size, weighted_poly_size, Finset.sum_mul_sum]
  rw [h, e]
  refine (weighted_poly_size_finset_sum_le N s _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (weighted_poly_size_finset_sum_le N s _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (weighted_poly_size_monomial N s _ _).trans ?_
  calc N.size (p.coeff i * q.coeff j) * s ^ (i + j)
      ≤ (N.size (p.coeff i) * N.size (q.coeff j)) * (s ^ i * s ^ j) :=
        Nat.mul_le_mul (N.degree_bound_mul_number_field_approximation_and_witt_vectors _ _) (pow_add s i j).le
    _ = _ := by ring

private def bounded_size_structure.norm_polynomial_instance (N : bounded_size_structure R) (s : ℕ) : bounded_size_structure R[X] where
  size := weighted_poly_size N.size s
  size_zero := by simp [weighted_poly_size]
  degree_bound_neg_number_field_approximation_and_witt_vectors := weighted_poly_size_neg N s
  sum_relation_from_log_condition := weighted_poly_size_add_le N s
  degree_bound_mul_number_field_approximation_and_witt_vectors := weighted_poly_size_mul_le N s
  size_one := by
    rw [← monomial_zero_one]
    exact (weighted_poly_size_monomial N s 0 1).trans (by simpa using N.size_one)

private lemma norm_C_le (N : bounded_size_structure R) (s : ℕ) (r : R) :
    (N.norm_polynomial_instance s).size (C r) ≤ N.size r := by
  rw [← monomial_zero_left]
  exact (weighted_poly_size_monomial N s 0 r).trans (by simp)

private lemma norm_X_le (N : bounded_size_structure R) (s : ℕ) : (N.norm_polynomial_instance s).size (X : R[X]) ≤ s := by
  rw [← monomial_one_one_eq_X]
  exact (weighted_poly_size_monomial N s 1 1).trans (by simpa using Nat.mul_le_mul_right s N.size_one)

private lemma resultant_size_bound_height_bound_roth_theorem {A : Type} [CommRing A] (S : bounded_size_structure A) (f g : A[X]) (m n algebraic_dependence_decomposition abelian_module_periodicity_structure : ℕ)
    (hf : ∀ k, S.size (f.coeff k) ≤ algebraic_dependence_decomposition) (hg : ∀ k, S.size (g.coeff k) ≤ abelian_module_periodicity_structure) :
    S.size (resultant f g m n) ≤ (m + n).factorial * (abelian_module_periodicity_structure ^ m * algebraic_dependence_decomposition ^ n) := by
  have log_height_bound_2 : ∀ p : Equiv.Perm (Fin (m + n)),
      S.size (Equiv.Perm.sign p • ∏ i, sylvester f g m n (p i) i) ≤ abelian_module_periodicity_structure ^ m * algebraic_dependence_decomposition ^ n := by
    intro p
    rw [S.bounded_size_units_smul]
    refine (S.bounded_size_finset_prod_le _ _).trans ?_
    rw [Fin.prod_univ_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc _ ≤ ∏ _i : Fin m, abelian_module_periodicity_structure := Finset.prod_le_prod fun i _ => ?_
        _ = abelian_module_periodicity_structure ^ m := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [S.size_zero]; exact Nat.zero_le _
    · calc _ ≤ ∏ _i : Fin n, algebraic_dependence_decomposition := Finset.prod_le_prod fun i _ => ?_
        _ = algebraic_dependence_decomposition ^ n := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [S.size_zero]; exact Nat.zero_le _
  rw [resultant, Matrix.det_apply]
  refine (S.perturbed_sum_growth_bound _ _).trans ?_
  calc _ ≤ ∑ _p : Equiv.Perm (Fin (m + n)), abelian_module_periodicity_structure ^ m * algebraic_dependence_decomposition ^ n := Finset.sum_le_sum fun p _ => log_height_bound_2 p
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]

private lemma hasse_deriv_product_nat_degree {A : Type} [CommRing A] {n : ℕ} (g : A[X])
    (e : Fin n → ℕ) (hg : g.natDegree ≤ n) :
    (∏ m : Fin n, hasseDeriv m g ^ e m).natDegree ≤ n * ∑ m, e m := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => natDegree_pow_le.trans ?_
  calc e m * (hasseDeriv m g).natDegree ≤ e m * n :=
        Nat.mul_le_mul_left _ ((natDegree_hasseDeriv_le _ _).trans (by omega))
    _ = n * e m := mul_comm _ _

private lemma witt_vector_product_formula {Ω : Type} [Field Ω] {n : ℕ} (b : ℕ) (a : Ω) (x : Fin n → Ω)
    (e : Fin n → ℕ) (hb : n * ∑ m, e m ≤ b) : resultant_hasse_derivative_product b (monic_polynomial_from_roots a x) e =
      C (a ^ b) * ∏ i, (1 - X * C (∏ m : Fin n, hasse_derivative_evaluation a x m i ^ e m)) := by
  have total_coeff_degree : (monic_polynomial_from_roots a x).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hn : (1 - C X * (∏ m : Fin n, hasseDeriv m (monic_polynomial_from_roots a x) ^ e m).map
      (C : Ω →+* Polynomial Ω)).natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact (hasse_deriv_product_nat_degree _ e total_coeff_degree).trans hb
  unfold resultant_hasse_derivative_product
  set h := (1 - C X * (∏ m : Fin n, hasseDeriv m (monic_polynomial_from_roots a x) ^ e m).map
    (C : Ω →+* Polynomial Ω)) with hh
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (monic_polynomial_from_roots a x).map (C : Ω →+* Polynomial Ω) = C (C a) * ∏ i, (X - C (C (x i))) := by
    simp [monic_polynomial_from_roots, Polynomial.map_prod]
  have h_nat_degree_bound_3 : (∏ i : Fin n, (X - C (C (x i) : Polynomial Ω))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have H_product_rule := resultant_prod_left Finset.univ
    (fun i : Fin n => X - C (C (x i) : Polynomial Ω)) h b (by simp) hn
  rw [h_nat_degree_bound_3] at H_product_rule
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, resultant_C_mul_left, H_product_rule, C_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn, hh]
  simp [eval_prod, hasse_derivative_evaluation, Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma witt_poly_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) :
    resultant_hasse_derivative_product b (g.map φ) e = (resultant_hasse_derivative_product b g e).map φ := by
  rw [show (resultant_hasse_derivative_product b g e).map φ = mapRingHom φ (resultant_hasse_derivative_product b g e) from rfl]
  unfold resultant_hasse_derivative_product
  rw [← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C]
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_map, mapRingHom_comp_C,
      Polynomial.map_prod, Polynomial.map_pow, hasseDeriv_map]

private lemma hasse_deriv_coeff_size_bound_height_bound_roth_theorem_3 {γ : Type} {n b : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ) (he : ∑ m, e m ≤ b)
    (hg : bounded_univariate_poly_of_mv b g) (k : ℕ) :
    (iterate_grow t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) ≤
      ((b + 1) * (4 ^ b * t ^ b)) ^ b := by
  set T := (iterate_grow (γ := γ) t).norm_polynomial_instance 1
  have hA : 0 < (b + 1) * (4 ^ b * t ^ b) := by positivity
  have hD : ∀ m : ℕ, T.size (hasseDeriv m g) ≤ (b + 1) * (4 ^ b * t ^ b) := by
    intro m
    have hsub : (hasseDeriv m g).support ⊆ Finset.range (b + 1) :=
      supp_subset_range_natDegree_succ.trans (Finset.range_subset_range.mpr (by
        have := natDegree_hasseDeriv_le g m; have := hg.1; omega))
    change weighted_poly_size (iterate_grow t).size 1 (hasseDeriv m g) ≤ _
    rw [weighted_poly_size_support_subset (iterate_grow t) 1 hsub]
    calc _ ≤ ∑ _k ∈ Finset.range (b + 1), 4 ^ b * t ^ b := Finset.sum_le_sum fun k _ => by
          rw [one_pow, mul_one]; exact hasse_deriv_coeff_size_bound_height_bound_roth_theorem_2 t b ht g hg m k
      _ = _ := by simp
  calc _ = (iterate_grow t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) * 1 ^ k := by
        rw [one_pow, mul_one]
    _ ≤ T.size (∏ m : Fin n, hasseDeriv m g ^ e m) := weighted_poly_coeff_term_le_total (iterate_grow t) 1 _ k
    _ ≤ ∏ m : Fin n, T.size (hasseDeriv m g ^ e m) := T.bounded_size_finset_prod_le _ _
    _ ≤ ∏ m : Fin n, ((b + 1) * (4 ^ b * t ^ b)) ^ e m := Finset.prod_le_prod fun m _ =>
        (T.norm_pow_le_pow_height_bound_roth_theorem _ _).trans (Nat.pow_le_pow_left (hD m) _)
    _ = ((b + 1) * (4 ^ b * t ^ b)) ^ ∑ m, e m := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hA he

private lemma witt_poly_truncated_size_bound {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : bounded_univariate_poly_of_mv b g) (t s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) : ((iterate_grow t).norm_polynomial_instance s).size (resultant_hasse_derivative_product b g e) ≤
      (n + b).factorial *
        ((2 * s * ((b + 1) * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) := by
  set S := (iterate_grow (γ := γ) t).norm_polynomial_instance s
  set A := (b + 1) * (4 ^ b * t ^ b)
  have hA : 0 < A := by positivity
  unfold resultant_hasse_derivative_product
  refine resultant_size_bound_height_bound_roth_theorem S _ _ n b _ _ (fun k => ?_) (fun k => ?_)
  · rw [Polynomial.coeff_map]
    exact (norm_C_le (iterate_grow t) s _).trans (norm_bound_by_valuation t b ht _ (hg.2 k))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : S.size ((1 : Polynomial (Polynomial (MvPolynomial γ ℤ))).coeff k) ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact S.size_one
      · rw [S.size_zero]; exact Nat.zero_le _
    have h2 : S.size (X * C ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k)) ≤ s * A ^ b :=
      (S.degree_bound_mul_number_field_approximation_and_witt_vectors _ _).trans (Nat.mul_le_mul (norm_X_le (iterate_grow t) s)
        ((norm_C_le (iterate_grow t) s _).trans (hasse_deriv_coeff_size_bound_height_bound_roth_theorem_3 t ht g e he hg k)))
    have hX : 1 ≤ s * A ^ b := Nat.mul_le_mul hs (Nat.one_le_pow _ _ hA)
    calc _ ≤ 1 + s * A ^ b := (S.bounded_size_sub_le _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 2 * (s * A ^ b) := by omega
      _ = 2 * s * A ^ b := (mul_assoc _ _ _).symm

private lemma sin_pi_shifted_bound (n b : ℕ) (hn : n ≤ b) :
    (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) ≤ 2 ^ (9 * b ^ 3) := by
  have h1 : (n + b).factorial ≤ 2 ^ ((n + b) * (n + b)) :=
    calc (n + b).factorial ≤ (n + b) ^ (n + b) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (n + b)) ^ (n + b) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (pow_mul _ _ _).symm
  have h2 : (b + 1) * 4 ^ b ≤ 2 ^ (3 * b) :=
    calc (b + 1) * 4 ^ b ≤ 2 ^ b * 4 ^ b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (3 * b) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h3 : (2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b ≤ 2 ^ ((3 * b * b + 1) * n + b * b) :=
    calc _ ≤ (2 * (2 ^ (3 * b)) ^ b) ^ n * (2 ^ b) ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) _)
      _ = _ := by ring
  have h4 : (n + b) * (n + b) + ((3 * b * b + 1) * n + b * b) ≤ 9 * b ^ 3 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; have : n = 0 := by omega
      subst this; simp
    · have e1 : n * n ≤ b * b := Nat.mul_le_mul hn hn
      have e2 : n * b ≤ b * b := Nat.mul_le_mul_right _ hn
      have phi_preserves_sum_condition : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
      have bounded_rational_projection_from_linear_map : b * b ≤ b * b * b := Nat.le_mul_of_pos_right _ hb
      have bounded_height_and_index_main_implication : b ≤ b * b := Nat.le_mul_of_pos_right _ hb
      nlinarith
  calc _ ≤ 2 ^ ((n + b) * (n + b)) * 2 ^ ((3 * b * b + 1) * n + b * b) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((n + b) * (n + b) + ((3 * b * b + 1) * n + b * b)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (9 * b ^ 3) := Nat.pow_le_pow_right (by norm_num) h4

private lemma witt_poly_size_factorization (F c s t n b : ℕ) :
    F * ((2 * s * (c * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) =
      F * ((2 * (c * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) * (s ^ n * t ^ (b * b * n + b * b)) := by
  ring

private lemma witt_poly_nat_degree_le_n {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : bounded_univariate_poly_of_mv b g) :
    (resultant_hasse_derivative_product b g e).natDegree ≤ n := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hbound := witt_poly_truncated_size_bound g e he hg 1 (K + 1) le_rfl (by omega)
  rw [witt_poly_size_factorization, one_pow, mul_one] at hbound
  change _ ≤ K * (K + 1) ^ n at hbound
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra kernel_nonzero
  have hw : (K + 1) ^ k ≤ ((iterate_grow 1).norm_polynomial_instance (K + 1)).size (resultant_hasse_derivative_product b g e) :=
    calc (K + 1) ^ k ≤ (iterate_grow 1).size ((resultant_hasse_derivative_product b g e).coeff k) * (K + 1) ^ k :=
          Nat.le_mul_of_pos_left _ (mv_polynomial_norm_nonzero_ge_one 1 le_rfl _ kernel_nonzero)
      _ ≤ _ := weighted_poly_coeff_term_le_total (iterate_grow 1) (K + 1) _ k
  have h4 : (K + 1) ^ (n + 1) ≤ (K + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : K * (K + 1) ^ n < (K + 1) ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
  omega

private lemma witt_poly_coeff_has_bounded_denominator {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (hn : n ≤ b) (he : ∑ m, e m ≤ b) (hg : bounded_univariate_poly_of_mv b g) (k : ℕ) :
    bounded_height_number_field_conditions (9 * b ^ 3) ((resultant_hasse_derivative_product b g e).coeff k) := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hcoeff : ∀ t, 1 ≤ t → (iterate_grow t).size ((resultant_hasse_derivative_product b g e).coeff k) ≤
      K * t ^ (b * b * n + b * b) := by
    intro t ht
    have hbound := witt_poly_truncated_size_bound g e he hg t 1 ht le_rfl
    rw [witt_poly_size_factorization, one_pow, one_mul] at hbound
    change _ ≤ K * t ^ (b * b * n + b * b) at hbound
    have h := weighted_poly_coeff_term_le_total (iterate_grow t) 1 (resultant_hasse_derivative_product b g e) k
    rw [one_pow, mul_one] at h
    exact h.trans hbound
  refine ⟨?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have hw := weight_le_total_weight_on_support int_nat_abs_bounded_size (degree_power_weight (K + 1)) int_norm_nonzero_ge_one hβ
    have h3 : (K + 1) ^ (β.sum fun _ e => e) ≤ K * (K + 1) ^ (b * b * n + b * b) :=
      hw.trans (hcoeff (K + 1) (by omega))
    have reduction_coordinate_height_dichotomy : (β.sum fun _ e => e) ≤ b * b * n + b * b := by
      by_contra hlt
      have h4 : (K + 1) ^ (b * b * n + b * b + 1) ≤ (K + 1) ^ (β.sum fun _ e => e) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : K * (K + 1) ^ (b * b * n + b * b) < (K + 1) ^ (b * b * n + b * b + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
      omega
    have phi_preserves_sum_condition : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
    have bounded_rational_projection_from_linear_map : b * b ≤ b * b * b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · exact Nat.le_mul_of_pos_right _ hb
    exact reduction_coordinate_height_dichotomy.trans (by nlinarith)
  · have h := hcoeff 1 le_rfl
    have e2 : ∑ a ∈ ((resultant_hasse_derivative_product b g e).coeff k).support,
        (((resultant_hasse_derivative_product b g e).coeff k).coeff a).natAbs =
          (iterate_grow 1).size ((resultant_hasse_derivative_product b g e).coeff k) := by
      simp [iterate_grow, bounded_size_structure.lift, mv_polynomial_weighted_size, int_nat_abs_bounded_size, degree_power_weight]
    rw [e2]
    calc _ ≤ K * 1 ^ (b * b * n + b * b) := h
      _ = K := by rw [one_pow, mul_one]
      _ ≤ 2 ^ (9 * b ^ 3) := sin_pi_shifted_bound n b hn

theorem main_witt_vector_theorem_height_bound_roth_theorem : resultant_properties :=
  ⟨fun _ _ _ b a x e _ hb => witt_vector_product_formula b a x e hb,
    fun _ _ _ _ φ _ b g e => witt_poly_commutes_with_ring_hom φ b g e,
    fun _ _ _ g e hn he hg =>
      ⟨witt_poly_nat_degree_le_n g e he hg, witt_poly_coeff_has_bounded_denominator g e hn he hg⟩⟩

end bounded_height_framework_2.V.height_bound_roth_theorem
