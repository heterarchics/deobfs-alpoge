module

public import Proofs.algebraic_element_closure

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
open MvPolynomial

namespace algebraic_division_closure

def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (P + Q) support_add, nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors P Finset.subset_union_left,
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem sum_le_algebraic_independence_bounding {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

theorem nat_abs_sum_monomial_bound {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial m r) ≤ r.natAbs := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem height_mul_le_mul_height {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_algebraic_independence_bounding _ _).trans ?_
  rw [sum_abs_coeffs_bounded_complexity_framework, sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (sum_le_algebraic_independence_bounding _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact nat_abs_sum_monomial_bound _ _

theorem maxCoeff_pow_le {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : sum_abs_coeffs_bounded_complexity_framework (P ^ k) ≤ sum_abs_coeffs_bounded_complexity_framework P ^ k := by
  induction k with
  | zero =>
    have h := nat_abs_sum_monomial_bound (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (height_mul_le_mul_height _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_sum_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (rename f P) ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_algebraic_independence_bounding _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact nat_abs_sum_monomial_bound _ _

def twist_laurent_series {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem eval_polynomial_in_mv_correct {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (twist_laurent_series c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [twist_laurent_series, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem rename_some_eq_const {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem resultant_nonzero_for_monic {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : twist_laurent_series c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [twist_laurent_series, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    rename_some_eq_const, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem resultant_degree_bound_polynomial_l1_norm_submultiplicativity {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : bounded_height_number_field_structure s c) (hW : bounded_univariate_poly_of_mv s W) : bounded_height_number_field_structure ((s + 2) ^ 2) (twist_laurent_series c W) := by
  have hd := hW.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
    have h1 := (hW.2 k).1
    have h2 : (c ^ k).totalDegree ≤ k * s := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc.1)
    calc (rename some (W.coeff k * c ^ k) * X none ^ k).totalDegree
        ≤ (rename some (W.coeff k * c ^ k)).totalDegree + (X (none : Option τ) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (W.coeff k).totalDegree + (c ^ k).totalDegree + k := by
          rw [totalDegree_X_pow]
          exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (totalDegree_mul _ _)) _
      _ ≤ (s + 2) ^ 2 := by nlinarith
  · have log_height_bound : ∀ k ∈ Finset.range (W.natDegree + 1),
        sum_abs_coeffs_bounded_complexity_framework (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : sum_abs_coeffs_bounded_complexity_framework (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact nat_abs_sum_monomial_bound _ _
      calc sum_abs_coeffs_bounded_complexity_framework (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ sum_abs_coeffs_bounded_complexity_framework (W.coeff k) * sum_abs_coeffs_bounded_complexity_framework c ^ k * 1 :=
            (height_mul_le_mul_height _ _).trans (Nat.mul_le_mul ((coeff_sum_rename_le _ _).trans
              ((height_mul_le_mul_height _ _).trans (Nat.mul_le_mul_left _ (maxCoeff_pow_le _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (sum_le_algebraic_independence_bounding _ _).trans (Finset.sum_le_sum log_height_bound)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc sum_abs_coeffs_bounded_complexity_framework (twist_laurent_series c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end algebraic_division_closure

open algebraic_division_closure in
theorem main_resultant_theorem_bounded_complexity_framework : algebraic_division_closure := by
  intro τ K _ y s c W x hc h_smul_eq_2 hW h_bound_99 bounded_integral_power_and_root
  have hc0 : c ≠ 0 := fun h => h_smul_eq_2 (by rw [h, map_zero])
  exact ⟨twist_laurent_series c W, resultant_nonzero_for_monic hc0 hW, resultant_degree_bound_polynomial_l1_norm_submultiplicativity hc h_bound_99, by rw [eval_polynomial_in_mv_correct, bounded_integral_power_and_root]⟩

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
