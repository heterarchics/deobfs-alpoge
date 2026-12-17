module
public import Proofs.hensel_lift_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.One
namespace taylor_trailing_degree
open Polynomial

section exponential_twist_preservation
variable {A : Type*} [CommRing A]

theorem comp_const_mul_coeff (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k = p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def field_power_identity_valuation_point_uniqueness_field_identity (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem truncated_polynomial_coeff_formula (p : A[X]) (m c c' k : ℕ) : (field_power_identity_valuation_point_uniqueness_field_identity p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A)) else 0 := by
  simp only [field_power_identity_valuation_point_uniqueness_field_identity, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem truncated_polynomial_nat_degree_le_m (p : A[X]) (m c c' : ℕ) : (field_power_identity_valuation_point_uniqueness_field_identity p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [truncated_polynomial_coeff_formula, ite_eq_right (by omega)]

theorem is_monic_taylor_trailing_degree (p : A[X]) (m c c' : ℕ) : (field_power_identity_valuation_point_uniqueness_field_identity p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (truncated_polynomial_nat_degree_le_m p m c c') (by simp [truncated_polynomial_coeff_formula])

theorem comp_const_mul_X_eq (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c) (hp : p.natDegree ≤ m) :
    (field_power_identity_valuation_point_uniqueness_field_identity p m c c').comp (C ((c * c' : ℕ) : A) * X) = C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [comp_const_mul_coeff, truncated_polynomial_coeff_formula, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k = j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end exponential_twist_preservation

section Order
variable {K : Type*} [Field K]

def taylor_trailing_degree_at_root (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem taylor_trailing_degree_pos_at_root {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤ taylor_trailing_degree_at_root g z := by
  by_contra h
  have h0 : taylor_trailing_degree_at_root g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← taylor_trailing_degree_at_root, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem taylor_trailing_degree_le_natDegree (g : K[X]) (z : K) : taylor_trailing_degree_at_root g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem hasse_deriv_vanishes_at_root_taylor_trailing_degree (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (taylor_trailing_degree_at_root g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree (by have := taylor_trailing_degree_pos_at_root hg hz; unfold taylor_trailing_degree_at_root at this ⊢; omega)

theorem hasse_deriv_derivative_nonvanishing_at_root [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (derivative (hasseDeriv (taylor_trailing_degree_at_root g z - 1) g)).eval z ≠ 0 := by
  have h1 := taylor_trailing_degree_pos_at_root hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (taylor_trailing_degree_at_root g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (taylor_trailing_degree_at_root g z - 1) = taylor_trailing_degree_at_root g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 := fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section approximation_condition_weighted_triple_approximation
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
variable {σ : Type}

theorem content_mul_le_taylor_trailing_degree (n : ℤ) (P : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (MvPolynomial.C n * P) ≤ n.natAbs * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem content_bound_preserved_under_const_mul {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : MainHypothesis X b P) (hb : b ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : MainHypothesis X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (content_mul_le_taylor_trailing_degree n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem content_bound_one_taylor_trailing_degree {X B : ℕ} (hX : 1 ≤ X) : MainHypothesis X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [mv_polynomial_l1_norm_polynomial_l1_norm_height] using Nat.one_le_pow _ _ hX⟩

theorem zero_matrix_exponentially_small {X B : ℕ} : MainHypothesis X B (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]⟩

end approximation_condition_weighted_triple_approximation

section State
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a)

def eqn_mapped_to_univariate (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.pad_with_one).toRingHom

def order (i : Fin r) : ℕ := taylor_trailing_degree_at_root (eqn_mapped_to_univariate S i) (witt_vector_coefficient_evaluation S i)

def hasse_deriv_at_order (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) := hasseDeriv (order S i - 1) (S.eqn i)

def residual_degree (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def binomial_degree_order (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def product_of_other_values (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, binomial_degree_order S j

def total_product : ℕ := ∏ j, binomial_degree_order S j

def auxiliary_polynomial_construction_taylor_trailing_degree (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  field_power_identity_valuation_point_uniqueness_field_identity (hasse_deriv_at_order S i) (residual_degree S i) (binomial_degree_order S i) (product_of_other_values S i)

variable (i : Fin r)

theorem poly_nonzero_taylor_trailing_degree : eqn_mapped_to_univariate S i ≠ 0 :=
  ((S.monic_height_bound i).1.map _).ne_zero

theorem poly_has_root : (eqn_mapped_to_univariate S i).eval (witt_vector_coefficient_evaluation S i) = 0 := by
  rw [eqn_mapped_to_univariate, eval_map]; exact (S.monic_height_bound i).2.2

theorem order_at_least_one : 1 ≤ order S i := taylor_trailing_degree_pos_at_root (poly_nonzero_taylor_trailing_degree S i) (poly_has_root S i)

theorem order_bounded_by_degree : order S i ≤ (S.eqn i).natDegree :=
  (taylor_trailing_degree_le_natDegree _ _).trans ((S.monic_height_bound i).1.natDegree_map _).le

theorem exponent_at_least_one_taylor_trailing_degree : 1 ≤ residual_degree S i := by
  have := order_at_least_one S i; have := order_bounded_by_degree S i; unfold residual_degree; omega

theorem coeff_formula_taylor_trailing_degree (k : ℕ) : (hasse_deriv_at_order S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem coeff_at_exponent :
    (hasse_deriv_at_order S i).coeff (residual_degree S i) = (binomial_degree_order S i : MvPolynomial (Fin s) ℤ) := by
  have := order_at_least_one S i; have := order_bounded_by_degree S i
  rw [coeff_formula_taylor_trailing_degree, residual_degree, show (S.eqn i).natDegree - (order S i - 1) + (order S i - 1) =
    (S.eqn i).natDegree by omega, (S.monic_height_bound i).1.coeff_natDegree, mul_one, binomial_degree_order]

theorem nat_degree_bound_taylor_trailing_degree : (hasse_deriv_at_order S i).natDegree ≤ residual_degree S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := order_at_least_one S i
    rw [coeff_formula_taylor_trailing_degree, coeff_eq_zero_of_natDegree_lt (by unfold residual_degree at hk; omega), mul_zero]

theorem eval2_is_zero :
    (hasse_deriv_at_order S i).eval₂ (MvPolynomial.aeval S.pad_with_one).toRingHom (witt_vector_coefficient_evaluation S i) = 0 := by
  rw [← eval_map, hasse_deriv_at_order, ← hasseDeriv_map]
  exact hasse_deriv_vanishes_at_root_taylor_trailing_degree _ _ (poly_nonzero_taylor_trailing_degree S i) (poly_has_root S i)

theorem derivative_eval_nonzero_taylor_trailing_degree :
    (derivative (hasse_deriv_at_order S i)).eval₂ (MvPolynomial.aeval S.pad_with_one).toRingHom (witt_vector_coefficient_evaluation S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, hasse_deriv_at_order, ← hasseDeriv_map]
  exact hasse_deriv_derivative_nonvanishing_at_root _ _ (poly_nonzero_taylor_trailing_degree S i) (poly_has_root S i)

theorem value_positive : 0 < binomial_degree_order S i := Nat.choose_pos (by have := order_bounded_by_degree S i; omega)

theorem total_product_factors : total_product S = binomial_degree_order S i * product_of_other_values S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem complement_product_positive : 0 < product_of_other_values S i := Finset.prod_pos fun j _ => value_positive S j

end State

section Root
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (i : Fin r)

theorem positive_denominator : 0 < total_product S := Finset.prod_pos fun j _ => value_positive S j

theorem root_with_nonzero_derivative_taylor_trailing_degree :
    (auxiliary_polynomial_construction_taylor_trailing_degree S i).eval₂ (MvPolynomial.aeval S.pad_with_one).toRingHom ((total_product S : ℚ) * witt_vector_coefficient_evaluation S i) = 0 ∧
    (derivative (auxiliary_polynomial_construction_taylor_trailing_degree S i)).eval₂ (MvPolynomial.aeval S.pad_with_one).toRingHom
      ((total_product S : ℚ) * witt_vector_coefficient_evaluation S i) ≠ 0 := by
  have hc := comp_const_mul_X_eq (hasse_deriv_at_order S i) (c' := product_of_other_values S i) (exponent_at_least_one_taylor_trailing_degree S i)
    (coeff_at_exponent S i) (nat_degree_bound_taylor_trailing_degree S i)
  have hK : ((binomial_degree_order S i * product_of_other_values S i : ℕ) : ℚ) = total_product S := by rw [total_product_factors S i]
  have hN : ((binomial_degree_order S i ^ (residual_degree S i - 1) * product_of_other_values S i ^ residual_degree S i : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (value_positive S i).ne') (pow_ne_zero _ (complement_product_positive S i).ne'))
  unfold auxiliary_polynomial_construction_taylor_trailing_degree
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.pad_with_one).toRingHom (witt_vector_coefficient_evaluation S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, eval2_is_zero, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.pad_with_one).toRingHom (witt_vector_coefficient_evaluation S i) (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (derivative_eval_nonzero_taylor_trailing_degree S i) h.symm

end Root

section Bounds
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (i : Fin r)

theorem tower_power_bound_taylor_trailing_degree {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem coefficient_bound_by_X_pow_b (hX : 2 ≤ X) : binomial_degree_order S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.monic_height_bound i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem product_bound_by_X_pow_b_sq (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, binomial_degree_order S j ≤ (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => coefficient_bound_by_X_pow_b S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _) ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem coefficient_divisibility_condition (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    MainHypothesis X ((b + 2) ^ 3) ((auxiliary_polynomial_construction_taylor_trailing_degree S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have total_coeff_degree := (S.monic_height_bound i).2.1.1
  have ho := order_at_least_one S i
  have ho' := order_bounded_by_degree S i
  rw [auxiliary_polynomial_construction_taylor_trailing_degree, truncated_polynomial_coeff_formula]
  split_ifs with h1 h2
  · exact content_bound_one_taylor_trailing_degree hX1
  · have hk : k < residual_degree S i := lt_of_le_of_ne h1 h2
    unfold residual_degree at hk h1
    set e := binomial_degree_order S i ^ (residual_degree S i - 1 - k) * product_of_other_values S i ^ (residual_degree S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (hasse_deriv_at_order S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [coeff_formula_taylor_trailing_degree]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine content_bound_preserved_under_const_mul _ _ ((S.monic_height_bound i).2.1.2 _) ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (tower_power_bound_taylor_trailing_degree hX1)
    have h_witness_114 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have iterated_deriv_eq : residual_degree S i ≤ b := (Nat.sub_le _ _).trans total_coeff_degree
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (coefficient_bound_by_X_pow_b S i hX) _).trans (Nat.pow_le_pow_right h_witness_114 (by omega))
    · exact (Nat.pow_le_pow_left (product_bound_by_X_pow_b_sq S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ h_witness_114) (by omega))
  · exact zero_matrix_exponentially_small

end Bounds

end taylor_trailing_degree

open taylor_trailing_degree bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 in
theorem nonvanishing_derivative_extension_holds : taylor_trailing_degree := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have h_witness_114 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have frame_derivative_formula : ∀ i, (((S.scale * (total_product S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (total_product S : ℚ) * witt_vector_coefficient_evaluation S i := fun i => by
    simp only [witt_vector_coefficient_evaluation]; push_cast; ring
  let S' : galois_descent_data_galois_descent_heights X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j => (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * total_product S
      scale_nonzero_bound := ⟨mul_ne_zero S.scale_nonzero_bound.1 (Nat.cast_ne_zero.2 (positive_denominator S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.scale_nonzero_bound.2 (product_bound_by_X_pow_b_sq S hX hr _)).trans (le_trans ?_ (tower_power_bound_taylor_trailing_degree hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ h_witness_114))))
              h_witness_114⟩
      eqn := auxiliary_polynomial_construction_taylor_trailing_degree S
      monic_height_bound := fun i => ⟨is_monic_taylor_trailing_degree _ _ _ _,
        ⟨(truncated_polynomial_nat_degree_le_m _ _ _ _).trans ((Nat.sub_le _ _).trans ((S.monic_height_bound i).2.1.1.trans hB)),
          coefficient_divisibility_condition S i hX hr⟩, by rw [frame_derivative_formula]; exact (root_with_nonzero_derivative_taylor_trailing_degree S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (root_with_nonzero_derivative_taylor_trailing_degree S i).2
  rwa [← frame_derivative_formula] at this

end bounded_height_framework.One
