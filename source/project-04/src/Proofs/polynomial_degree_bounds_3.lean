import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.degree_height_bound
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G

namespace polynomial_degree_and_norm_bounds

open MvPolynomial

abbrev almost_finite_zeros : Type := MvPolynomial (Fin 5) ℤ

theorem D_eq_coeff (f : almost_finite_zeros) : elliptic_torsion_conjecture.D ℤ f = pderiv 0 f - (2 * elliptic_torsion_conjecture.x1_2 ℤ ^ 2 * (2 * elliptic_torsion_conjecture.x0_2 ℤ - 1)) * pderiv 1 f +
    elliptic_torsion_conjecture.x1_2 ℤ * ((elliptic_torsion_conjecture.x2 ℤ ^ 2 - elliptic_torsion_conjecture.x3 ℤ) * pderiv 2 f + (4 * (elliptic_torsion_conjecture.x2 ℤ * elliptic_torsion_conjecture.x3 ℤ - elliptic_torsion_conjecture.x4 ℤ)) * pderiv 3 f +
      (6 * (elliptic_torsion_conjecture.x2 ℤ * elliptic_torsion_conjecture.x4 ℤ - elliptic_torsion_conjecture.x3 ℤ ^ 2)) * pderiv 4 f) + elliptic_torsion_conjecture.discriminant_coeff ℤ * pderiv 2 f := by
  simp only [elliptic_torsion_conjecture.D, elliptic_torsion_conjecture.e, elliptic_torsion_conjecture.d_dx2, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem total_degree_add_le_polynomial_degree_and_norm_bounds {a b : almost_finite_zeros} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem total_degree_sub_le_polynomial_degree_and_norm_bounds {a b : almost_finite_zeros} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem total_degree_mul_le_polynomial_degree_and_norm_bounds {a b : almost_finite_zeros} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem total_degree_pow_le_polynomial_degree_and_norm_bounds {a : almost_finite_zeros} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem variable_total_degree_le_one_polynomial_degree_and_norm_bounds (i : Fin 5) : (X i : almost_finite_zeros).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem constant_total_degree_le_zero (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : almost_finite_zeros).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem one_total_degree_le_zero : (1 : almost_finite_zeros).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem partial_derivative_degree_drop_polynomial_degree_and_norm_bounds (i : Fin 5) (f : almost_finite_zeros) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases hmi : m i = 0
  · rw [hmi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have := le_totalDegree hm
    have hb : ((m - Finsupp.single i 1).sum fun _ => id) = ((m - Finsupp.single i 1).sum fun _ e => e) := rfl
    omega

theorem d_operator_degree_bound (f : almost_finite_zeros) : (elliptic_torsion_conjecture.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => partial_derivative_degree_drop_polynomial_degree_and_norm_bounds k f
    have key : (elliptic_torsion_conjecture.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [D_eq_coeff]
      refine total_degree_add_le_polynomial_degree_and_norm_bounds (total_degree_add_le_polynomial_degree_and_norm_bounds (total_degree_sub_le_polynomial_degree_and_norm_bounds ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (total_degree_mul_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (constant_total_degree_le_zero 2) (total_degree_pow_le_polynomial_degree_and_norm_bounds 2 (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 1)))
          (total_degree_sub_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (constant_total_degree_le_zero 2) (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 0)) (one_total_degree_le_zero.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (total_degree_mul_le_polynomial_degree_and_norm_bounds (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 1) (total_degree_add_le_polynomial_degree_and_norm_bounds (n := 2 + (f.totalDegree - 1)) (total_degree_add_le_polynomial_degree_and_norm_bounds ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (total_degree_mul_le_polynomial_degree_and_norm_bounds (total_degree_sub_le_polynomial_degree_and_norm_bounds (total_degree_pow_le_polynomial_degree_and_norm_bounds 2 (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 2)) ((variable_total_degree_le_one_polynomial_degree_and_norm_bounds 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (total_degree_mul_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (constant_total_degree_le_zero 4)
            (total_degree_sub_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 2) (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 3)) ((variable_total_degree_le_one_polynomial_degree_and_norm_bounds 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (total_degree_mul_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (constant_total_degree_le_zero 6)
            (total_degree_sub_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 2) (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 4)) (total_degree_pow_le_polynomial_degree_and_norm_bounds 2 (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 3)))) (hp 4)).trans (by omega)
      · exact (total_degree_mul_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (total_degree_mul_le_polynomial_degree_and_norm_bounds (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 1) (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 0)) (total_degree_sub_le_polynomial_degree_and_norm_bounds (variable_total_degree_le_one_polynomial_degree_and_norm_bounds 0)
          (one_total_degree_le_zero.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

theorem norm_of_X_eq_one (i : Fin 5) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : almost_finite_zeros) = 1 := by
  rw [X, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]
  rfl

theorem norm_neg_eq_norm_polynomial_degree_and_norm_bounds (f : almost_finite_zeros) : mv_polynomial_l1_norm_height_bounds_and_derivations (-f) = mv_polynomial_l1_norm_height_bounds_and_derivations f := by
  unfold mv_polynomial_l1_norm_height_bounds_and_derivations
  rw [support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_neg, Int.natAbs_neg]

theorem norm_sub_triangle_polynomial_degree_and_norm_bounds (f g : almost_finite_zeros) : mv_polynomial_l1_norm_height_bounds_and_derivations (f - g) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f + mv_polynomial_l1_norm_height_bounds_and_derivations g := by
  rw [sub_eq_add_neg, ← norm_neg_eq_norm_polynomial_degree_and_norm_bounds g]
  exact elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _

theorem norm_of_nat_eq_self (n : ℕ) [n.AtLeastTwo] : mv_polynomial_l1_norm_height_bounds_and_derivations (OfNat.ofNat n : almost_finite_zeros) = n := by
  rw [← map_ofNat C n, elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum]
  rfl

theorem norm_mul_le_mul_polynomial_degree_and_norm_bounds {a b : almost_finite_zeros} {p q : ℕ} (ha : mv_polynomial_l1_norm_height_bounds_and_derivations a ≤ p) (hb : mv_polynomial_l1_norm_height_bounds_and_derivations b ≤ q) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (a * b) ≤ p * q :=
  (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 a b).trans (Nat.mul_le_mul ha hb)

theorem norm_add_le_add_polynomial_degree_and_norm_bounds {a b : almost_finite_zeros} {p q : ℕ} (ha : mv_polynomial_l1_norm_height_bounds_and_derivations a ≤ p) (hb : mv_polynomial_l1_norm_height_bounds_and_derivations b ≤ q) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (a + b) ≤ p + q :=
  (elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 a b).trans (Nat.add_le_add ha hb)

theorem norm_sub_le_add_polynomial_degree_and_norm_bounds {a b : almost_finite_zeros} {p q : ℕ} (ha : mv_polynomial_l1_norm_height_bounds_and_derivations a ≤ p) (hb : mv_polynomial_l1_norm_height_bounds_and_derivations b ≤ q) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (a - b) ≤ p + q :=
  (norm_sub_triangle_polynomial_degree_and_norm_bounds a b).trans (Nat.add_le_add ha hb)

theorem norm_pow_le_pow_polynomial_degree_and_norm_bounds {a : almost_finite_zeros} {p : ℕ} (n : ℕ) (ha : mv_polynomial_l1_norm_height_bounds_and_derivations a ≤ p) : mv_polynomial_l1_norm_height_bounds_and_derivations (a ^ n) ≤ p ^ n :=
  (elliptic_curve_lattice_period.nat_abs_sum_pow_le_polynomial_coefficient_nat_abs_sum a n).trans (Nat.pow_le_pow_left ha n)

theorem norm_of_X_le_one (i : Fin 5) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : almost_finite_zeros) ≤ 1 := (norm_of_X_eq_one i).le

theorem norm_of_nat_le_self_polynomial_degree_and_norm_bounds (n : ℕ) [n.AtLeastTwo] : mv_polynomial_l1_norm_height_bounds_and_derivations (OfNat.ofNat n : almost_finite_zeros) ≤ n := (norm_of_nat_eq_self n).le

theorem norm_derivative_bound_polynomial_degree_and_norm_bounds (f : almost_finite_zeros) : mv_polynomial_l1_norm_height_bounds_and_derivations (elliptic_torsion_conjecture.D ℤ f) ≤ 31 * (f.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations f) := by
  have hp : ∀ k : Fin 5, mv_polynomial_l1_norm_height_bounds_and_derivations (pderiv k f) ≤ f.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations f :=
    fun k => (partial_derivative_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 5) k f).1
  rw [D_eq_coeff]
  have c1 : mv_polynomial_l1_norm_height_bounds_and_derivations (2 * elliptic_torsion_conjecture.x1_2 ℤ ^ 2 * (2 * elliptic_torsion_conjecture.x0_2 ℤ - 1) : almost_finite_zeros) ≤ 2 * 1 ^ 2 * (2 * 1 + 1) :=
    norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_nat_le_self_polynomial_degree_and_norm_bounds 2) (norm_pow_le_pow_polynomial_degree_and_norm_bounds 2 (norm_of_X_le_one 1)))
      (norm_sub_le_add_polynomial_degree_and_norm_bounds (norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_nat_le_self_polynomial_degree_and_norm_bounds 2) (norm_of_X_le_one 0)) elliptic_curve_lattice_period.nat_abs_sum_one_le)
  have c2 : mv_polynomial_l1_norm_height_bounds_and_derivations (elliptic_torsion_conjecture.x2 ℤ ^ 2 - elliptic_torsion_conjecture.x3 ℤ : almost_finite_zeros) ≤ 1 ^ 2 + 1 :=
    norm_sub_le_add_polynomial_degree_and_norm_bounds (norm_pow_le_pow_polynomial_degree_and_norm_bounds 2 (norm_of_X_le_one 2)) (norm_of_X_le_one 3)
  have matrix_divisibility_implies_subspace_preservation : mv_polynomial_l1_norm_height_bounds_and_derivations (4 * (elliptic_torsion_conjecture.x2 ℤ * elliptic_torsion_conjecture.x3 ℤ - elliptic_torsion_conjecture.x4 ℤ) : almost_finite_zeros) ≤ 4 * (1 * 1 + 1) :=
    norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_nat_le_self_polynomial_degree_and_norm_bounds 4) (norm_sub_le_add_polynomial_degree_and_norm_bounds (norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_X_le_one 2) (norm_of_X_le_one 3)) (norm_of_X_le_one 4))
  have four_element_fin_vector : mv_polynomial_l1_norm_height_bounds_and_derivations (6 * (elliptic_torsion_conjecture.x2 ℤ * elliptic_torsion_conjecture.x4 ℤ - elliptic_torsion_conjecture.x3 ℤ ^ 2) : almost_finite_zeros) ≤ 6 * (1 * 1 + 1 ^ 2) :=
    norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_nat_le_self_polynomial_degree_and_norm_bounds 6) (norm_sub_le_add_polynomial_degree_and_norm_bounds (norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_X_le_one 2) (norm_of_X_le_one 4)) (norm_pow_le_pow_polynomial_degree_and_norm_bounds 2 (norm_of_X_le_one 3)))
  have shifted_cl_index : mv_polynomial_l1_norm_height_bounds_and_derivations (elliptic_torsion_conjecture.discriminant_coeff ℤ : almost_finite_zeros) ≤ 1 * 1 * (1 + 1) :=
    norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_X_le_one 1) (norm_of_X_le_one 0)) (norm_sub_le_add_polynomial_degree_and_norm_bounds (norm_of_X_le_one 0) elliptic_curve_lattice_period.nat_abs_sum_one_le)
  refine (norm_add_le_add_polynomial_degree_and_norm_bounds (norm_add_le_add_polynomial_degree_and_norm_bounds (norm_sub_le_add_polynomial_degree_and_norm_bounds (hp 0) (norm_mul_le_mul_polynomial_degree_and_norm_bounds c1 (hp 1)))
    (norm_mul_le_mul_polynomial_degree_and_norm_bounds (norm_of_X_le_one 1) (norm_add_le_add_polynomial_degree_and_norm_bounds (norm_add_le_add_polynomial_degree_and_norm_bounds (norm_mul_le_mul_polynomial_degree_and_norm_bounds c2 (hp 2)) (norm_mul_le_mul_polynomial_degree_and_norm_bounds matrix_divisibility_implies_subspace_preservation (hp 3)))
      (norm_mul_le_mul_polynomial_degree_and_norm_bounds four_element_fin_vector (hp 4))))) (norm_mul_le_mul_polynomial_degree_and_norm_bounds shifted_cl_index (hp 2))).trans ?_
  apply Nat.le_of_eq
  ring

end polynomial_degree_and_norm_bounds

open MvPolynomial polynomial_degree_and_norm_bounds

theorem degree_and_height_bound : degree_and_height_bound_def := by
  intro j i
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact variable_total_degree_le_one_polynomial_degree_and_norm_bounds i
    · simp [norm_of_X_eq_one]
  | succ j ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(d_operator_degree_bound _).trans (by omega), (norm_derivative_bound_polynomial_degree_and_norm_bounds _).trans ?_⟩
    have h1 : 31 * (1 + 2 * j) ≤ 100 * (j + 1 + 1) := by omega
    have h2 : (100 * (j + 1)) ^ j ≤ (100 * (j + 1 + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
    calc 31 * (((⇑(elliptic_torsion_conjecture.D ℤ))^[j] (X i)).totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations ((⇑(elliptic_torsion_conjecture.D ℤ))^[j] (X i)))
        ≤ 31 * ((1 + 2 * j) * (100 * (j + 1)) ^ j) :=
          Nat.mul_le_mul_left 31 (Nat.mul_le_mul hd hn)
      _ = (31 * (1 + 2 * j)) * (100 * (j + 1)) ^ j := by ring
      _ ≤ (100 * (j + 1 + 1)) * (100 * (j + 1 + 1)) ^ j := Nat.mul_le_mul h1 h2
      _ = (100 * (j + 1 + 1)) ^ (j + 1) := by ring

end elliptic_torsion_conjecture.G
