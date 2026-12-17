module
public import Proofs.algebraic_independence_bounding_2
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_l1_norm_height
public import Proofs.pderiv_degree_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure
open MvPolynomial

namespace divisibility_cramer_rule

open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_mul_le mv_polynomial_l1_norm_finset_sum_le max_coeff_prod_le_prod_polynomial_l1_norm_height mv_polynomial_l1_norm_neg mv_polynomial_l1_norm_monomial max_coeff_one_polynomial_l1_norm_height)

section approximation_condition_weighted_triple_approximation

variable {σ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := by simp [bounded_height_number_field_conditions]

theorem one_has_property (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change mv_polynomial_coefficient_sum_abs (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [max_coeff_one_polynomial_l1_norm_height]
  exact Nat.one_le_two_pow

theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change mv_polynomial_coefficient_sum_abs (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [mv_polynomial_l1_norm_monomial]
  norm_num

theorem degree_neg_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change mv_polynomial_coefficient_sum_abs (-P) ≤ 2 ^ g
  rw [mv_polynomial_l1_norm_neg]
  exact h.2

theorem gheight_smul_unit {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using degree_neg_height_degree_bounds_2 h

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (mv_polynomial_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem gheight_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) : bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (max_coeff_prod_le_prod_polynomial_l1_norm_height s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, mv_polynomial_coefficient_sum_abs (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem degree_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) (i : σ) :
    bounded_height_number_field_conditions (2 * g) (pderiv i P) := by
  refine ⟨(bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.partial_derivatives_and_valuation_bounds.total_degree_pderiv_le i P).trans (h.1.trans (by omega)), ?_⟩
  calc mv_polynomial_coefficient_sum_abs (pderiv i P) ≤ P.totalDegree * mv_polynomial_coefficient_sum_abs P := bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.partial_derivatives_and_valuation_bounds.max_coeff_pderiv_le i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem height_matrix_det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, bounded_height_number_field_conditions g (M i j)) : bounded_height_number_field_conditions (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have log_height_bound_2 : ∀ π : Equiv.Perm ι, bounded_height_number_field_conditions (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => gheight_smul_unit _ (by simpa using gheight_finset_prod Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (log_height_bound_2 π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc mv_polynomial_coefficient_sum_abs (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, mv_polynomial_coefficient_sum_abs (Equiv.Perm.sign π • ∏ i, M (π i) i) := mv_polynomial_l1_norm_finset_sum_le _ _
    _ ≤ ∑ h_perm : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (log_height_bound_2 π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf

end approximation_condition_weighted_triple_approximation

section cramer_rule_determinant

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def det_ratio_def (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

def cramer_variant_det (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det

def cramer_vector (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (det_ratio_def ρ).det else 0
  | .inr j => -cramer_variant_det ρ s j

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_det_eq_jacobian_det (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (det_ratio_def ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1

theorem cramer_rule_identity {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : trivial_square_zero_spec ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (det_ratio_def ρ).det * v s l = aeval x (cramer_vector ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [cramer_vector, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have h_basis_ext : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun h_basis_ext j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [aeval_det_eq_jacobian_det, h]
    simp only [cramer_vector, cramer_variant_det, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]

end cramer_rule_determinant

section Quotients

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

omit [Fintype σ] [DecidableEq σ] in
theorem jacobian_det_height_bound {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, bounded_height_number_field_conditions g (ρ i)) :
    bounded_height_number_field_conditions (Fintype.card ν * (2 * g + Fintype.card ν)) (det_ratio_def ρ).det :=
  height_matrix_det_bound _ fun i _ => degree_pderiv (hρ i) _

omit [Fintype σ] in
theorem cramer_vector_height_bound {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, bounded_height_number_field_conditions g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : bounded_height_number_field_conditions (Fintype.card ν * (2 * g + Fintype.card ν)) (cramer_vector ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [cramer_vector, hst] using jacobian_det_height_bound hρ
    · simpa [cramer_vector, hst] using coeff_bound_zero_coefficient_bound_shift (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine degree_neg_height_degree_bounds_2 (height_matrix_det_bound _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact degree_pderiv (hρ i) _

theorem generalized_cramer_determinant {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : trivial_square_zero_spec ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (det_ratio_def ρ).det * X (I t)) * cauchy_determinant x v I =
      aeval x (Matrix.of fun s t => cramer_vector ρ s (I t)).det := by
  have hD : aeval x (det_ratio_def ρ).det ≠ 0 := by rw [aeval_det_eq_jacobian_det]; exact hT.2.1
  have h_matrix_def : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (det_ratio_def ρ).det * x (I t))⁻¹ * aeval x (cramer_vector ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← cramer_rule_identity hT, div_eq_mul_inv, mul_inv]
    field_simp
  have height_bound_bilinear := Matrix.det_mul_row (fun t => (aeval x (det_ratio_def ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (cramer_vector ρ s (I t)))
  simp only [Matrix.of_apply] at height_bound_bilinear
  rw [cauchy_determinant, h_matrix_def, height_bound_bilinear, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1

theorem polynomial_power_inequality_divisibility_cramer_rule (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end Quotients

end divisibility_cramer_rule

open divisibility_cramer_rule in
theorem main_result_algebraic_independence_bounding : divisibility_cramer_rule := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (det_ratio_def ρ).det ≠ 0 := by rw [aeval_det_eq_jacobian_det]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.lift_iterate_monotone (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((polynomial_power_inequality_divisibility_cramer_rule g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have card_bound_7 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, poly_degree_monotone_algebraic_independence_bounding card_bound_7 (cramer_vector_height_bound hρ s l),
    poly_degree_monotone_algebraic_independence_bounding card_bound_7 (jacobian_det_height_bound hρ), hD, cramer_rule_identity hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((cramer_rule_identity hT' s l).trans (cramer_rule_identity hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, coeff_bound_zero_coefficient_bound_shift _, one_has_property _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, cauchy_determinant]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, poly_degree_monotone_algebraic_independence_bounding ?_ (height_matrix_det_bound _ fun s t => cramer_vector_height_bound hρ s (I t)),
    poly_degree_monotone_algebraic_independence_bounding ?_ (gheight_finset_prod Finset.univ _ fun t _ => coeff_bound_mul_coefficient_bound_shift (jacobian_det_height_bound hρ) (coeff_bound_variable_coefficient_bound_shift (I t))),
    ?_, generalized_cramer_determinant hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end bounded_height_framework_2.V.primcodable_structure
