module
public import Proofs.coeff_bound_arithmetic_2
public import Proofs.polynomial_norm_ineq

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.diophantine_approximation_main_4
open Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness

variable {τ ι : Type} [Fintype ι]

def double_variable_polynomial_map (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))

theorem eval2_homogenize {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (double_variable_polynomial_map ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [double_variable_polynomial_map, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp

def frame_unbounded_filtration (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := field_extension_data (k * d) (k * (b + k * d + 1)) F

theorem poly_degree_one_base_case (d b : ℕ) : frame_unbounded_filtration d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.prod_predicate_from_mul.constant_one_genericity
  · exact coeff_bound_zero_coefficientwise_boundedness 0

theorem poly_degree_mul {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : frame_unbounded_filtration d b k X) (hF : field_extension_data d b F) :
    frame_unbounded_filtration d b (k + 1) (X * F) := by
  refine monotone_in_L (poly_degree_coeff_bound_mul hX hF) (by ring_nf; omega) ?_
  nlinarith

theorem poly_degree_pow_mul {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : frame_unbounded_filtration d b k X) (hF : field_extension_data d b F) (j : ℕ) :
    frame_unbounded_filtration d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact poly_degree_mul ih hF

omit [Fintype ι] in
theorem poly_degree_finite_product {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, field_extension_data d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : frame_unbounded_filtration d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_degree_one_base_case d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact poly_degree_pow_mul ih (hA a) _

theorem poly_degree_monotone_polynomial_degree_decomposition {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : frame_unbounded_filtration d b k F) (hk : k ≤ k') : frame_unbounded_filtration d b k' F :=
  monotone_in_L h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))

omit [Fintype ι] in
theorem poly_linear_combination_degree {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, field_extension_data d b (T i)) : field_extension_data d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.sum_abs_coeffs_bounded_complexity_framework _ ≤ _
    refine (bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.height_bind_from_mul.sum_le_algebraic_independence_bounding
      bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.multivariate_polynomial_weight_subadditivity s _).trans ?_
    have log_height_bound : ∀ i ∈ s, bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.sum_abs_coeffs_bounded_complexity_framework ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [coeff_smul]
      have h2 : bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.sum_abs_coeffs_bounded_complexity_framework ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.sum_abs_coeffs_bounded_complexity_framework
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum log_height_bound
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]

theorem poly_substitution_degree {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : bounded_height_number_field_structure D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, field_extension_data d b (A l)) (hB : field_extension_data d b B) :
    field_extension_data (D * d) (D * (b + D * d + 1) + D) (double_variable_polynomial_map ρ A B D) := by
  classical
  have log_height_bound : ∀ m ∈ ρ.support, frame_unbounded_filtration d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := poly_degree_pow_mul (poly_degree_finite_product A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := poly_linear_combination_degree ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ log_height_bound
  exact monotone_in_L h le_rfl (by omega)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.diophantine_approximation_main_4
