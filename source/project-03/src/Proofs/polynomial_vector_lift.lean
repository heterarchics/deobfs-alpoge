module
public import Proofs.coefficient_matrix_polynomial_reconstruction
public import Proofs.poly_degree_adjugate

@[expose] public section

noncomputable section

namespace bounded_height_framework.bounded_integral_presentation

open MvPolynomial Matrix Polynomial Fintype

variable {k : Type} [Field k] {n : ℕ} {ι : Type}

def lift_polynomial_vector (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) : ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => (finSuccEquiv k n).symm (poly_from_coeff_matrix D z i)

theorem lift_polynomial_vector_inverse (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) (i : ι) :
    finSuccEquiv k n (lift_polynomial_vector D z i) = poly_from_coeff_matrix D z i := by
  simp [lift_polynomial_vector]

theorem lift_polynomial_vector_zero (D : ℕ) : lift_polynomial_vector D (0 : ι × Fin D → MvPolynomial (Fin n) k) = 0 := by
  funext i
  simp [lift_polynomial_vector, poly_from_coeff_matrix_zero]

theorem lift_polynomial_vector_additive (D : ℕ) (z w : ι × Fin D → MvPolynomial (Fin n) k) :
    lift_polynomial_vector D (z + w) = lift_polynomial_vector D z + lift_polynomial_vector D w := by
  funext i
  simp [lift_polynomial_vector, poly_from_coeff_matrix_additive]

theorem lift_polynomial_vector_smul (D : ℕ) (ρ : MvPolynomial (Fin n) k) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    lift_polynomial_vector D (ρ • z) = (finSuccEquiv k n).symm (Polynomial.C ρ) • lift_polynomial_vector D z := by
  funext i
  simp [lift_polynomial_vector, poly_from_coeff_matrix_smul]

theorem lift_polynomial_vector_degree_bound {D B : ℕ} {z : ι × Fin D → MvPolynomial (Fin n) k}
    (hz : ∀ p, (z p).totalDegree ≤ B) (i : ι) : (lift_polynomial_vector D z i).totalDegree ≤ D + B := by
  refine (finSuccEquiv_symm_totalDegree_bound _ B fun s => ?_).trans
    (Nat.add_le_add_right (Polynomial.natDegree_le_of_degree_le (poly_from_coeff_matrix_degree_bound D z i).le) B)
  rw [poly_from_coeff_matrix_coeff]
  split_ifs
  · exact hz _
  · simp

theorem lift_polynomial_vector_roundtrip {D : ℕ} {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    lift_polynomial_vector D (coeff_pair_eval D fun i => finSuccEquiv k n (y i)) = y := by
  funext i
  simp only [lift_polynomial_vector]
  rw [coeff_matrix_poly_inverse_left hy]
  simp

variable [Fintype ι]

theorem lift_polynomial_vector_matrix_mul {μ : Type} (c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (u : ι → MvPolynomial (Fin (n + 1)) k) (m : μ) :
    finSuccEquiv k n ((c *ᵥ u) m) = (c.map (finSuccEquiv k n) *ᵥ fun i => finSuccEquiv k n (u i)) m := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype ι] in
theorem lift_polynomial_vector_nat_degree_bound {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (m : μ) (i : ι) : (c.map (finSuccEquiv k n) m i).natDegree ≤ E := by
  rw [Matrix.map_apply, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (hc m i)

theorem matrix_vec_mul_degree_bound_bounded_integral_presentation {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    c *ᵥ lift_polynomial_vector D z = lift_polynomial_vector (D + E) (triangular_coefficient_matrix D E (c.map (finSuccEquiv k n)) *ᵥ z) := by
  funext m
  apply (finSuccEquiv k n).injective
  rw [lift_polynomial_vector_matrix_mul, lift_polynomial_vector_inverse]
  simp only [lift_polynomial_vector_inverse]
  rw [matrix_vec_mul_degree_bound_coefficient_matrix (lift_polynomial_vector_nat_degree_bound hc)]

theorem matrix_vec_mul_degree_bound_dual {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)}
    {D E : ℕ} (hc : ∀ m i, (c m i).totalDegree ≤ E) {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    triangular_coefficient_matrix D E (c.map (finSuccEquiv k n)) *ᵥ coeff_pair_eval D (fun i => finSuccEquiv k n (y i)) =
      coeff_pair_eval (D + E) (fun m => finSuccEquiv k n ((c *ᵥ y) m)) := by
  rw [matrix_poly_vec_mul_lift (lift_polynomial_vector_nat_degree_bound hc) hy]
  congr 1
  funext m
  rw [lift_polynomial_vector_matrix_mul]

omit [Fintype ι] in
theorem transformed_matrix_entry_degree_bound {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (p : μ × Fin (D + E)) (q : ι × Fin D) :
    (triangular_coefficient_matrix D E (c.map (finSuccEquiv k n)) p q).totalDegree ≤ E := by
  unfold triangular_coefficient_matrix
  split_ifs
  · exact (finSuccEquiv_coeff_totalDegree_le _ _).trans (hc _ _)
  · simp

theorem poly_bound_t_s_g {t s g : ℕ} (ht : t ≤ g) (hs : s ≤ g) :
    t * (g ^ 2 + g ^ 2) + s * g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : t * (g ^ 2 + g ^ 2) ≤ g * (g ^ 2 + g ^ 2) := Nat.mul_le_mul_right _ ht
  have h2 : s * g ^ 2 ≤ g * g ^ 2 := Nat.mul_le_mul_right _ hs
  have h3 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ g) 3
  have h4 : g * (g ^ 2 + g ^ 2) + g * g ^ 2 = 3 * g ^ 3 := by ring
  omega

theorem poly_bound_g_squared (g : ℕ) : g ^ 2 + g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : g ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ g) 2
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
  omega

theorem main_degree_bound_result_bounded_integral_presentation (log_height_division_bound : mv_poly_division_remainder) {β : ℕ → ℕ} (hβ : uniform_degree_bound_bounded_integral_presentation n β) [Infinite k] {μ : Type}
    [Fintype μ] [DecidableEq ι] {g : ℕ} (A : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (hι : card ι ≤ g) (T : Finset ι) (Δ : MvPolynomial (Fin (n + 1)) k)
    (a : Matrix T μ (MvPolynomial (Fin (n + 1)) k))
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) (h_degree_bound_42 : Δ.totalDegree ≤ g ^ 2)
    (ha : ∀ i m, (a i m).totalDegree ≤ g ^ 2) (hc : ∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2)
    (hdiag : ∀ i j : T, (a * A) i j = if i = j then Δ else 0)
    (existence_of_differentiable_determinant_function : ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0) :
    bounded_kernel_lift_property A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3) := by
  classical
  have hG := poly_bound_g_squared g
  have hcard : card (T × Fin (g ^ 2 + g ^ 2)) + card (ι × Fin (g ^ 2)) ≤ 10 * (g + 1) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact poly_bound_t_s_g ((Finset.card_le_univ T).trans hι) hι
  have h_solution_exists := hβ (10 * (g + 1) ^ 3) k (T × Fin (g ^ 2 + g ^ 2)) (ι × Fin (g ^ 2))
    (triangular_coefficient_matrix (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n))) hcard
    (fun p q => (transformed_matrix_entry_degree_bound hc p q).trans (by omega))
  constructor
  · intro x hx
    have hcx : (a * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    obtain ⟨y, hy, approx_bound, h_deformation⟩ := solution_degree_decomposition log_height_division_bound hΔ hdiag h_degree_bound_42 hc x 0 (fun i => by simp) hcx
    have hy0 : triangular_coefficient_matrix (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        coeff_pair_eval (g ^ 2) (fun i => finSuccEquiv k n (y i)) = 0 := by
      rw [matrix_vec_mul_degree_bound_dual hc approx_bound, hy]
      funext p
      simp [coeff_pair_eval]
    have hmem := h_solution_exists.1 _ hy0
    have hsub : {v | (a * A) *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ g ^ 2} ⊆
        {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3} :=
      fun v boolean_component_weight => ⟨existence_of_differentiable_determinant_function v boolean_component_weight.1, fun i => (boolean_component_weight.2 i).trans (by omega)⟩
    rw [← sub_add_cancel x y]
    refine add_mem (Submodule.span_mono hsub h_deformation) ?_
    rw [← lift_polynomial_vector_roundtrip approx_bound]
    generalize coeff_pair_eval (g ^ 2) (fun i => finSuccEquiv k n (y i)) = w at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      refine Submodule.subset_span ⟨existence_of_differentiable_determinant_function _ ?_, fun i => (lift_polynomial_vector_degree_bound hw.2 i).trans (by omega)⟩
      rw [matrix_vec_mul_degree_bound_bounded_integral_presentation hc, hw.1, lift_polynomial_vector_zero]
    | zero => rw [lift_polynomial_vector_zero]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [lift_polynomial_vector_additive]; exact add_mem h h'
    | smul ρ w _ h => rw [lift_polynomial_vector_smul]; exact Submodule.smul_mem _ _ h
  · intro x e hxe
    have hab : ∀ i, ((a *ᵥ (A *ᵥ x)) i).totalDegree ≤ e + g ^ 2 := by
      intro i
      show (∑ m, a i m * (A *ᵥ x) m).totalDegree ≤ e + g ^ 2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_mul _ _).trans ?_)
      have := ha i m
      have := hxe m
      omega
    have matrix_entry_decomp : ∀ i : T, ∃ q r, (a *ᵥ (A *ᵥ x)) i = Δ * q + r ∧
        q.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧ r.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧
        (r = 0 ∨ r.degreeOf 0 < Δ.totalDegree) := fun i => log_height_division_bound k n Δ _ hΔ
    choose q r hqr hq hr hr0 using matrix_entry_decomp
    set Q : ι → MvPolynomial (Fin (n + 1)) k := fun j => if h : j ∈ T then q ⟨j, h⟩ else 0 with hQ
    have mat_vec_eq_delta : (a * A) *ᵥ Q = fun i => Δ * q i := by
      funext i
      rw [matrix_vec_mul_diagonal_decomposition hdiag,
        Finset.sum_eq_zero fun j hj => by simp [hQ, (Finset.mem_filter.mp hj).2], add_zero]
      simp [hQ]
    have hcx : (a * A) *ᵥ x = a *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x a A).symm
    have h_mul_eq_r : (a * A) *ᵥ (x - Q) = r := by
      rw [Matrix.mulVec_sub, hcx, mat_vec_eq_delta]
      funext i
      simp only [Pi.sub_apply]
      rw [hqr i]
      ring
    obtain ⟨y, hy, approx_bound, -⟩ := solution_degree_decomposition log_height_division_bound hΔ hdiag h_degree_bound_42 hc (x - Q) r
      (fun i => fin_succ_equiv_degree_bound (hr0 i)) h_mul_eq_r
    have hrhs : ∀ p, ((triangular_coefficient_matrix (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        coeff_pair_eval (g ^ 2) (fun i => finSuccEquiv k n (y i))) p).totalDegree ≤ e + g ^ 2 := by
      intro p
      rw [matrix_vec_mul_degree_bound_dual hc approx_bound, hy]
      simp only [coeff_pair_eval]
      exact (finSuccEquiv_coeff_totalDegree_le _ _).trans ((hr p.1).trans (hab p.1))
    obtain ⟨z, hz, hz_exists⟩ := h_solution_exists.2 _ (e + g ^ 2) hrhs
    have supported_by_k : (a * A) *ᵥ lift_polynomial_vector (g ^ 2) z = r := by
      rw [matrix_vec_mul_degree_bound_bounded_integral_presentation hc, hz, matrix_vec_mul_degree_bound_dual hc approx_bound, hy]
      refine lift_polynomial_vector_roundtrip fun i => (fin_succ_equiv_degree_bound (hr0 i)).trans_le ?_
      exact_mod_cast h_degree_bound_42.trans (Nat.le_add_right _ _)
    refine ⟨Q + lift_polynomial_vector (g ^ 2) z, ?_, fun i => ?_⟩
    · have h0 : (a * A) *ᵥ (Q + lift_polynomial_vector (g ^ 2) z - x) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, supported_by_k, mat_vec_eq_delta, hcx]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        rw [hqr i]
        ring
      have h1 := existence_of_differentiable_determinant_function _ h0
      rw [Matrix.mulVec_sub, sub_eq_zero] at h1
      exact h1
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp only [hQ]
        split_ifs with h
        · exact (hq _).trans ((hab _).trans (by omega))
        · simp
      · exact (lift_polynomial_vector_degree_bound hz_exists i).trans (by omega)

end bounded_height_framework.bounded_integral_presentation
