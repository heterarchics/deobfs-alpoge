import Proofs.polynomial_matrix_construction

noncomputable section

open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.homogeneous_polynomial_degree

open sylvester_matrix_construction

variable {R : Type*} [CommRing R]

private theorem multiset_index_inequality {α μ : Fin 3 →₀ ℕ} {j : Fin 3}
    (hμ : ∑ i, μ i = ∑ i, α i + 1) (h : first_larger_coordinate α μ = j) : α j < μ j := by
  unfold first_larger_coordinate at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hμ
  split_ifs at h with h0 h1 <;> subst h
  · exact h0
  · exact h1
  · simp only [not_lt] at h0 h1
    show α 2 < μ 2
    omega

private theorem homogeneous_polynomial_derivative_degree {n : ℕ} {α : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    (homogeneous_iterated_pderiv n α F j).IsHomogeneous (n - (α j + 1)) := by
  unfold homogeneous_iterated_pderiv
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  split_ifs with h
  · rw [Finset.mem_finsuppAntidiag] at hμ
    have hlt := multiset_index_inequality (hμ.1.trans hα.symm) h
    refine isHomogeneous_monomial _ ?_
    have hsum := hμ.1
    rw [Fin.sum_univ_three] at hsum
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    rw [Fin.sum_univ_three] at hα
    fin_cases j <;> simp at hlt ⊢ <;> omega
  · exact isHomogeneous_zero _ _ _

private theorem determinant_homogeneous_degree_homogeneous_polynomial_degree {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)}
    {d : Fin 3 → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (d 0 + d 1 + d 2) := by
  have e : ∀ {p : MvPolynomial (Fin 3) R} {a b : ℕ}, p.IsHomogeneous a → a = b →
      p.IsHomogeneous b := fun h e => e ▸ h
  rw [det_fin_three]
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact e (((h _ _).mul (h _ _)).mul (h _ _)) (by omega)

theorem homogeneous_polynomial_operation_degree {δ : ℕ} (hδ : 2 ≤ δ) {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (r : index_type_for_matrix_construction δ) :
    (matrix_entry_from_polynomial_and_index δ G r).IsHomogeneous (2 * δ - 4) := by
  rcases r with ⟨i, β, hβ⟩ | ⟨α, hα⟩
  · unfold shifted_antidiag_fin3 at hβ
    split_ifs at hβ with h3
    · rw [Finset.mem_finsuppAntidiag] at hβ
      have := (isHomogeneous_monomial (1 : R)
        (show β.degree = δ - 3 by rw [Finsupp.degree_eq_sum]; exact hβ.1)).mul (hG.pderiv (i := i))
      simp only [matrix_entry_from_polynomial_and_index]
      convert this using 1
      omega
    · simp at hβ
  · rw [Finset.mem_finsuppAntidiag] at hα
    have hα' : ∑ i, α i = δ - 2 := hα.1
    have hα3 : α 0 + α 1 + α 2 = δ - 2 := by rw [← Fin.sum_univ_three]; exact hα'
    simp only [matrix_entry_from_polynomial_and_index]
    have := determinant_homogeneous_degree_homogeneous_polynomial_degree (M := matrix_from_polynomial_family (δ - 1) α fun i => pderiv i G)
      (d := fun j => δ - 1 - (α j + 1)) (fun i j => homogeneous_polynomial_derivative_degree (by omega) _ j)
    convert this using 1
    omega

private def coefficient_homogeneity_property (k : ℕ) (p : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) :
    Prop :=
  ∀ γ, (p.coeff γ).IsHomogeneous k

variable {p q : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)} {k l : ℕ}

private theorem coefficient_homogeneity_property.add (hp : coefficient_homogeneity_property k p) (hq : coefficient_homogeneity_property k q) :
    coefficient_homogeneity_property k (p + q) := fun γ => (hp γ).add (hq γ)

private theorem coefficient_homogeneity_property.sub_2 (hp : coefficient_homogeneity_property k p) (hq : coefficient_homogeneity_property k q) :
    coefficient_homogeneity_property k (p - q) := fun γ => by
  rw [MvPolynomial.coeff_sub]; exact (hp γ).sub (hq γ)

private theorem coefficient_homogeneity_property.mul (hp : coefficient_homogeneity_property k p) (hq : coefficient_homogeneity_property l q) :
    coefficient_homogeneity_property (k + l) (p * q) := fun γ => by
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem homogeneous_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))
    (h : ∀ i ∈ s, coefficient_homogeneity_property k (f i)) : coefficient_homogeneity_property k (∑ i ∈ s, f i) := fun γ => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi γ

private theorem homogeneous_monomial {s : Fin 3 →₀ ℕ} {a : MvPolynomial (Fin 3 →₀ ℕ) ℤ}
    (ha : a.IsHomogeneous k) : coefficient_homogeneity_property k (monomial s a) := fun γ => by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [ha, isHomogeneous_zero _ _ _]

private theorem coefficient_homogeneity_property.bounded_pderiv (hp : coefficient_homogeneity_property k p) (i : Fin 3) :
    coefficient_homogeneity_property k (pderiv i p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine homogeneous_finset_sum _ _ fun s _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine homogeneous_monomial ?_
  rw [← nsmul_eq_mul', ← mem_homogeneousSubmodule]
  exact nsmul_mem ((mem_homogeneousSubmodule _ _).2 (hp s)) _

private theorem coefficient_homogeneity_property.homogeneous_iterated_pderiv (hp : coefficient_homogeneity_property k p) (n : ℕ)
    (α : Fin 3 →₀ ℕ) (j : Fin 3) : coefficient_homogeneity_property k (homogeneous_iterated_pderiv n α p j) := by
  unfold sylvester_matrix_construction.homogeneous_iterated_pderiv
  refine homogeneous_finset_sum _ _ fun μ _ => ?_
  split_ifs
  · exact homogeneous_monomial (hp μ)
  · exact fun _ => isHomogeneous_zero _ _ _

private theorem det_homogeneous_degree_3
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))}
    (h : ∀ i j, coefficient_homogeneity_property 1 (M i j)) : coefficient_homogeneity_property 3 M.det := by
  rw [det_fin_three]
  refine coefficient_homogeneity_property.sub_2 (coefficient_homogeneity_property.add (coefficient_homogeneity_property.add
    (coefficient_homogeneity_property.sub_2 (coefficient_homogeneity_property.sub_2 ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact ((h _ _).mul (h _ _)).mul (h _ _)

private theorem homogeneous_degree_1 (δ : ℕ) : coefficient_homogeneity_property 1 (elementary_symmetric_poly δ) :=
  homogeneous_finset_sum _ _ fun _ _ => homogeneous_monomial (isHomogeneous_X _ _)

private def case_degree {δ : ℕ} : index_type_for_matrix_construction δ → ℕ
  | .inl _ => 1
  | .inr _ => 3

private theorem homogeneous_homogeneous_polynomial_degree (δ : ℕ) (r : index_type_for_matrix_construction δ) :
    coefficient_homogeneity_property (case_degree r) (matrix_entry_from_polynomial_and_index δ (elementary_symmetric_poly δ) r) := by
  rcases r with ⟨i, β⟩ | α
  · have := (homogeneous_monomial (s := β.1) (isHomogeneous_one _ _)).mul
      ((homogeneous_degree_1 δ).bounded_pderiv i)
    simpa [matrix_entry_from_polynomial_and_index, case_degree] using this
  · exact det_homogeneous_degree_3 fun i j => ((homogeneous_degree_1 δ).bounded_pderiv i).homogeneous_iterated_pderiv _ _ _

private theorem sum_case_degree_eq {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ c, case_degree (index_type_bijection δ c) = 3 * (δ - 1) ^ 2 := by
  rw [Equiv.sum_comp (index_type_bijection δ) case_degree, Fintype.sum_sum_type]
  simp only [case_degree, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, mul_one, shifted_antidiag_cardinality, antidiag_fin3_cardinality]
  rcases Nat.lt_or_ge δ 3 with h | h
  · obtain rfl : δ = 2 := by omega
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 * 3 : ℕ) : ℚ) = ((3 * (k + 2) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [key, key]; push_cast; ring
    exact_mod_cast this

theorem is_homogeneous_homogeneous_polynomial_degree {δ : ℕ} (hδ : 2 ≤ δ) :
    (determinant_of_submatrix_sylvester δ).IsHomogeneous (3 * (δ - 1) ^ 2) := by
  have hentry : ∀ c γ, ((submatrix_sylvester_on_doubled_antidiagonal δ (elementary_symmetric_poly δ)) c γ).IsHomogeneous
      (case_degree (index_type_bijection δ c)) :=
    fun c γ => homogeneous_homogeneous_polynomial_degree δ (index_type_bijection δ c) γ.1
  rw [← sum_case_degree_eq hδ]
  unfold determinant_of_submatrix_sylvester
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  refine zsmul_mem ?_ _
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => submatrix_sylvester_on_doubled_antidiagonal δ (elementary_symmetric_poly δ) (σ i) i)
    (fun i => case_degree (index_type_bijection δ (σ i))) (fun i _ => hentry _ _)
  rwa [Equiv.sum_comp σ (fun c => case_degree (index_type_bijection δ c))] at this

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.homogeneous_polynomial_degree
