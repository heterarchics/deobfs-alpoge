import Proofs.hensel_lift_criterion
import Proofs.polynomial_matrix_construction

noncomputable section

open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.homogeneous_euler_identity_determinant

open sylvester_matrix_construction

variable {R : Type*} [CommRing R]

private theorem degree_eq_sum_house_function_polynomial_bounds (d : Fin 3 →₀ ℕ) : Finsupp.degree d = ∑ i, d i := by
  rw [Finsupp.degree]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi

private theorem exists_strictly_smaller_component {n : ℕ} {α μ : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (hμ : μ ∈ antidiag_finsupp_fin3 n) : α (first_larger_coordinate α μ) < μ (first_larger_coordinate α μ) := by
  rw [Finset.mem_finsuppAntidiag] at hμ
  have h := hμ.1
  simp only [Fin.sum_univ_three] at hα h
  unfold first_larger_coordinate
  split_ifs with h0 h1 <;> omega

private theorem monomial_decomposition_homogeneous_euler_identity_determinant {j : Fin 3} {k : ℕ} {μ : Fin 3 →₀ ℕ} (h : k ≤ μ j) (c : R) :
    X j ^ k * monomial (μ - Finsupp.single j k) c = monomial μ c := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h)]

private theorem homogeneous_support_subset {n : ℕ} {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous n) :
    F.support ⊆ antidiag_finsupp_fin3 n := by
  intro μ hμ
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  by_contra h
  exact (mem_support_iff.1 hμ) (hF.coeff_eq_zero (by rw [degree_eq_sum_house_function_polynomial_bounds]; exact h))

theorem homogeneous_euler_identity_homogeneous_euler_identity_determinant {n : ℕ} {α : Fin 3 →₀ ℕ} {F : MvPolynomial (Fin 3) R}
    (hF : F.IsHomogeneous n) (hα : ∑ i, α i + 1 = n) :
    ∑ j, X j ^ (α j + 1) * homogeneous_iterated_pderiv n α F j = F := by
  simp only [homogeneous_iterated_pderiv, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have : ∀ μ ∈ antidiag_finsupp_fin3 n, (∑ j, if first_larger_coordinate α μ = j then
      X j ^ (α j + 1) * monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0) =
      monomial μ (F.coeff μ) := by
    intro μ hμ
    rw [Finset.sum_ite_eq Finset.univ (first_larger_coordinate α μ)]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact monomial_decomposition_homogeneous_euler_identity_determinant (exists_strictly_smaller_component hα hμ) _
  rw [Finset.sum_congr rfl this]
  conv_rhs => rw [F.as_sum]
  refine (Finset.sum_subset (homogeneous_support_subset hF) fun μ _ hμ => ?_).symm
  rw [notMem_support_iff.1 hμ, monomial_zero]

private theorem matrix_vector_monomial_identity {n : ℕ} {α : Fin 3 →₀ ℕ} {F : Fin 3 → MvPolynomial (Fin 3) R}
    (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n) :
    matrix_from_polynomial_family n α F *ᵥ (fun j => X j ^ (α j + 1)) = F := by
  funext i
  simp only [mulVec, dotProduct, matrix_from_polynomial_family, of_apply]
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (homogeneous_euler_identity_homogeneous_euler_identity_determinant (hF i) hα)

theorem determinant_monomial_in_ideal {n : ℕ} {α β : Fin 3 →₀ ℕ}
    {F : Fin 3 → MvPolynomial (Fin 3) R} (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    (hβ : ∑ i, β i = ∑ i, α i) (kernel_nonzero : β ≠ α) :
    monomial β 1 * (matrix_from_polynomial_family n α F).det ∈ Ideal.span (Set.range F) := by
  obtain ⟨j, hj⟩ : ∃ j, α j < β j := by
    by_contra! h
    apply kernel_nonzero
    simp only [Fin.sum_univ_three] at hβ
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have e0 : β 0 = α 0 := by omega
    have e1 : β 1 = α 1 := by omega
    have e2 : β 2 = α 2 := by omega
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have key : (matrix_from_polynomial_family n α F).det * X j ^ (α j + 1) ∈ Ideal.span (Set.range F) := by
    have h := congrArg (fun v => (adjugate (matrix_from_polynomial_family n α F) *ᵥ v) j) (matrix_vector_monomial_identity hF hα)
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h
    rw [h]
    simp only [mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hm : monomial β (1 : R) =
      monomial (β - Finsupp.single j (α j + 1)) 1 * X j ^ (α j + 1) := by
    rw [mul_comm, monomial_decomposition_homogeneous_euler_identity_determinant hj]
  rw [hm, mul_assoc, mul_comm (X j ^ _) _]
  exact Ideal.mul_mem_left _ _ key

theorem determinant_vanishes_at_common_zero {L : Type*} [Field L] {n : ℕ} {α : Fin 3 →₀ ℕ}
    {F : Fin 3 → MvPolynomial (Fin 3) L} (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    {x : Fin 3 → L} (hx : x ≠ 0) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, eval x (F i) = 0) :
    eval x (matrix_from_polynomial_family n α F).det = 0 := by
  rw [RingHom.map_det]
  refine exists_mulVec_eq_zero_iff.1 ⟨fun j => x j ^ (α j + 1), ?_, ?_⟩
  · intro h
    apply hx
    funext j
    exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 (congrFun h j)
  · funext i
    have h := congrArg (eval x) (congrFun (matrix_vector_monomial_identity hF hα) i)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_pow, eval_X] at h
    rw [house_zero_eq_zero_house_function_and_theta_polynomials i] at h
    simpa [mulVec, dotProduct, RingHom.mapMatrix_apply] using h

private theorem pure_power_in_ideal_over_alg_closed {L : Type} [Field L] [IsAlgClosed L]
    {F : Fin 3 → MvPolynomial (Fin 3) L} (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0) :
    ∃ e : ℕ, ∀ i, X i ^ e ∈ Ideal.span (Set.range F) := by
  set I := Ideal.span (Set.range F)
  have delta_bound_hypothesis : ∀ i, X i ∈ I.radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := house_zero_eq_zero_house_function_and_theta_polynomials x fun j => by
      simpa using (mem_zeroLocus_iff.1 hx) (F j) (Ideal.subset_span ⟨j, rfl⟩)
    simp [hx0]
  choose e he using delta_bound_hypothesis
  refine ⟨∑ i, e i, fun i => I.pow_mem_of_pow_mem (he i) ?_⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem monomial_determinant_not_in_ideal {L : Type} [Field L] [IsAlgClosed L] (hS : determinant_ideal_condition)
    {n : ℕ} {α : Fin 3 →₀ ℕ} {F : Fin 3 → MvPolynomial (Fin 3) L}
    (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0) :
    monomial α 1 * (matrix_from_polynomial_family n α F).det ∉ Ideal.span (Set.range F) := by
  set A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) L) :=
    of fun i j => X j ^ α j * homogeneous_iterated_pderiv n α (F i) j
  have hA : A *ᵥ X = F := by
    funext i
    simp only [A, mulVec, dotProduct, of_apply]
    exact (Finset.sum_congr rfl fun j _ => by ring).trans (homogeneous_euler_identity_homogeneous_euler_identity_determinant (hF i) hα)
  have det_bound_divisibility : A.det = monomial α 1 * (matrix_from_polynomial_family n α F).det := by
    rw [show A = of fun i j => X j ^ α j * matrix_from_polynomial_family n α F i j from rfl, det_mul_row,
      ← prod_X_pow_eq_monomial]
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero]).symm
  obtain ⟨e, he⟩ := pure_power_in_ideal_over_alg_closed house_zero_eq_zero_house_function_and_theta_polynomials
  have := (hS L A).2 e (by rw [hA]; exact he)
  rwa [hA, det_bound_divisibility] at this

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.homogeneous_euler_identity_determinant
