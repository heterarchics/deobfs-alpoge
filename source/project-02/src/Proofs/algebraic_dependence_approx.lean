import Proofs.integral_element_approximation_2
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace algebraic_dependence_approximation
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

def good_function_structure_probabilistic_independence_bounds (E : List signed_nat_list) (x : ℕ → ℂ) (n : ℕ) (D : MvPolynomial ℕ ℤ) (matrix_transform_vanishing R : ℕ → MvPolynomial ℕ ℤ) : Prop :=
  aeval x D ≠ 0 ∧ ∀ θ : ℂ, aeval x D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x (matrix_transform_vanishing k) * θ ^ k = 0 →
    ∀ c ∈ E, c.val (matrix_patch x fun i => if i < bound_from_constraints E then aeval (cons_nat θ x) (R i) / aeval x D else 0) = 0

theorem aeval_rename_shift_identity (x : ℕ → ℂ) (D : MvPolynomial ℕ ℤ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range x)))
    (P : ℕ → MvPolynomial ℕ ℤ) (hP : ∀ k, (p.coeff k : ℂ) * aeval x D = aeval x (P k)) (s : ℂ) :
    aeval (cons_nat s x) (∑ k ∈ Finset.range (p.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k) =
      aeval x D * Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (cons_nat s x ∘ Nat.succ) = x := rfl
  have e0 : cons_nat s x 0 = s := rfl
  rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
  ring

theorem support_constraint (drop_prefix_x : model_theory_axioms) (E : List signed_nat_list) (x : ℕ → ℂ) (hs : satisfiable_by_interleave E x) :
    ∃ n D matrix_transform_vanishing R, good_function_structure_probabilistic_independence_bounds E x n D matrix_transform_vanishing R := by
  classical
  obtain ⟨y, hy, halg⟩ := drop_prefix_x.witness E x hs
  obtain ⟨θ, hθ, q, hq⟩ := integral_element_approximation_algebraic_dependence_approximation E x y hy halg
  let W := minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ
  have hN : 0 < W.natDegree := minpoly.natDegree_pos hθ
  have h_nat_degree_bound_3 : W.coeff W.natDegree = 1 := (minpoly.monic hθ).coeff_natDegree
  let l : List ℂ := (List.range (W.natDegree + 1)).map (fun k => (W.coeff k : ℂ)) ++
    (List.range (bound_from_constraints E)).flatMap fun i => (List.range ((q i).natDegree + 1)).map fun k => ((q i).coeff k : ℂ)
  have hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact (W.coeff k).2
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact ((q i).coeff k).2
  obtain ⟨D, hD, hP⟩ := common_denominator_for_finite_set_transcendental_element_existence x l hl
  have h_meromorphic_entries : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (W.coeff k : ℂ) * aeval x D = aeval x P := by
    intro k
    by_cases hk : k < W.natDegree + 1
    · exact hP _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have h_pow_bound_3 : ∀ i k, ∃ P : MvPolynomial ℕ ℤ, i < bound_from_constraints E → ((q i).coeff k : ℂ) * aeval x D = aeval x P := by
    intro i k
    by_cases hi : i < bound_from_constraints E
    · by_cases hk : k < (q i).natDegree + 1
      · obtain ⟨P, e⟩ := hP _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))
        exact ⟨P, fun _ => e⟩
      · refine ⟨0, fun _ => ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose matrix_transform_vanishing h_meromorphic_entries using h_meromorphic_entries
  choose degree_bound_instances h_pow_bound_3 using h_pow_bound_3
  let R : ℕ → MvPolynomial ℕ ℤ := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1), rename Nat.succ (degree_bound_instances i k) * X 0 ^ k
  have hR : ∀ i < bound_from_constraints E, ∀ s, aeval (cons_nat s x) (R i) = aeval x D * Polynomial.aeval s (q i) :=
    fun i hi s => aeval_rename_shift_identity x D (q i) (degree_bound_instances i) (fun k => h_pow_bound_3 i k hi) s
  have term_gydzxv : ∀ s : ℂ, aeval x D * s ^ (W.natDegree - 1 + 1) +
      ∑ k ∈ Finset.range (W.natDegree - 1 + 1), aeval x (matrix_transform_vanishing k) * s ^ k = aeval x D * Polynomial.aeval s W := by
    intro s
    rw [Nat.sub_add_cancel hN, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, h_nat_degree_bound_3, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← h_meromorphic_entries k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    · simp
  refine ⟨W.natDegree - 1, D, matrix_transform_vanishing, R, hD, fun θ' h_theta_2 c hc => ?_⟩
  rw [term_gydzxv] at h_theta_2
  have h_w_nonneg : Polynomial.aeval θ' W = 0 := (mul_eq_zero.mp h_theta_2).resolve_left hD
  have := hq θ' h_w_nonneg c hc
  refine Eq.trans ?_ this
  congr 2
  funext i
  by_cases hi : i < bound_from_constraints E
  · simp only [hi, ite_true]
    rw [hR i hi, mul_div_cancel_left₀ _ hD]
  · simp [hi]

end algebraic_dependence_approximation
end bounded_height_framework.algebraic_independence_bounding
