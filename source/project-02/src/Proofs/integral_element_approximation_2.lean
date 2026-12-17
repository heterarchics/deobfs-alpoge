import Proofs.interleave_transcendence
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace algebraic_dependence_approximation
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

def adjoin_element_of_sequence (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem integral_element_approximation_algebraic_dependence_approximation (E : List signed_nat_list) (x y : ℕ → ℂ) (hy : ∀ c ∈ E, c.val (matrix_patch x y) = 0)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)) :
    ∃ θ : ℂ, IsIntegral (IntermediateField.adjoin ℚ (Set.range x)) θ ∧
      ∃ q : ℕ → Polynomial (IntermediateField.adjoin ℚ (Set.range x)), ∀ θ' : ℂ,
        Polynomial.aeval θ' (minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ) = 0 →
          ∀ c ∈ E, c.val (matrix_patch x fun i => if i < bound_from_constraints E then Polynomial.aeval θ' (q i) else 0) = 0 := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let S : Set ℂ := Set.range fun i : Fin (bound_from_constraints E) => y i
  have hint : ∀ s ∈ S, IsIntegral K s := by
    rintro _ ⟨i, rfl⟩
    exact (halg i).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K S) := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K S)
  have alpha_eq_zero : IsIntegral K α := IsIntegral.of_finite K α
  have hθ : IsIntegral K (α : ℂ) := alpha_eq_zero.map (IntermediateField.val _)
  have hq : ∀ i, ∃ q : Polynomial K, i < bound_from_constraints E → Polynomial.aeval (α : ℂ) q = y i := by
    intro i
    by_cases hi : i < bound_from_constraints E
    · have hmem : (⟨y i, IntermediateField.subset_adjoin K S ⟨⟨i, hi⟩, rfl⟩⟩ : IntermediateField.adjoin K S) ∈
          (Algebra.adjoin K {α} : Subalgebra K (IntermediateField.adjoin K S)) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alpha_eq_zero.isAlgebraic, hα]
        exact Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨q, hq⟩ := hmem
      refine ⟨q, fun _ => ?_⟩
      have h1 : ((Polynomial.aeval α q : IntermediateField.adjoin K S) : ℂ) = y i := congrArg Subtype.val hq
      rw [← h1]
      exact Polynomial.aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin K S)) α q
    · exact ⟨0, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨α, hθ, q, fun θ' h_theta_2 c hc => ?_⟩
  let F := IntermediateField.adjoin K {(α : ℂ)}
  let g : F := IntermediateField.AdjoinSimple.gen K (α : ℂ)
  let v : ℕ → F := interleave_sequences_transcendental_element_existence (fun j => algebraMap K F (adjoin_element_of_sequence x j)) fun i => if i < bound_from_constraints E then Polynomial.aeval g (q i) else 0
  have frame_derivative_formula : c.val v = 0 := by
    apply Subtype.ext
    have e := ring_hom_preserves_interleave_val (IntermediateField.val F) v c
    simp only [IntermediateField.coe_val] at e
    rw [ZeroMemClass.coe_zero, ← e, interleave_map_distributes, ← hy c hc, interleave_eq_complex_interleave]
    refine val_congr_below_bound E hc _ _ _ fun j hj => ?_
    · simp only [hj, ite_true]
      rw [← hq j hj]
      exact (Polynomial.aeval_algHom_apply (IntermediateField.val F) g (q j)).symm
  let σ : F →ₐ[K] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv K hθ).symm
    ⟨θ', (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero hθ, h_theta_2⟩⟩
  have hσ : σ g = θ' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hθ _
  have h1 := congrArg σ frame_derivative_formula
  rw [map_zero, ← ring_hom_preserves_interleave_val σ, interleave_map_distributes] at h1
  rw [interleave_eq_complex_interleave]
  refine Eq.trans ?_ h1
  congr 1
  funext j
  unfold interleave_sequences_transcendental_element_existence
  by_cases h2 : j % 2 = 0
  · simp [h2, adjoin_element_of_sequence]
  · by_cases h3 : j / 2 < bound_from_constraints E
    · simp only [h2, h3, ite_true, ite_false]
      rw [← Polynomial.aeval_algHom_apply, hσ]
    · simp [h2, h3]

end algebraic_dependence_approximation
end bounded_height_framework.algebraic_independence_bounding
