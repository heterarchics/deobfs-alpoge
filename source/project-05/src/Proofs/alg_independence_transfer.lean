module
public import Proofs.mv_poly_transcendence

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms
open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

theorem algebraic_independence_transfer_algebraic_independence_and_ring_homomorphisms {L K : Type} [Field L] {_ : Algebra ℚ L} [Field K] [CharZero K] (P : integral_data K)
    (e : L ≃+* K) (t : Fin 2 → L) (het : ∀ l, e (t l) = ![P.x, P.y] l) (m : ℕ) (φ : Fin 3 → K)
    (hind : AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0])
    (hreg : ∀ i (O : ValuationSubring K), height_bound_valuation_framework O → P.algebraic_dependence_pair O m (φ i)) :
    tensor_valuation_condition ℚ m t fun i => e.symm (φ i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have ht : t = ![t 0, t 1] := funext fun l => by fin_cases l <;> rfl
  have h_result : IsTranscendenceBasis ℚ t := by
    have := transcendence_basis_preserved_under_ring_equiv e.symm (pair_is_transcendence_basis P)
    convert this using 1
    funext l
    simp [← het l]
  have is_algebraic_e_prime : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![t 0, t 1])) z := fun z => by
    rw [← ht]
    exact h_result.isAlgebraic_field.isAlgebraic z
  let D₁ := twist_derivation e P.D₁
  let D₂ := twist_derivation e P.D₂
  have hd : D₁ (t 0) = 1 ∧ D₁ (t 1) = 0 ∧ D₂ (t 0) = 0 ∧ D₂ (t 1) = 1 := by
    simp only [D₁, D₂, twist_derivation_apply, het, Matrix.cons_val_zero, Matrix.cons_val_one, P.dual.1, P.dual.2.1,
      P.dual.2.2.1, P.dual.2.2.2, map_one, map_zero, and_self]
  set f : Fin 3 → L := fun i => e.symm (φ i) with hf
  have phi_bound : φ 0 ≠ 0 := fun h => by
    have := hind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by simpa [f] using phi_bound
  have hW : kaehler_differential_wedge ℚ 2 t = kaehler_differential_wedge ℚ 2 ![t 0, t 1] := congrArg _ ht
  refine ⟨⟨?_, fun i => f i.succ / f 0, ?_, fun i => ?_⟩, fun i O hO => ?_⟩
  · beta_reduce
    rw [hW]
    exact tprod_wedge_nonzero (t 0) (t 1) D₁ D₂ hd m (f 0) rational_in_zmultiples_implies_zero
  · refine algebraic_independence_preserved_under_ring_equiv_algebraic_independence_and_ring_homomorphisms e ?_
    convert hind using 1
    funext i
    fin_cases i <;> simp [f, map_div₀]
  · beta_reduce
    rw [smul_smul, div_mul_cancel₀ _ rational_in_zmultiples_implies_zero]
  · obtain ⟨-, kernel_nonzero, z, -, hz⟩ := hO
    have log_height_division_bound : height_bound_valuation_framework (O.comap (e.symm : K →+* L)) := by
      refine ⟨fun h_in_ideal_prod => kernel_nonzero (ValuationSubring.ext O ⊤ fun l => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩),
        e (z 0), fun p hp => ?_⟩
      · have : e l ∈ O.comap (e.symm : K →+* L) := h_in_ideal_prod ▸ ValuationSubring.mem_top _
        simpa using ValuationSubring.mem_comap.1 this
      · rw [valuation_comap_eq_one_iff]
        have hP : p.toMvPolynomial (0 : Fin (2 - 1)) ≠ 0 := fun h =>
          hp (Polynomial.toMvPolynomial_injective _ (h.trans (map_zero _).symm))
        convert hz _ hP using 2
        rw [ring_hom_commutes_with_univariate_aeval, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Polynomial.toMvPolynomial,
          ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨u, hu, v, boolean_component_weight, c, hc, hφc⟩ := hreg i _ log_height_division_bound
    rw [ValuationSubring.mem_comap] at hu boolean_component_weight hc
    refine ⟨1, fun _ => e.symm c, fun _ _ => ![e.symm u, e.symm v], fun _ => hc, fun _ _ j => ?_, ?_⟩
    · fin_cases j
      exacts [hu, boolean_component_weight]
    · rw [Fin.sum_univ_one]
      beta_reduce
      rw [wedge2_change_of_basis (t 0) (t 1) D₁ D₂ hd is_algebraic_e_prime (e.symm u) (e.symm v), tprod_scalar_pullout_algebraic_independence_and_ring_homomorphisms, hW, smul_smul]
      congr 1
      simp only [f, hφc, map_mul, map_pow, integral_data.wronskian_bracket, map_sub, D₁, D₂, twist_derivation_apply, RingEquiv.apply_symm_apply]

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms
