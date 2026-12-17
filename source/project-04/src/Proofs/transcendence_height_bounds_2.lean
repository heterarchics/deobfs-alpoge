import Proofs.schanuel_height_dichotomy
import Proofs.valuation_subring_cover
import Proofs.ball_containment_height_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds IntermediateField

namespace integral_generator_norm

theorem alg_indep_root_poly {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (a : K) :
    ∃ P : MvPolynomial (Option (Fin n)) ℤ, P ≠ 0 ∧ aeval (fun o : Option (Fin n) => o.elim a t) P = 0 := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim a t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, h⟩
    have := ht.isAlgebraic
    exact h (Algebra.IsAlgebraic.isAlgebraic a)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  have morphism_evaluation_at_points : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim a t :=
    fun h => hQ (h.extendScalars ℚ)
  simp only [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero, not_forall] at morphism_evaluation_at_points
  obtain ⟨P, hP, kernel_nonzero⟩ := morphism_evaluation_at_points
  exact ⟨P, kernel_nonzero, hP⟩

theorem bounded_by_degree_and_coeff_sum {σ : Type} (P : MvPolynomial σ ℤ) :
    main_estimates_and_descent (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) P :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

end integral_generator_norm

open integral_generator_norm in
theorem existence_of_structured_object_algebraic_independence_derivations_3 (dual : computable_polynomial_axioms_and_schanuel.derivations_existence_statement) (h : exists_with_property_one) (h' : property_implies_kahler_differential_scheme_theory) :
    ∃ (M g : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), 0 < X.n ∧ M ≤ g ∧ X.size_bound_class g ∧ satisfies_global_condition ℚ X.K X.n := by
  obtain ⟨K, _, inst, Y, hY⟩ := h
  have hG := h' ℚ K 1 Y hY
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have top := Y.adjoin_eq_top_3
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range Y.x)) K :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : adjoin ℚ (Set.range Y.x))⟩
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range Y.x)
  have := ((Set.finite_range Y.x).subset sub).fintype
  choose T hT using fun i : Fin (Fintype.card t) => sub ((Fintype.equivFin t).symm i).2
  have basis : IsTranscendenceBasis ℚ (Y.x ∘ T) :=
    (funext hT : Y.x ∘ T = _).symm ▸ ht.comp_equiv (Fintype.equivFin t).symm
  obtain ⟨D, hD⟩ := (dual _ _ _ basis).1
  have hn : Fintype.card t = 1 := by
    obtain ⟨s, hs⟩ := hG.1
    have h1 := basis.cardinalMk_eq_trdeg
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_inj] at h1
    exact h1
  choose P hP0 hP using fun b => alg_indep_root_poly basis (Y.x b)
  let sz : Fin (Y.M + 1) → ℕ := fun b => (P b).totalDegree + ∑ a ∈ (P b).support, ((P b).coeff a).natAbs
  refine ⟨Y.M, Y.M + ∑ b, sz b, ⟨K, Fintype.card t, Y.x, T, D, Y.x_zero, top, basis, hD⟩, ?_, Nat.le_add_right _ _,
    fun b => ⟨P b, hP0 b, poly_degree_monotone_algebraic_independence_bounding ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_add_left _ _)) (bounded_by_degree_and_coeff_sum (P b)), hP b⟩, ?_⟩
  · show 0 < Fintype.card t
    omega
  · show satisfies_global_condition ℚ K (Fintype.card t)
    rw [hn]
    exact hG

end bounded_height_framework.algebraic_independence_derivations
