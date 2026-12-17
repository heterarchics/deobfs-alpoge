module
public import Proofs.coefficient_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation
open NumberField smooth_frame_approximation_height_bounds Dual

def coefficient_decomposition_statement_integrality_criterion_valuation_3 : Prop := dual_structure_bundle → number_field_forall fun L K F _ _ _ _ _ _ _ ψ =>
  ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g) (O : ValuationSubring K), lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) →
    (∀ c : L, algebraMap L K c ∈ O) →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (O' : ValuationSubring K') (c : L') (n : ℕ) (A : Fin n → K') (f : Fin n → Fin g → K'),
      commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ Algebra.IsAlgebraic K K' ∧
      O'.comap (algebraMap K K') = O ∧ (∀ l : L', algebraMap L' K' l ∈ O') ∧ c ≠ 0 ∧
      (∀ j, A j ∈ O' ∧ ∀ i, f j i ∈ O') ∧
      algebraMap L' K' c • m.canonical_kahler_generator L' K' =
        ∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)

def integral_element_valuation_membership : Prop := ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L']
  [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (O : ValuationSubring K),
  commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → (∀ c : L, algebraMap L K c ∈ O) →
    ∀ z : K', ((algebraMap K K').comp O.subtype).IsIntegralElem z →
      z ∈ Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K'))

def fraction_decomposition_in_valuation : Prop := ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K)
  (O' : ValuationSubring K'), Algebra.IsAlgebraic K K' → O'.comap (algebraMap K K') = O →
    ∀ y ∈ O', ∃ r s : K', ((algebraMap K K').comp O.subtype).IsIntegralElem r ∧
      ((algebraMap K K').comp O.subtype).IsIntegralElem s ∧ s ≠ 0 ∧ s⁻¹ ∈ O' ∧ y * s = r

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation
