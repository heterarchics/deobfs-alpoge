module
public import Proofs.valuation_specialization_derivations
public import Proofs.algebraic_independence_base_change
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations
open Polynomial

section derivation_extension_lattice_reduction
variable {L K Ω : Type} [Field L] [Field K] [Algebra L K] [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [IsScalarTower L K Ω]

private theorem minpoly_degree_le_under_range_condition (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K))
    {α : Ω} (hα : IsIntegral L α) : (minpoly L α).natDegree ≤ (minpoly K α).natDegree := by
  have h_is_integral_15 : IsIntegral K α := hα.tower_top
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map K (minpoly.monic hα)
    (minpoly.monic h_is_integral_15) (minpoly.dvd_map_of_isScalarTower L K α)
  have hl' : minpoly K α ∈ lifts (algebraMap L K) := by
    rw [lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨c, hc⟩ := hl n
    refine hK _ ?_
    rw [← hc]
    exact c.2.isAlgebraic
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hl'
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero h_is_integral_15 hq.symm
  have h_aeval_zero_15 : aeval α q = 0 := by
    rw [← aeval_map_algebraMap K, hq, minpoly.aeval]
  calc (minpoly L α).natDegree ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd L α h_aeval_zero_15) zero_character_bounded_denominator
    _ = (minpoly K α).natDegree := by
      rw [← hq, natDegree_map_eq_of_injective (algebraMap L K).injective]

private theorem linear_disjoint_under_range_condition [CharZero L]
    (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) (E : IntermediateField L Ω)
    [FiniteDimensional L E] : E.LinearDisjoint K := by
  let pb := Field.powerBasisOfFiniteOfSeparable L E
  refine IntermediateField.LinearDisjoint.of_basis_left pb.basis ?_
  have hint : IsIntegral L ((pb.gen : E) : Ω) := (IsIntegral.of_finite L pb.gen).map E.val
  have hle : pb.dim ≤ (minpoly K ((pb.gen : E) : Ω)).natDegree := by
    rw [← pb.natDegree_minpoly, IntermediateField.minpoly_eq]
    exact minpoly_degree_le_under_range_condition hK hint
  convert (linearIndependent_pow (K := K) ((pb.gen : E) : Ω)).comp (Fin.castLE hle)
    (Fin.castLE_injective hle) using 1
  funext i
  simp [pb.basis_eq_pow]

private theorem adjoin_decomposition_valuation_specialization_derivations (E : IntermediateField L Ω) [FiniteDimensional L E] {x : Ω}
    (hx : x ∈ IntermediateField.adjoin E (Set.range (algebraMap K Ω))) :
    ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K), x = ∑ i, (e i : Ω) * algebraMap K Ω (y i) := by
  have halg : ∀ z ∈ (E : Set Ω), IsAlgebraic K z := fun z hz =>
    (((IsIntegral.of_finite L (⟨z, hz⟩ : E)).map E.val).tower_top (A := K)).isAlgebraic
  have hT := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
  have h_prod_ne_zero : x ∈ IntermediateField.adjoin K (E : Set Ω) := by
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      exact IntermediateField.algebraMap_mem _ y
    | algebraMap e => exact IntermediateField.subset_adjoin K _ e.2
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  have hxA : x ∈ Subalgebra.toSubmodule (Algebra.adjoin K (E : Set Ω)) := by
    rw [← hT]
    exact h_prod_ne_zero
  have hsub : (Submonoid.closure (E : Set Ω) : Set Ω) ⊆ E := fun z hz => by
    induction hz using Submonoid.closure_induction with
    | mem z h => exact h
    | one => exact one_mem E
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  rw [Algebra.adjoin_eq_span] at hxA
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 (Submodule.span_mono hsub hxA)
  refine ⟨n, fun i => ⟨g i, (g i).2⟩, f, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

end derivation_extension_lattice_reduction

public theorem main_theorem_instance_valuation_specialization_derivations : algebraic_independence_degree_bound_transfer := by
  intro L K Ω _ _ _ _ _ _ _ _ E _ g δ u hK hu hfin hδ h_potential φ
  have hsum : ∀ x : h_potential, ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K),
      x = ∑ i, algebraMap E h_potential (e i) * φ (y i) := by
    intro x
    obtain ⟨n, e, y, h⟩ := adjoin_decomposition_valuation_specialization_derivations E x.2
    refine ⟨n, e, y, Subtype.ext ?_⟩
    rw [h]
    push_cast
    rfl
  have hcomp : commuting_square_compatible (algebraMap L E) (algebraMap L K) (algebraMap E h_potential) φ := by
    refine ⟨?_, ?_, ?_⟩
    · ext l
      show algebraMap K Ω (algebraMap L K l) = ((algebraMap L E l : E) : Ω)
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    · rw [toAlgebra_algebraMap, toAlgebra_algebraMap]
      intro n x hx
      exact LinearIndependent.of_comp h_potential.val.toLinearMap
        ((linear_disjoint_under_range_condition hK E).linearIndependent_right' hx)
    · rw [eq_top_iff]
      intro x _
      obtain ⟨n, e, y, rfl⟩ := hsum x
      exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  letI : Algebra K h_potential := φ.toAlgebra
  obtain ⟨h₁, h₂, h₃⟩ := valuation_subring_main_results.algebraic_independence_preservation_main L K E h_potential g δ u hcomp hu hfin hδ
  exact ⟨hcomp, hsum, h₁, h₂, h₃⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations
