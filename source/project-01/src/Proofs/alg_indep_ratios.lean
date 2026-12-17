module
public import Proofs.degree_filtration_submodule
public import Proofs.transcendence_basis_finite

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.distance_completeness.transcendence_basis_filtration_degree
open bounded_height_framework_2.distance_completeness bounded_height_framework_2.distance_completeness.smooth_proper_scheme_over_field bounded_height_framework_2.V Module

variable {k : Type} [Field k] {V : smooth_proper_scheme_over_field k}

variable [NumberField k]

theorem exists_algebraically_independent_ratios_transcendence_basis_filtration_degree (hE : variety_covering_property) (hD : derivations_existence_statement) (A : V.divisor_data)
    (h : Algebra.IsAlgebraic (adjoin_ratio_field A) V.K) :
    ∃ (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K),
      (∀ i, 0 < m i ∧ A.periodic_eigenform_structure (m i) (s i) ∧ A.periodic_eigenform_structure (m i) (s' i) ∧ s' i ≠ 0) ∧
        AlgebraicIndependent k fun i => s i / s' i := by
  obtain ⟨_, _, 𝒜, -, -⟩ := hE k V Empty Empty.elim
  have hτ := is_transcendence_basis_transcendence_basis_filtration_degree hD 𝒜
  let S : Set V.K :=
    {f | ∃ m, 0 < m ∧ ∃ s s', A.periodic_eigenform_structure m s ∧ A.periodic_eigenform_structure m s' ∧ s' ≠ 0 ∧ f = s / s'}
  have hK : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  obtain ⟨u, h_subset_8, hu⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.mp (hτ.cardinalMk_eq hu)
  choose m hm s s' hs hs' h0 he using fun i => h_subset_8 (e i).2
  refine ⟨m, s, s', fun i => ⟨hm i, hs i, hs' i, h0 i⟩, ?_⟩
  have h_sum_elim_eq : (fun i => s i / s' i) = ((↑) : u → V.K) ∘ e := funext fun i => (he i).symm
  rw [h_sum_elim_eq]
  exact hu.1.comp e e.injective

end bounded_height_framework_2.distance_completeness.transcendence_basis_filtration_degree
