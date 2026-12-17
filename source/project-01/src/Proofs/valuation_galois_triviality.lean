import Proofs.definable_valuation_fields
import Proofs.galois_adjoin_root_set
set_option autoImplicit false

namespace derivation_frame_existence
theorem galois_root_adjoin.conj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : Set K} {y : Ω} (h : definable_by_approx_fixed T y) (ρ : Ω ≃ₐ[K] Ω) : definable_by_approx_fixed T (ρ y) := fun O m σ i => by
  have := congrArg ρ (h _ (fun t q => ValuationSubring.mem_comap.2 (Set.mem_of_eq_of_mem (ρ.commutes t) (m t q))) _ (galois_root_adjoin.conjugate_clm O i ρ))
  simpa using this

theorem valuation_extension_implies_galois_trivial_automorphism : valuation_extension_property_derivation_frame_existence → minkowski_lattice_approximation := by
  intro interleave_sequences_arithmetical_definability K Ω _ _ _ _ _ T s h
  have u : ∀ y ∈ IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω), definable_by_approx_fixed T y := fun y m O t σ i => galois_root_adjoin.projection_fixes_span (fun z q => by
    obtain ⟨y, m, ρ, rfl⟩ := galois_root_adjoin.root_of_mapped_polynomial s q
    exact galois_root_adjoin.conj (h y m) ρ O t σ i) m
  refine ⟨_, rfl, galois_root_adjoin.fderiv_comp_T_n s, galois_root_adjoin.implies_4 s, galois_root_adjoin.rank_in_subset s, u, ?_⟩
  generalize IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) = M at u
  intro O t σ i
  have := galois_root_adjoin.epsilon_closure M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨O', σ', rfl, i', e⟩ := interleave_sequences_arithmetical_definability K M Ω O σ i
  exact AlgEquiv.ext fun x => Subtype.ext ((e x).symm.trans (u x x.2 O' t σ' i'))
end derivation_frame_existence
