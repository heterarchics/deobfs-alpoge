module

public import Proofs.number_field_invariants
public import Proofs.galois_half_interval_property

@[expose] public section

namespace additive_combinatorics_sieve

open NumberField

theorem galois_case_implies_main
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      sieve_inequality_with_arbitrary_subset (arith_frob_density L) (totally_split_primes_set L) δ) :
    generalized_rh_at_half := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := number_field_embeds_in_galois_extension K
  have hK' := galois_field_property_at_half L K' (h L)
  unfold generalized_rh_half_plane_nonvanishing at hK' ⊢
  rwa [dedekind_zeta_invariant_under_equiv e]

end additive_combinatorics_sieve
