module

public import Proofs.bounded_approximation_existence

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem property_holds_approximation_and_galois_module_lifting : main_independence_existence L := by
  obtain ⟨c₀, hc₀, hS⟩ := existence_bounded_approximation_element (L := L)
  refine ⟨c₀, hc₀, fun h supported_by_K_only m0 hL => ⟨construct_from_ext h.toExt, ?_⟩⟩
  intro p ι _ ℓ A R B ρ o E hA hρ ho ho' log_height_rational_bound hpr hn hE hι hR hB h_le_sup_left jacobian_criterion_eq_ghost h_elim_le_n supported_by_k_3
  obtain ⟨U, hlen, hb⟩ := hS h supported_by_K_only m0 hL p ι ℓ A R B ρ o E hA hρ ho ho' log_height_rational_bound hpr hn hE hι hR hB h_le_sup_left jacobian_criterion_eq_ghost
    h_elim_le_n supported_by_k_3
  have h_delta_bound_3 : 0 < ρ := by linarith
  have hinv : ρ⁻¹ ≤ ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ h_delta_bound_3]
    nlinarith
  exact ⟨U.s.constructed_extension_data, hlen, U.indep_2 (by linarith) hn (ho'.trans hinv) hb⟩

end spectral_character_approximation.matroid_extension
