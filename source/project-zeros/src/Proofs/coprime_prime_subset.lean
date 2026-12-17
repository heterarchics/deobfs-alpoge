import Mathlib
import Proofs.hecke_character_lseries
import Proofs.coprime_split_primes
import Proofs.ideal_congruence_mod

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

variable (K M m) in
theorem subset_of_construction : coprime_norm_image_primes K M m ⊆ coprime_split_primes K M m := by
  rintro v ⟨hvm, Q, hQ, h_q_exists_5⟩
  refine ⟨hvm, 1, 1, ⊤, Q, adapted_one m, adapted_one m, top_ne_bot, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.relNorm_bot] at h_q_exists_5
    exact v.ne_bot h_q_exists_5.symm
  · rw [Ideal.isCoprime_iff_sup_eq]
    exact top_sup_eq _
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra kernel_nonzero_2
    have hle : m.map (algebraMap (𝓞 K) (𝓞 M)) ≤ Q := by
      have := hQ.eq_of_le kernel_nonzero_2 le_sup_left
      rw [this]
      exact le_sup_right
    have hm : m ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := Ideal.map_le_iff_le_comap.mp hle
    have boolean_component_weight : v.asIdeal ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := by
      rw [← h_q_exists_5]
      exact Ideal.relNorm_le_comap (𝓞 K) Q
    have htop : v.asIdeal ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hvm
    have hc : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact sup_le boolean_component_weight hm
    exact hQ.ne_top (Ideal.comap_eq_top_iff.mp hc)
  · rw [Ideal.span_singleton_one, Ideal.relNorm_top, h_q_exists_5]
    simp

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
