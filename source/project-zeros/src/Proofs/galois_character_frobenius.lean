import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.prime_ideal_frobenius

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem galois_character_determination [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ χ' : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ artin_l_frobenius.has_ramification_above K L p →
      χ (artin_l_frobenius.up_one_order_equiv K L p) = χ' (artin_l_frobenius.up_one_order_equiv K L p)) : χ = χ' := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨q, hq, hcop, h_diff_det_hyp, u, hu, h_coeff_product⟩ := artin_l_frobenius.existence_coprime_ideal_frobenius hab g ha
  have hna : ¬ a ≤ q := by
    intro hle
    have h1 : q ⊔ a = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
    rw [sup_eq_left.mpr hle] at h1
    exact hq.ne_top h1
  have key := h q hq hna h_diff_det_hyp
  rw [h_coeff_product] at key
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hu
  rw [← hm, map_pow χ, map_pow χ', key]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
