import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.good_factorization_zeta
import Proofs.character_ideal_torsion
import Proofs.galois_cyclic_root_unity
import Proofs.ideal_extension_rel_norm
import Proofs.abelian_galois_artin
import Proofs.galois_artin_vanishing
import Proofs.ideal_agreement_property
import Proofs.truncated_lseries_chebotarev
import Proofs.unramified_frobenius_abelian
import Proofs.hecke_artin_equivalence
import Proofs.hecke_functional_eq

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_number_field_extension_hecke_characters_and_lseries {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), has_good_factorization c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := char_fun_coprime_ideal_torsion c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := galois_extension_cyclic_complex_primitive_root K hn
  obtain ⟨c', infimum_related_value, hc'⟩ := extension_of_ideals_via_rel_norm hK' c
  have h_coprime_pow : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have kernel_nonzero_2 : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have left_kernel_of_one_minus_eps : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have height_sum_bound_5 : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply kernel_nonzero_2
      rw [hc' I]
      exact (c.eq_zero_iff _ left_kernel_of_one_minus_eps).mpr hnc
    rw [hc' I, pow_mul, hc _ left_kernel_of_one_minus_eps height_sum_bound_5, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := abelian_galois_artin_existence hn hζ c' h_coprime_pow
  have hr : Artin_from_Hecke := invariant_function_structure.target_structure_instance_3
  have hhk : Hecke_functional_equation_and_growth := invariant_function_structure.target_structure_instance_2
  have h_log_height_bound_7 : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (smooth_sum_bound_property.choose_artin_l_function hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨h_diff_det_hyp, complex_sign_to_zmod2⟩ := hψ p hp hap
    obtain ⟨Q, h_q_maximal, max_ideal_lies_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := max_ideal_lies_over.over.symm
    have opaque_X_property_from_group_data := artin_l_frobenius.inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp Q hQ
    have hσ := artin_l_frobenius.unramified_frobenius_is_arith_frob hab hp h_diff_det_hyp Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (artin_l_frobenius.up_one_order_equiv K' L p) hσ
    have h_nilpotent_3 : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [opaque_X_property_from_group_data, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos h_nilpotent_3, hQ] at hd
    rw [complex_sign_to_zmod2]
    exact hd.symm
  have log_height_division_bound : has_good_factorization c' L :=
    ideal_function_agreement_implies_property hhk a ha h_log_height_bound_7 (commutative_galois_artin_vanishes hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, chebotarev_property_transfer hr hhk hab' c c' hc' log_height_division_bound⟩

end

end invariant_function_structure.hecke_characters_and_lseries
