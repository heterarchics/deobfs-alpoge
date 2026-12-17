import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.galois_extension_units
import Proofs.cyclic_galois_primitive_root
import Proofs.unramified_galois_condition
import Proofs.galois_inertia_trivial
import Proofs.primitive_root_complex_place
import Proofs.cyclic_galois_degree

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_inf_sup_le_principal {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : artin_l_frobenius.congruence_subgroups_units.ideal_divisibility_property K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p < k) :
    artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S ⊓ (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k) ≤ nth_power_subgroup K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := exists_galois_extension_with_units quadratic_form_real_part_nonnegativity hζ {u}
  have hL' : kummer_generating_set K n L {u} := by simpa using hL
  have hcyc := cyclic_galois_group_from_primitive_root quadratic_form_real_part_nonnegativity hζ hL'
  have hloc : ∀ p ∈ S, u ∈ nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k := by
    intro p hp
    have hle : congruence_subgroup_intersection K S k ≤ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k := by
      unfold congruence_subgroup_intersection
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ artin_l_frobenius.has_ramification_above K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (inertia_degree_one quadratic_form_real_part_nonnegativity hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine not_ramified_under_galois_condition quadratic_form_real_part_nonnegativity hζ hL' p hp hnp ?_
      intro v boolean_component_weight
      rw [Set.mem_singleton_iff] at boolean_component_weight
      subst boolean_component_weight
      unfold artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have h_coeff_product : ∀ p ∈ S, artin_l_frobenius.up_one_order_equiv K L p = 1 := fun p hp =>
    (inertia_degree_one quadratic_form_real_part_nonnegativity hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    scalar_irreducible_dim_one hcyc (primitive_root_implies_complex_place_congruence_subgroups_and_frobenius hn hζ) h_diff_det_hyp S hS nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_coeff_product
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have h_alpha_in_adjoin : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 h_alpha_in_adjoin
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
