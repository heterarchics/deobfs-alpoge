import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.approx_sign_congruence
import Proofs.subgroup_index_product

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_index_product_bound (n : ℕ) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : ℕ) :
    (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).index ≤
      ∏ p ∈ S, (nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k).index := by
  classical
  have hle : (⨅ p ∈ S, (nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k)) ≤ nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, x ∈ nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k := by
      intro p hp
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx) p)) hp
    have hw : ∀ p : Ideal (𝓞 K), ∃ w : Kˣ,
        p ∈ S → x * (w ^ n)⁻¹ ∈ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k := by
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp (hx' p hp)
        obtain ⟨w, rfl⟩ := hy
        refine ⟨w, fun _ => ?_⟩
        rw [← hyz]
        have e : (powMonoidHom n : Kˣ →* Kˣ) w * z * (w ^ n)⁻¹ = z := by
          rw [powMonoidHom_apply, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [e]
        exact hz
      · exact ⟨1, fun h => absurd h hp⟩
    choose w hw using hw
    obtain ⟨b, hb, -⟩ := artin_l_frobenius.congruence_subgroups_units.field_large_sieve_bound_2 S hS (fun _ => k) w (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ congruence_subgroup_intersection K S k := by
      refine Subgroup.mem_iInf.mpr fun p => Subgroup.mem_iInf.mpr fun hp => ?_
      have h1 := hw p hp
      have h2 : (b * (w p)⁻¹) ^ n ∈ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k := Subgroup.pow_mem _ (hb p hp) n
      have e : x * (b ^ n)⁻¹ = (x * (w p ^ n)⁻¹) * ((b * (w p)⁻¹) ^ n)⁻¹ := by
        rw [mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc, mul_left_comm ((w p ^ n)⁻¹),
          inv_mul_cancel, mul_one]
      rw [e]
      exact mul_mem h1 (inv_mem h2)
    have e : x = b ^ n * (x * (b ^ n)⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ hc
  have independent_on_Z : nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k ≤ ⨅ p ∈ S, (nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k) :=
    le_iInf₂ fun p hp => sup_le_sup_left (iInf₂_le p hp) _
  rw [le_antisymm independent_on_Z hle]
  refine (artin_l_frobenius.congruence_subgroups_units.index_of_intersection_product S _ ?_).le
  intro g
  obtain ⟨b, hb, -⟩ := artin_l_frobenius.congruence_subgroups_units.field_large_sieve_bound_2 S hS (fun _ => k) g (fun _ => 1)
  exact ⟨b, fun p hp => Subgroup.mem_sup_right (hb p hp)⟩

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
