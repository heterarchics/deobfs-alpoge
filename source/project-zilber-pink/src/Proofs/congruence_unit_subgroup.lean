import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem unit_membership_in_congruence_subgroup (p : Ideal (𝓞 K)) [p.IsPrime] (k : ℕ) (a : Kˣ) :
    a ∈ congruence_unit_subgroup K p k ↔
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k := by
  unfold congruence_unit_subgroup
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one =>
      refine ⟨1, 1, ?_, ?_, by simp, by simp⟩ <;>
        exact (Ideal.ne_top_iff_one p).1 (Ideal.IsPrime.ne_top ‹_›)
    | mul a b _ _ iha ihb =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      obtain ⟨x', y', hx', hy', coroot_commutes_with_other_e, hm'⟩ := ihb
      refine ⟨x * x', y * y', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx hx',
        fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hy hy', ?_, ?_⟩
      · calc ((a * b : Kˣ) : K) * ((y * y' : 𝓞 K) : K) = ((a : K) * (y : K)) * ((b : K) * (y' : K)) := by
              push_cast; ring
          _ = ((x * x' : 𝓞 K) : K) := by rw [he, coroot_commutes_with_other_e]; push_cast; ring
      · have e : x * x' - y * y' = x * (x' - y') + y' * (x - y) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm') (Ideal.mul_mem_left _ _ hm)
    | inv a _ iha =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      refine ⟨y, x, hy, hx, ?_, ?_⟩
      · rw [← he, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ a.ne_zero, one_mul]
      · have := neg_mem hm
        rwa [neg_sub] at this
  · intro h
    exact Subgroup.subset_closure h

theorem congruence_subgroup_monotone (p : Ideal (𝓞 K)) [p.IsPrime] {k k' : ℕ} (h : k ≤ k') :
    congruence_unit_subgroup K p k' ≤ congruence_unit_subgroup K p k := by
  unfold congruence_unit_subgroup
  apply Subgroup.closure_mono
  rintro a ⟨x, y, hx, hy, he, hm⟩
  exact ⟨x, y, hx, hy, he, Ideal.pow_le_pow_right h hm⟩

theorem total_positivity_characterization (a : Kˣ) :
    a ∈ totally_positive_units_subgroup K M ↔ ∀ v ∈ complex_places_filter K M, 0 < embedding_of_isReal v.2 (a : K) := by
  unfold totally_positive_units_subgroup
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => intro v _; simp
    | mul a b _ _ iha ihb =>
      intro v boolean_component_weight
      rw [Units.val_mul, map_mul]
      exact mul_pos (iha v boolean_component_weight) (ihb v boolean_component_weight)
    | inv a _ iha =>
      intro v boolean_component_weight
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (iha v boolean_component_weight)
  · intro h
    exact Subgroup.subset_closure h

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
