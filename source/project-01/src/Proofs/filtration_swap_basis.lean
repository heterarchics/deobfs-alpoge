module

public import Proofs.shifted_submodule_hilbert_sieve

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : integral_element_structure M}

theorem membership_in_step_infimum {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.stab_sup_pi g z R j).sum_elim_preserves_family ↔ ∃ x ∈ (𝔟.cons_derivations g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (succ_from_bound z (R - i + if i < j then 1 else 0)).sum_elim_preserves_family) ∧
        w - x j ∈ (succ_from_bound z (R - j + 1)).sum_elim_preserves_family := by
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      succ_from_bound z (R - i + if i < j then 1 else 0) := fun i => step_real_eq_step_integer z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [integral_element_structure.stab_sup_pi, step_real_eq_step_integer z (m := R - j + 1) (by simp), mem_sup_iff_exists_sub_submodule_lattice_operations_2]
  simp only [e, mem_map_iff_submodule_lattice_operations, eval_index_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (pi_sub_mem_iff _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (pi_sub_mem_iff _ x).2 hx'⟩, rfl⟩, h⟩

theorem filtration_lower_bound (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    succ_from_bound z (R - j + 1) ≤ 𝔟.stab_sup_pi g z R j := (step_real_eq_step_integer z (by simp)).ge.trans le_sup_right

theorem cell_monotone (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.stab_sup_pi g z R j ≤ succ_from_bound z (R - j) := submodule_le_imp_sub_le fun w hw => by
  obtain ⟨x, -, hx, h⟩ := membership_in_step_infimum.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (sub_unit_le_implies_mem (step_at_integer_antitone z (by omega)) h) (by simpa using hx j)

theorem filtration_join_formula (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    𝔟.proj_map_x g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.stab_sup_pi g c.z c.R j ⊓ succ_from_bound c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [step_real_eq_step_integer c.z' (m := -(c.R - j)) (by simp)]

variable {c : pair_with_step_bound M}

theorem primes_fiber_membership_iff {w : M.W} : w ∈ (lead_from_matrix 𝔟 g c).sum_elim_preserves_family ↔ ∃ x ∈ (𝔟.cons_derivations g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (succ_from_bound c.z (c.R - i)).sum_elim_preserves_family) ∧ weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x = w :=
  (lead_membership_char (hilbert_sieve_le_sieve _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, shifted_submodule_membership.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, shifted_submodule_membership.2 hx'⟩, e⟩⟩

private theorem swap_le_upper_bound (j : Fin (2 * c.R + 1)) :
    𝔟.stab_sup_pi g c.z c.R j ⊓ succ_from_bound c.z' (-(c.R - j)) ≤ (swap c).pair_filter_map Unit (lead_from_matrix 𝔟 g c) := by
  rw [decomposition_of_operator]
  refine le_iSup_of_le (-(c.R - j)) (submodule_le_imp_sub_le fun w hw => ?_)
  have hw₀ : w ∈ (succ_from_bound c.z (c.R - j)).sum_elim_preserves_family := sub_unit_le_implies_mem (cell_monotone 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := membership_in_step_infimum.1 hw.1
  have ht : weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x ∈ (succ_from_bound c.z' (-(c.R - j))).sum_elim_preserves_family := zprime_filter_characterization.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact component_vanishes_above_R hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [weighted_sum_component]
      exact z_filter_characterization.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : probability_x c (c.R - j) (weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x) = w := by
    rw [weighted_sum_component, ← involution_fixes_common_element hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact z_filter_characterization.1 h _ (by omega)
  refine mem_inf_iff_mem_both.2 ⟨mem_sup_iff_exists_sub_submodule_lattice_operations_2.2 ⟨_, mem_inf_iff_mem_both.2 ⟨primes_fiber_membership_iff.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact sub_unit_le_implies_mem (step_at_integer_antitone _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact subtract_component_advances_zprime_filter ht
  · rwa [neg_neg]

private theorem swap_image_le_basis : (swap c).pair_filter_map Unit (lead_from_matrix 𝔟 g c) ≤ 𝔟.proj_map_x g c := by
  rw [decomposition_of_operator, filtration_join_formula]
  refine iSup_le fun m => submodule_le_imp_sub_le fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := mem_sup_iff_exists_sub_submodule_lattice_operations_2.1 hw.1
  have hw₀ : w ∈ (succ_from_bound c.z m).sum_elim_preserves_family := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (succ_from_bound c.z' (-m)).sum_elim_preserves_family := ht.2
  replace h : w - t ∈ (succ_from_bound c.z' (-(m - 1))).sum_elim_preserves_family := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (succ_from_bound c.z' (-m)).sum_elim_preserves_family := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (sub_unit_le_implies_mem (step_at_integer_antitone _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← involution_fixes_common_element hw₀ hw₁, hm.elim (component_vanishes_below_neg_R · w) (component_vanishes_above_R · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := primes_fiber_membership_iff.1 ht.1
  refine sub_unit_le_implies_mem (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.stab_sup_pi g c.z c.R j ⊓ succ_from_bound c.z' (-(c.R - j))) j)
    (mem_inf_iff_mem_both.2 ⟨membership_in_step_infimum.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := subtract_component_advances_z_filter (hx' i)
      rwa [← weighted_sum_component, zprime_filter_characterization.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : probability_x c (c.R - j) (x j) = w := by
      rw [← weighted_sum_component, ← involution_fixes_common_element hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact zprime_filter_characterization.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact subtract_component_advances_z_filter (hx' j)

theorem basis_eq_swap_image (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    𝔟.proj_map_x g c = (swap c).pair_filter_map Unit (lead_from_matrix 𝔟 g c) :=
  le_antisymm ((filtration_join_formula 𝔟 g c).trans_le (iSup_le swap_le_upper_bound)) swap_image_le_basis

theorem swap_image_rank_one (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M) : finite_strict_complete_distance.r_log_bound (𝔟.proj_map_x g c) = 𝔟.rank_in_subset := by
  rw [basis_eq_swap_image, pair_with_step_bound.pair_filter_map_preserves_measure, lead_from_matrix_dim 𝔟 hg]

theorem proj_map_integrality (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (𝔟.proj_map_x g c) := by
  rw [basis_eq_swap_image]
  exact swap_preserves_relation_shifted_submodule_hilbert_sieve.1 ((swap c).comap_unit_satisfies_pairing _)

theorem basis_transform_step_decomposition_identity (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) (j : Fin (2 * c.R + 1)) :
    (𝔟.proj_map_x g c ⊓ succ_from_bound c.z (c.R - j)) ⊔ succ_from_bound c.z (c.R - j + 1) = 𝔟.stab_sup_pi g c.z c.R j := by
  have part : 𝔟.proj_map_x g c ≤ (𝔟.stab_sup_pi g c.z c.R j).comap_algEndo (h_is_idempotent c (c.R - j)) := by
    rw [filtration_join_formula]
    refine iSup_le fun i => submodule_le_imp_sub_le fun w hw => mem_comap_iff_submodule_lattice_operations_2.2 ?_
    rw [idempotent_apply_apply, ← involution_fixes_common_element (sub_unit_le_implies_mem (cell_monotone 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [component_map_idempotent, involution_fixes_common_element (sub_unit_le_implies_mem (cell_monotone 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [component_map_orthogonal c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (submodule_le_imp_sub_le fun w hw => ?_) (filtration_lower_bound 𝔟 g c.z c.R j)) (submodule_le_imp_sub_le fun w hw => ?_)
  · rw [← sub_add_cancel w (probability_x c (c.R - j) w)]
    exact Submodule.add_mem _ (sub_unit_le_implies_mem (filtration_lower_bound 𝔟 g c.z c.R j) (subtract_component_advances_z_filter hw.2)) (sub_unit_le_implies_mem part hw.1)
  · have h := subtract_component_advances_z_filter (sub_unit_le_implies_mem (cell_monotone 𝔟 g c.z j) hw)
    refine mem_sup_iff_exists_sub_submodule_lattice_operations_2.2 ⟨_, mem_inf_iff_mem_both.2 ⟨?_, component_in_z_filter c _ w⟩, h⟩
    rw [filtration_join_formula]
    refine sub_unit_le_implies_mem (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.stab_sup_pi g c.z c.R j ⊓ succ_from_bound c.z' (-(c.R - j))) j)
      (mem_inf_iff_mem_both.2 ⟨?_, component_in_zprime_filter c _ w⟩)
    rw [← sub_sub_cancel w (probability_x c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (sub_unit_le_implies_mem (filtration_lower_bound 𝔟 g c.z c.R j) h)

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
