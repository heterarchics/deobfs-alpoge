module
public import Proofs.witt_filtration_submodule

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : integral_element_structure M}

theorem mem_step_filter_characterization {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.div_nat_map g z R j).submodule_of_sub ↔ ∃ x ∈ (𝔟.truncation_submodule g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (step_at_integer z (R - i + if i < j then 1 else 0)).submodule_of_sub) ∧
        w - x j ∈ (step_at_integer z (R - j + 1)).submodule_of_sub := by
  unfold integral_element_structure.div_nat_map
  simp only [mem_sup_iff_exists_sub_submodule_lattice_operations_3, map_sub_carrier_iff_exists_preimage, submodule_inf_membership, pi_mem_iff_forall, submodule_unit_apply, matrix_transform_commutes_with_pointwise_evaluation, step_at_integer, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩

theorem step_filter_lower_bound (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    step_at_integer z (R - j + 1) ≤ 𝔟.div_nat_map g z R j := by
  unfold integral_element_structure.div_nat_map
  simp only [step_at_integer, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact le_sup_right

theorem step_filter_upper_bound (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.div_nat_map g z R j ≤ step_at_integer z (R - j) := by
  refine injective_order fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := mem_step_filter_characterization.1 hw
  have h := add_mem (by simpa using hx j)
      (sub_le_implies_sub_le (step_at_integer_antitone z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

theorem step_decomposition_sup_inf_shifted_submodule_hilbert_sieve (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    𝔟.proj_map_x g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.div_nat_map g c.z c.R j ⊓ step_at_integer c.z' (-(c.R - j)) := by
  unfold integral_element_structure.proj_map_x
  congr 1
  funext j
  rw [step_at_integer]
  congr 2
  push_cast
  ring

variable {c : pair_with_step_bound M}

theorem mem_step_map_characterization {w : M.W} : w ∈ (lead_from_matrix 𝔟 g c).submodule_of_sub ↔ ∃ x ∈ (𝔟.truncation_submodule g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (step_at_integer c.z (c.R - i)).submodule_of_sub) ∧ weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x = w := by
  unfold lead_from_matrix
  rw [lead_membership_iff (hilbert_sieve_le_sieve 𝔟 (step_at_integer c.z))]
  simp only [submodule_map_by_matrix, submodule_inf_membership, mem_geometric_grid]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem swap_step_lower_bound (j : Fin (2 * c.R + 1)) :
    𝔟.div_nat_map g c.z c.R j ⊓ step_at_integer c.z' (-(c.R - j)) ≤ (swap c).chain_equals Unit (lead_from_matrix 𝔟 g c) := by
  rw [as_supremum_formula]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (injective_order fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := mem_inf_sub_unit_to_submodule_iff.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := mem_step_filter_characterization.1 hwc
  have ideal_restriction_norm_bound : ∀ i : Fin (2 * c.R + 1), x i ∈ (step_at_integer c.z (c.R - i)).submodule_of_sub := fun i =>
    sub_le_implies_sub_le (step_at_integer_antitone c.z (by split_ifs <;> omega)) (hi i)
  have boolean_component_weight : weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x ∈ (step_at_integer c.z' (-(c.R - j))).submodule_of_sub := by
    unfold weighted_sum_shifted_submodule_hilbert_sieve
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (step_at_integer c.z (c.R - i + 1)).submodule_of_sub := by simpa [hij] using hi i
      rw [carrier_mem_iff_vanishing_below.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact sub_le_implies_sub_le (step_at_integer_antitone c.z' (by omega)) (projection_in_step_zprime c _ _)
  have h_selector_def : probability_x c (c.R - j) (weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x) = w := by
    have h := carrier_mem_iff_vanishing_below.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [coefficient_extraction_identity_shifted_submodule_hilbert_sieve, ← h, coeff_idempotent_on_intersection (sub_le_implies_sub_le (step_filter_upper_bound 𝔟 g c.z j) hwc) hw']
  have hd : w - weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x ∈ (step_at_integer c.z' (-((c.R : ℤ) - j - 1))).submodule_of_sub := by
    have h := neg_mem (subtract_coeff_stays_in_dual_next boolean_component_weight)
    rwa [h_selector_def, neg_sub (weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x)] at h
  refine mem_inf_sub_unit_to_submodule_iff.2 ⟨mem_sup_iff_exists_sub_submodule_lattice_operations_3.2 ⟨_, mem_inf_sub_unit_to_submodule_iff.2 ⟨mem_step_map_characterization.2 ⟨x, hx, ideal_restriction_norm_bound, rfl⟩, boolean_component_weight⟩, ?_⟩, ?_⟩
  · show _ ∈ (step_at_integer c.z' _).submodule_of_sub
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (step_at_integer c.z _).submodule_of_sub
    rw [neg_neg]
    exact sub_le_implies_sub_le (step_filter_upper_bound 𝔟 g c.z j) hwc

private theorem swap_step_upper_bound : (swap c).chain_equals Unit (lead_from_matrix 𝔟 g c) ≤ 𝔟.proj_map_x g c := by
  rw [as_supremum_formula, step_decomposition_sup_inf_shifted_submodule_hilbert_sieve]
  refine iSup_le fun m => ?_
  show ((lead_from_matrix 𝔟 g c ⊓ step_at_integer c.z' m) ⊔ step_at_integer c.z' (m + 1)) ⊓ step_at_integer c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [step_eq_bot_above_range c.pair_snd_has_int_bound hm, step_eq_bot_above_range c.pair_snd_has_int_bound (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [step_eq_bot_above_range c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (injective_order fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := mem_inf_sub_unit_to_submodule_iff.1 hw
  obtain ⟨v, boolean_component_weight, hwv⟩ := mem_sup_iff_exists_sub_submodule_lattice_operations_3.1 hw
  obtain ⟨h_boolean_weight, h_val_bound_4⟩ := mem_inf_sub_unit_to_submodule_iff.1 boolean_component_weight
  obtain ⟨x, hx, ideal_restriction_norm_bound, rfl⟩ := mem_step_map_characterization.1 h_boolean_weight
  have in_submodule : weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x ∈ (step_at_integer c.z' (-(c.R - j))).submodule_of_sub := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine mem_inf_sub_unit_to_submodule_iff.2 ⟨mem_step_filter_characterization.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : probability_x c (c.R - i) (x i) = 0 := by
        rw [← coefficient_extraction_identity_shifted_submodule_hilbert_sieve (c := c) (N := c.R) x i]
        exact carrier_mem_iff_vanishing_above.1 in_submodule _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using subtract_coeff_stays_in_next_submodule (ideal_restriction_norm_bound i)
    · simpa using ideal_restriction_norm_bound i
  · refine carrier_mem_iff_vanishing_below.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [carrier_mem_iff_vanishing_below.1 hwz l (by omega), carrier_mem_iff_vanishing_below.1 (ideal_restriction_norm_bound j) l hl]
    · have h1 := carrier_mem_iff_vanishing_above.1 (show w - weighted_sum_shifted_submodule_hilbert_sieve c _ c.R x ∈ (step_at_integer c.z' (-((c.R : ℤ) - j - 1))).submodule_of_sub by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, coefficient_extraction_identity_shifted_submodule_hilbert_sieve] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem h_val_bound_4 (sub_le_implies_sub_le (step_at_integer_antitone c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2

private theorem step_map_shift_membership (j : Fin (2 * c.R + 1)) {w : M.W} (hw : w ∈ (𝔟.proj_map_x g c).submodule_of_sub) :
    probability_x c (c.R - j) w ∈ (𝔟.div_nat_map g c.z c.R j).submodule_of_sub := by
  rw [step_decomposition_sup_inf_shifted_submodule_hilbert_sieve] at hw
  refine sub_le_implies_sub_le ?_ (image_mem_iff_preimage.2 ⟨w, hw, idempotent_apply_apply c _ w⟩)
  refine (Sub.gc_map_comap_algEndo _).l_le (iSup_le fun i => (Sub.gc_map_comap_algEndo _).le_u (injective_order fun u hu => ?_))
  obtain ⟨v, boolean_component_weight, rfl⟩ := image_mem_iff_preimage.1 hu
  obtain ⟨hvc, hv'⟩ := mem_inf_sub_unit_to_submodule_iff.1 boolean_component_weight
  have homogeneous_component_id := coeff_idempotent_on_intersection (sub_le_implies_sub_le (step_filter_upper_bound 𝔟 g c.z i) hvc) hv'
  rw [idempotent_apply_apply]
  by_cases hij : i = j
  · subst hij
    rwa [homogeneous_component_id]
  · rw [← homogeneous_component_id, projection_orthogonal c (fun h => hij (Fin.ext (by omega)))]
    exact zero_mem _

theorem step_map_eq_swap_step (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    𝔟.proj_map_x g c = (swap c).chain_equals Unit (lead_from_matrix 𝔟 g c) :=
  le_antisymm (by rw [step_decomposition_sup_inf_shifted_submodule_hilbert_sieve]; exact iSup_le swap_step_lower_bound) swap_step_upper_bound

theorem swap_image_rank_one (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M) : finite_strict_complete_distance.is_pow_of_succ (𝔟.proj_map_x g c) = 𝔟.rank_in_subset := by
  rw [step_map_eq_swap_step, pair_with_step_bound.pair_filter_map_preserves_measure, graded_module_measure 𝔟 hg]

theorem proj_map_integrality (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (𝔟.proj_map_x g c) := by
  rw [step_map_eq_swap_step]
  exact swap_invariant_pairing.1 ((swap c).comap_unit_satisfies_pairing _)

theorem step_filter_sup_inf_identity (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M)
    (j : Fin (2 * c.R + 1)) :
    (𝔟.proj_map_x g c ⊓ step_at_integer c.z (c.R - j)) ⊔ step_at_integer c.z (c.R - j + 1) = 𝔟.div_nat_map g c.z c.R j := by
  refine le_antisymm (sup_le (injective_order fun w hw => ?_) (step_filter_lower_bound 𝔟 g c.z c.R j))
      (injective_order fun w hw => ?_)
  · obtain ⟨hw, hwz⟩ := mem_inf_sub_unit_to_submodule_iff.1 hw
    have h := add_mem (step_map_shift_membership j hw) (sub_le_implies_sub_le (step_filter_lower_bound 𝔟 g c.z c.R j) (subtract_coeff_stays_in_next_submodule hwz))
    rwa [add_sub_cancel] at h
  · have hs := subtract_coeff_stays_in_next_submodule (sub_le_implies_sub_le (step_filter_upper_bound 𝔟 g c.z j) hw)
    refine mem_sup_iff_exists_sub_submodule_lattice_operations_3.2 ⟨probability_x c (c.R - j) w, mem_inf_sub_unit_to_submodule_iff.2 ⟨?_, projection_in_step_z c _ w⟩, hs⟩
    rw [step_decomposition_sup_inf_shifted_submodule_hilbert_sieve]
    refine sub_le_implies_sub_le (le_iSup (fun i : Fin (2 * c.R + 1) => 𝔟.div_nat_map g c.z c.R i ⊓ step_at_integer c.z' (-(c.R - i)))
        j) (mem_inf_sub_unit_to_submodule_iff.2 ⟨?_, projection_in_step_zprime c _ w⟩)
    have h := sub_mem hw (sub_le_implies_sub_le (step_filter_lower_bound 𝔟 g c.z c.R j) hs)
    rwa [sub_sub_cancel] at h

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
