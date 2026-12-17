module

public import Proofs.elementary_row_level_set
public import Proofs.finitely_gen_submodule
public import Proofs.finitely_supported_decomp

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : transfer_structure_congruence p m}

theorem mem_single_coordinate_iff {c : ℤ} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ level_set_submodule p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem mem_image_iff_preimage_mem {N : cost_structure p m} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ to_mv_poly_unit g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem image_eq_iff_preimage_eq {N N' : cost_structure p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : to_mv_poly_unit g N = N' :=
  Submodule.ext fun v => by rw [mem_image_iff_preimage_mem, ← h, LinearEquiv.apply_symm_apply]

theorem equiv_map_commute (g : transfer_structure_congruence p m) (v : localization_at_prime_derivation_existence_localization p m) : to_mv_poly_unit g (span_of_images v) = span_of_images (g.1 v) := by
  rw [to_mv_poly_unit, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem eval_one_eq_basis (l : ℕ) : probabilistic_independence_bounds.derivation_wronskian_property_transfer (1 : transfer_structure_congruence p m) l = single_finsupp_probabilistic_independence_bounds l := rfl
theorem transfer_structure_congruence.mul_apply_compose (g g' : transfer_structure_congruence p m) (v : localization_at_prime_derivation_existence_localization p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem level_set_preservation_module_map_teichmuller.mul {g' : transfer_structure_congruence p m} {k'' : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k' k'') (h' : level_set_preservation_module_map_teichmuller g' k k') : level_set_preservation_module_map_teichmuller (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, to_mv_poly_unit, to_mv_poly_unit, to_mv_poly_unit, ← Submodule.map_comp]; rfl
theorem ghost_component_bound_of_le {N : cost_structure p m} {c : ℤ} (h : N ≤ level_set_submodule p m k c) : diophantine_approximation_main_3 k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem shift_apply_at_index (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : (elementary_row_equiv a u).1 (single_finsupp_probabilistic_independence_bounds a) = single_finsupp_probabilistic_independence_bounds a + u.erase a := by
  rw [elementary_row_equiv_apply, Finsupp.single_eq_same, one_smul]
theorem erase_id_at_zero {a : ℕ} (u : localization_at_prime_derivation_existence_localization p m) {v : localization_at_prime_derivation_existence_localization p m} (h : v a = 0) : (elementary_row_equiv a u).1 v = v := by
  rw [elementary_row_equiv_apply, h, zero_smul, add_zero]
theorem erase_id_at_single_other {a l : ℕ} (u : localization_at_prime_derivation_existence_localization p m) (h : l ≠ a) : (elementary_row_equiv a u).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l :=
  erase_id_at_zero u (Finsupp.single_eq_of_ne h.symm)
theorem erase_id_at_same_index (a : ℕ) (u v : localization_at_prime_derivation_existence_localization p m) : (elementary_row_equiv a u).1 v a = v a := by simp [elementary_row_equiv_apply]
theorem witt_vector_add_eq {a : ℕ} {u : localization_at_prime_derivation_existence_localization p m} (h : u.erase a ∈ level_set_submodule p m k (k a)) : level_set_preservation_module_map_teichmuller (elementary_row_equiv a u) k k := fun c =>
  image_eq_iff_preimage_eq fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [elementary_row_equiv_apply, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [erase_id_at_zero u ((erase_id_at_same_index a u v).symm.trans (mem_single_coordinate_iff.1 H a ne))] at H
      · rwa [erase_id_at_zero u (mem_single_coordinate_iff.1 H a ne)]

def modify_at_index (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : transfer_structure_congruence p m :=
  conditional_lift_independence.dilatransvection_to_triangular (Finsupp.lapply b) ((u.1 - 1) • single_finsupp_probabilistic_independence_bounds b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem modify_at_index_action (v : localization_at_prime_derivation_existence_localization p m) : (modify_at_index b u).1 v = v + v b • (u.1 - 1) • single_finsupp_probabilistic_independence_bounds b := conditional_lift_independence.dilatransvection_to_triangular_apply _ _ v
theorem modify_at_index_eval_at_b (v : localization_at_prime_derivation_existence_localization p m) : (modify_at_index b u).1 v b = u * v b := by
  simp [modify_at_index_action, sub_mul, mul_comm (v b)]
theorem modify_at_index_eval_other (h : l ≠ b) (v : localization_at_prime_derivation_existence_localization p m) : (modify_at_index b u).1 v l = v l := by
  simp [modify_at_index_action, Finsupp.single_eq_of_ne h]
theorem modify_at_index_single_b : (modify_at_index b u).1 (single_finsupp_probabilistic_independence_bounds b) = u.1 • single_finsupp_probabilistic_independence_bounds b := by
  rw [modify_at_index_action, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem modify_at_index_single_other (h : l ≠ b) : (modify_at_index b u).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l := by
  rw [modify_at_index_action, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem modify_at_index_vanishing_iff (v : localization_at_prime_derivation_existence_localization p m) (l : ℕ) : (modify_at_index b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [modify_at_index_eval_at_b, Units.mul_right_eq_zero]
  · rw [modify_at_index_eval_other u h]
theorem modify_at_index_weight (b : ℕ) (k : ℕ →₀ ℤ) : level_set_preservation_module_map_teichmuller (modify_at_index b u) k k := fun _ =>
  image_eq_iff_preimage_eq fun v => by simp only [mem_single_coordinate_iff, modify_at_index_vanishing_iff]

def swap_indices (p m a b : ℕ) : transfer_structure_congruence p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem swap_indices_single (a b l : ℕ) : (swap_indices p m a b).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem swap_exists_automorphism (h : a ≠ b) : ∃ g : transfer_structure_congruence p m, probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 = single_finsupp_probabilistic_independence_bounds a ∧ probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1 = single_finsupp_probabilistic_independence_bounds b := by
  refine ⟨swap_indices p m 0 a * swap_indices p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [probabilistic_independence_bounds.derivation_wronskian_property_transfer, transfer_structure_congruence.mul_apply_compose, swap_indices_single, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, swap_indices_single,
      Equiv.swap_apply_left]
  · rw [probabilistic_independence_bounds.derivation_wronskian_property_transfer, transfer_structure_congruence.mul_apply_compose, swap_indices_single, Equiv.swap_apply_left, swap_indices_single, Equiv.swap_apply_self]

end entropy_decomposition_determinant.module_map_teichmuller
