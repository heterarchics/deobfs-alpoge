module

public import Proofs.level_set_submodule
public import Proofs.finitely_generated_submodule
public import Proofs.finsupp_degree_decomposition

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : transfer_structure_congruence p m}

theorem mem_single_support_iff {c : ℤ} {v : finsupp_zmod_p_pow p m} : v ∈ level_set_submodule p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem g_map_eq_of_equiv {N N' : cost_structure p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : cyclic_permutation g N = N' := by
  ext v; rw [cyclic_permutation, Submodule.mem_map_equiv, ← h, LinearEquiv.apply_symm_apply]

theorem equivariant_torus_zeta_congruence (g : transfer_structure_congruence p m) (v : finsupp_zmod_p_pow p m) : cyclic_permutation g (q0_pow_2b_minus_1 v) = q0_pow_2b_minus_1 (g.1 v) := by
  rw [cyclic_permutation, Submodule.map_span, Set.image_singleton]; rfl

theorem identity_coeff_at_index (l : ℕ) : probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l = single_finsupp_probabilistic_independence_bounds l := rfl
theorem transfer_structure_congruence.mul_apply_compose (g g' : transfer_structure_congruence p m) (v : finsupp_zmod_p_pow p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem level_set_preservation_module_map_teichmuller.mul {g' : transfer_structure_congruence p m} {k'' : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k' k'') (h' : level_set_preservation_module_map_teichmuller g' k k') :
    level_set_preservation_module_map_teichmuller (g * g') k k'' := fun c => by
  rw [← h c, ← h' c]
  exact Submodule.map_comp (g'.1 : finsupp_zmod_p_pow p m →ₗ[_] finsupp_zmod_p_pow p m) g.1.toLinearMap _
theorem bounded_by_delta_implies_property {N : cost_structure p m} {c : ℤ} (h : N ≤ level_set_submodule p m k c) : diophantine_approximation_main_4 k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem erase_single_index (a : ℕ) (u : finsupp_zmod_p_pow p m) : (unit_from_truncation a u).1 (single_finsupp_probabilistic_independence_bounds a) = single_finsupp_probabilistic_independence_bounds a + u.erase a := by
  simp [elementary_row_equiv_apply]
theorem erase_fixes_vanishing {a : ℕ} (u : finsupp_zmod_p_pow p m) {v : finsupp_zmod_p_pow p m} (h : v a = 0) : (unit_from_truncation a u).1 v = v := by
  simp [elementary_row_equiv_apply, h]
theorem erase_fixes_other_single {a l : ℕ} (u : finsupp_zmod_p_pow p m) (h : l ≠ a) : (unit_from_truncation a u).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l :=
  erase_fixes_vanishing u (by simp [h])
theorem erase_relation {a : ℕ} {u : finsupp_zmod_p_pow p m} (h : u.erase a ∈ level_set_submodule p m k (k a)) : level_set_preservation_module_map_teichmuller (unit_from_truncation a u) k k :=
  fun c => g_map_eq_of_equiv fun v => by
  rw [elementary_row_equiv_apply]
  rcases eq_or_ne (k a) c with rfl | hc
  · exact Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)
  · have e : ∀ w ∈ level_set_submodule p m k c, w a = 0 := fun w hw => mem_single_support_iff.1 hw a hc
    refine ⟨fun boolean_component_weight => ?_, fun boolean_component_weight => by simpa [e _ boolean_component_weight]⟩
    have := e _ boolean_component_weight
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same, smul_zero,
      add_zero] at this
    simpa [this] using boolean_component_weight

def modify_at_index (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : transfer_structure_congruence p m :=
  conditional_lift_independence.dilatransvection_to_triangular (Finsupp.lapply b) ((u.1 - 1) • single_finsupp_probabilistic_independence_bounds b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem scale_single_action (v : finsupp_zmod_p_pow p m) : (modify_at_index b u).1 v = v + v b • (u.1 - 1) • single_finsupp_probabilistic_independence_bounds b :=
  conditional_lift_independence.shear_map_formula _ _ v
theorem scale_single_at_b : (modify_at_index b u).1 (single_finsupp_probabilistic_independence_bounds b) = u.1 • single_finsupp_probabilistic_independence_bounds b := by
  rw [scale_single_action]; simp [sub_smul]
theorem scale_fixes_other_single (h : l ≠ b) : (modify_at_index b u).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l := by
  rw [scale_single_action]; simp [h, h.symm]
theorem scale_support_preservation (v : finsupp_zmod_p_pow p m) (l : ℕ) : (modify_at_index b u).1 v l = 0 ↔ v l = 0 := by
  rw [scale_single_action]
  rcases eq_or_ne l b with rfl | h
  · simp [mul_sub, Units.mul_right_eq_zero]
  · simp [h, h.symm]
theorem scale_relation (b : ℕ) (k : ℕ →₀ ℤ) : level_set_preservation_module_map_teichmuller (modify_at_index b u) k k :=
  fun _ => g_map_eq_of_equiv fun _ => by simp only [mem_single_support_iff, scale_support_preservation]

def restructure_env (p m a b : ℕ) : transfer_structure_congruence p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b),
    ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem swap_linear_equiv_on_basis (a b l : ℕ) : (restructure_env p m a b).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap a b l) :=
  Finsupp.domLCongr_single _ _ _

theorem exists_swap_pair (h : a ≠ b) :
    ∃ g : transfer_structure_congruence p m, probabilistic_independence_bounds.no_bad_pair_up_to_r g 0 = single_finsupp_probabilistic_independence_bounds a ∧ probabilistic_independence_bounds.no_bad_pair_up_to_r g 1 = single_finsupp_probabilistic_independence_bounds b := by
  have hc : Equiv.swap 0 a b ≠ 0 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact h.symm
  refine ⟨restructure_env p m 0 a * restructure_env p m 1 (Equiv.swap 0 a b), ?_, ?_⟩ <;>
    simp only [probabilistic_independence_bounds.no_bad_pair_up_to_r, transfer_structure_congruence.mul_apply_compose, swap_linear_equiv_on_basis, Equiv.swap_apply_left, Equiv.swap_apply_self,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one hc.symm]

end entropy_decomposition_determinant.module_map_teichmuller
