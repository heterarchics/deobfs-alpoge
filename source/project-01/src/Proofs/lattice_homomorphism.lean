module

public import Proofs.lipschitz_extension_lattice
import Proofs.gl_twist_filtration_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace iteration_data
set_option linter.unusedSectionVars false
section Hom
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A)
include hφ in
theorem map_via_natural_transformation (x : iteration_data Λ M) : approximable_matrix_step_filtration_foundations Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, gl_twist_ring_hom_communication.convergence_preserved_under_ring_hom φ hφ h⟩
def hom : iteration_data Λ M →o iteration_data Λ N := ⟨fun x => ⟨_, map_via_natural_transformation φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem hom_preserves_val_complete_lattice_valuation_rank_2 (x : iteration_data Λ M) : val (hom φ hφ x) = val x := hφ _
theorem hom_maps_top_to_top : hom φ hφ (⊤ : iteration_data Λ M) = ⊤ :=
  iteration_data.ext fun s => (congrArg (φ.app Unit) (top_eval_is_top_complete_lattice_valuation_rank_2 s)).trans (φ.hom_map_top_hom_submodule_lattice_action_2.trans (top_eval_is_top_complete_lattice_valuation_rank_2 s).symm)
theorem hom_preserves_meet_complete_lattice_valuation_rank_2 (x y : iteration_data Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine valued_lattice.val_antisymm ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [hom_preserves_val_complete_lattice_valuation_rank_2]
  exact tendsto_nhds_unique (tendsto_inf_of_pair _ _)
    ((tendsto_inf_of_pair x y).congr fun s => ((congrArg val (φ.hom_map_inf_hom_submodule_lattice_action_2 _ _)).symm.trans (hφ _)).symm)
theorem hom_preserves_join_complete_lattice_valuation_rank_2 (x y : iteration_data Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (valued_lattice.val_antisymm ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := valued_lattice.val_add_lattice (hom φ hφ x) (hom φ hφ y)
  rw [← hom_preserves_meet_complete_lattice_valuation_rank_2, hom_preserves_val_complete_lattice_valuation_rank_2, hom_preserves_val_complete_lattice_valuation_rank_2, hom_preserves_val_complete_lattice_valuation_rank_2] at this
  rw [hom_preserves_val_complete_lattice_valuation_rank_2]
  linarith [valued_lattice.val_add_lattice x y]
theorem hom_decreases_rank (x : iteration_data Λ M) : bound_sum_involving_T6 (hom φ hφ x) ≤ bound_sum_involving_T6 x :=
  gl_twist_ring_hom_communication.val_le_from_approximation fun _ _ 𝔟 h => ⟨_, gl_twist_ring_hom_communication.convergence_preserved_under_ring_hom φ hφ h, (𝔟.hom_preserves_invariants φ hφ).2.2.le⟩
private theorem gen_hom_compat (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_invariants φ hφ).2.1.2 h) :=
  iteration_data.ext fun s => (gl_twist_ring_hom_communication.at_commutes_with_ring_hom φ hφ 𝔟 f s).symm
theorem eval_invariant_under_hom (s : OnePoint K) (z : M.F) (x : iteration_data Λ M) : congruence_bound s (finite_strict_complete_distance.cone_maps_to_cone φ hφ z) (hom φ hφ x) = congruence_bound s z x := by
  simpa using gl_twist_ring_hom_communication.monotone_map_preserves_evaluation (hom φ hφ).monotone (hom_preserves_val_complete_lattice_valuation_rank_2 φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [gen_hom_compat, lipschitz_extension_eval, gl_twist_ring_hom_communication.commutes_with_ring_hom_gl_twist_ring_hom_communication, one_mul]) x
end Hom
section term_gxugwy
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem scalar_twist_preserves_complete_lattice_valuation_rank_2 (x : iteration_data Λ M) : approximable_matrix_step_filtration_foundations Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, gl_twist_ring_hom_communication.convergence_under_gl_twist γ h⟩
def scalar_twist_def (x : iteration_data Λ M) : iteration_data Λ M := ⟨fun s => x.1 (γ • s), scalar_twist_preserves_complete_lattice_valuation_rank_2 γ x⟩
def F_gl_action_compat : iteration_data Λ M ≃o iteration_data Λ M where
  toFun := scalar_twist_def γ
  invFun := scalar_twist_def γ⁻¹
  left_inv x := iteration_data.ext fun s => by simp [scalar_twist_def]
  right_inv x := iteration_data.ext fun s => by simp [scalar_twist_def]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (γ⁻¹ • s)
    simpa [scalar_twist_def] using this, fun h s => h _⟩
theorem scalar_twist_preserves_val (x : iteration_data Λ M) : val (F_gl_action_compat γ x) = val x := x1_val_eq _ x
theorem scalar_twist_preserves_complete_lattice_valuation_rank_3 (x : iteration_data Λ M) : bound_sum_involving_T6 (F_gl_action_compat γ x) = bound_sum_involving_T6 x := by
  have le : ∀ (γ : GL (Fin 2) K) (x : iteration_data Λ M), bound_sum_involving_T6 (F_gl_action_compat γ x) ≤ bound_sum_involving_T6 x := fun γ x =>
    gl_twist_ring_hom_communication.val_le_from_approximation fun _ _ 𝔟 h => ⟨_, gl_twist_ring_hom_communication.convergence_under_gl_twist γ h, (𝔟.gl_preserves_invariants _).2.2.le⟩
  exact (le γ x).antisymm ((congrArg bound_sum_involving_T6 ((F_gl_action_compat γ).left_inv x)).ge.trans (le γ⁻¹ _))
theorem scalar_twist_shifts (s : OnePoint K) (z : M.F) (x : iteration_data Λ M) : congruence_bound s z (F_gl_action_compat γ x) = congruence_bound (γ • s) z x := by
  refine (gl_twist_ring_hom_communication.monotone_map_preserves_evaluation (F_gl_action_compat γ).monotone (scalar_twist_preserves_val γ) zero_le_one (fun f 𝔟 h => ?_) x).trans (one_mul _)
  have e : F_gl_action_compat γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.F_gl_action_compat (gl_twist_ring_hom_communication.scale_lattice_mod_M Λ f γ)) ((𝔟.gl_preserves_invariants _).2.1.2 h) :=
    iteration_data.ext fun s => (gl_twist_ring_hom_communication.at_twisted_gl_identity γ 𝔟 f s).symm
  rw [e, lipschitz_extension_eval, gl_twist_ring_hom_communication.gl_twist_identity, one_mul]
end term_gxugwy
theorem shift_up_preserves_boundedness (x : iteration_data Λ M) : approximable_matrix_step_filtration_foundations Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, gl_twist_ring_hom_communication.approx_preserved_under_up_map h⟩
theorem shift_down_preserves_boundedness (x : iteration_data Λ M) : approximable_matrix_step_filtration_foundations Λ fun s => x.1 (Λ.exists_root_extending_independent_tuple 1 s) := fun ε hε =>
  let ⟨_, 𝔟, h⟩ := x.2 ε hε
  ⟨_, 𝔟, gl_twist_ring_hom_communication.w_condition_power_implies_base h⟩
def shift_up (x : iteration_data Λ M) : iteration_data Λ M := ⟨fun s => x.1 (Λ.up 1 s), shift_up_preserves_boundedness x⟩
def shift_down (x : iteration_data Λ M) : iteration_data Λ M := ⟨fun s => x.1 (Λ.exists_root_extending_independent_tuple 1 s), shift_down_preserves_boundedness x⟩
def iterated_frobenius : iteration_data Λ M ≃o iteration_data Λ M where
  toFun := shift_up
  invFun := shift_down
  left_inv x := iteration_data.ext fun s => by simp [shift_up, shift_down, chain_threshold_structure.up_down_id_one_point]
  right_inv x := iteration_data.ext fun s => by simp [shift_up, shift_down, chain_threshold_structure.down_up_id_one_point]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (Λ.exists_root_extending_independent_tuple 1 s)
    simpa [shift_up, chain_threshold_structure.up_down_id_one_point] using this, fun h s => h _⟩
theorem shift_or_apply (x : iteration_data Λ M) (s : OnePoint K) : (iterated_frobenius x).1 s = x.1 (Λ.up 1 s) := rfl
theorem shift_or_preserves_val (x : iteration_data Λ M) : val (iterated_frobenius x) = val x := x1_val_eq _ x
theorem shift_or_scales (x : iteration_data Λ M) : bound_sum_involving_T6 (iterated_frobenius x) = Λ.q * bound_sum_involving_T6 x := by
  rw [← one_mul (bound_sum_involving_T6 (iterated_frobenius x)), ← Nat.cast_one]
  refine le_antisymm (gl_twist_ring_hom_communication.val_inequality_from_approximation one_ne_zero Λ.q_pos.ne' fun ε f 𝔟 h => ⟨f, _, gl_twist_ring_hom_communication.approx_preserved_under_up_map h, ?_⟩)
    (gl_twist_ring_hom_communication.val_inequality_from_approximation Λ.q_pos.ne' one_ne_zero fun ε f 𝔟 h => ⟨f + 1, 𝔟, ?_, ?_⟩)
  · rw [(𝔟.pull_scales Λ).2.2, Nat.cast_one, one_mul, mul_div_assoc]
  · simpa only [shift_or_apply, chain_threshold_structure.up_down_id_one_point] using gl_twist_ring_hom_communication.w_condition_power_implies_base h
  · rw [gl_twist_ring_hom_communication.q_ratio_identity, Nat.cast_one, one_mul]
private theorem shift_or_commutes_with_gen (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    iterated_frobenius (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull_scales Λ).2.1.2 h) :=
  iteration_data.ext fun s => (gl_twist_ring_hom_communication.pull_at_identity 𝔟 f s).symm
theorem shift_scaling_complete_lattice_valuation_rank (s : OnePoint K) (z : M.F) (x : iteration_data Λ M) :
    congruence_bound s ((Λ.q : ℝ≥0) • z) (iterated_frobenius x) = Λ.q * congruence_bound (Λ.up 1 s) z x :=
  gl_twist_ring_hom_communication.monotone_map_preserves_evaluation iterated_frobenius.monotone shift_or_preserves_val Λ.q.cast_nonneg (fun f 𝔟 h => by rw [shift_or_commutes_with_gen, lipschitz_extension_eval, gl_twist_ring_hom_communication.pull_succ_eq]) x
section submodule_morphism
variable {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N)
theorem morphism_preserves_relation : ∃ F : iteration_data Λ M →o iteration_data Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => valued_lattice.discr_abs_ge_one ((F x).1 s) (d.subring_of_pairs Unit (x.1 s))) cofinite (𝓝 0) := by
  choose F hF using gl_twist_ring_hom_communication.exists_approximating_sequence_gl_twist_ring_hom_communication (Λ := Λ) d
  refine ⟨⟨F, fun x y h => gl_twist_ring_hom_communication.le_of_dominated_error (hF x) (hF y) fun s => (d.subring_of_pairs Unit).monotone (h s)⟩,
    fun x => gl_twist_ring_hom_communication.val_from_constant_error_bound (hF x) fun s => (d.length_preserved_by_graded Unit _).trans (x1_val_eq s x),
    gl_twist_ring_hom_communication.eq_of_same_error_bound (hF ⊤) ?_, hF⟩
  simp only [top_eval_is_top_complete_lattice_valuation_rank_2, d.map_top_is_top, valued_lattice.dist_self_eq_zero_modular_lattice_metric, tendsto_const_nhds]
def map_gen_x : iteration_data Λ M →o iteration_data Λ N := (morphism_preserves_relation d).choose
theorem chosen_map_preserves_val (x : iteration_data Λ M) : val (map_gen_x d x) = val x := (morphism_preserves_relation d).choose_spec.1 x
theorem chosen_map_sends_top_to_top : map_gen_x d (⊤ : iteration_data Λ M) = ⊤ := (morphism_preserves_relation d).choose_spec.2.1
theorem chosen_map_tendsto_zero (x : iteration_data Λ M) :
    Tendsto (fun s => valued_lattice.discr_abs_ge_one ((map_gen_x d x).1 s) (d.subring_of_pairs Unit (x.1 s))) cofinite (𝓝 0) :=
  (morphism_preserves_relation d).choose_spec.2.2 x
theorem chosen_map_commutes_with_gen (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    map_gen_x d (gen Λ f 𝔟 h) = gen Λ f (𝔟.map_gen_x d) (𝔟.dilation_properties d h).1 :=
  gl_twist_ring_hom_communication.eq_of_same_error_bound (chosen_map_tendsto_zero d _) (gl_twist_ring_hom_communication.approximation_error_tends_to_zero_gl_twist_ring_hom_communication d h f)
theorem valuation_of_d_map_le_self (x : iteration_data Λ M) : bound_sum_involving_T6 (map_gen_x d x) ≤ bound_sum_involving_T6 x := by
  refine gl_twist_ring_hom_communication.val_le_from_approximation fun ε f 𝔟 h => ?_
  obtain ⟨fin, -, le, -⟩ := 𝔟.dilation_properties d h.1
  have of_target := (dist_le_iff_pointwise x (gen Λ f 𝔟 h.1) ε).2 h.2
  have valuation_inequality_via_constant_substitution := (valued_lattice.sub_map_distance_le (map_gen_x d).monotone (chosen_map_preserves_val d) x (gen Λ f 𝔟 h.1)).trans of_target
  rw [chosen_map_commutes_with_gen] at valuation_inequality_via_constant_substitution
  exact ⟨𝔟.map_gen_x d, ⟨fin, (dist_le_iff_pointwise (map_gen_x d x) (gen Λ f _ fin) ε).1 valuation_inequality_via_constant_substitution⟩, le⟩
end submodule_morphism
end iteration_data
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
