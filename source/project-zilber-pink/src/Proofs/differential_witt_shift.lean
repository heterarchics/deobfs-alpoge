module
public import Proofs.operator_submodule_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace differential_shift_bound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem differential_shifts_witt_index {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))}
    (h : P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g) (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    D p K I P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e (g - (e + m + 1) * degree_2 p 1 I) := by
  simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, derivation_product_formula_graded_ideal_witt_constructions, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have total_coeff_degree : degree_2 p 1 L = degree_2 p 1 J + degree_2 p 1 I := by
    have h_const_apply : iterated_power_tower_bounded_height_finiteness p L = iterated_power_tower_bounded_height_finiteness p J + iterated_power_tower_bounded_height_finiteness p I := by simpa using hL
    simp only [weight_one_eval_formula, h_const_apply, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [support_restricted_submodule_graded_ideal_witt_constructions, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [total_coeff_degree]; ring

end differential_shift_bound

open differential_shift_bound in
theorem differential_shifts_witt_index_alias : differential_shift_bound := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ degree_2 p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [intersection_submodule_height_bound_framework_4, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, boolean_component_weight⟩ := hP
  refine ⟨?_, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  · have h := mem_set_div_grade I hd
    rw [mem_closed_sublevel_iff] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := differential_shifts_witt_index (boolean_component_weight v e he positive_definite_lattice_reduction_holds) I
    simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have left_kernel_of_one_minus_eps := h J
    rw [support_restricted_submodule_graded_ideal_witt_constructions, mem_restrictSupport_iff] at left_kernel_of_one_minus_eps ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ left_kernel_of_one_minus_eps ha)
    have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ 2 * (m + 1) * e * degree_2 p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * degree_2 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end bounded_height_framework.height_bound_framework.witt_approximation_core
