module

public import Proofs.cross_ratio_lattice_bounds
import Proofs.step_integral_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace filtration_step_bounds_pairings
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem step_sum_decomposition_filtration_step_bounds_pairings_2 {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z + (n - R) * finite_strict_complete_distance.log_cubed_bound S = ∑ i ∈ Finset.range n, finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.meet_sum_expansion]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem double_sum_reindex_filtration_step_bounds_pairings_2 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem basis_leq_const_top (𝔟 : integral_element_structure M) : 𝔟 ≤ integral_element_structure.const ⊤ := integral_element_structure.le_iff_forall_b_le.2 fun e => le_top.trans (integral_element_structure.const_top_eval e).ge
theorem const_bot_leq_basis (𝔟 : integral_element_structure M) : integral_element_structure.const ⊥ ≤ 𝔟 := integral_element_structure.le_iff_forall_b_le.2 fun e => (integral_element_structure.const_bot_eval e).le.trans bot_le

private theorem ae_eq_if_nonpos_vs_neg (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrability_step_minus_step_function (c : step_function_structure_matrix_step_filtration_foundations M) (χ : integral_element_structure M → ℝ) (h₀ : χ (integral_element_structure.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (integral_element_structure.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrable_step_minus_indicator_entropy_decomposition_determinant c.anti c.fin (fun a ha => (basis_leq_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (const_bot_leq_basis _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ ae_eq_if_nonpos_vs_neg _))

theorem bilinear_form_integral_formula {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.step a)) y - if a < 0 then y.step_mean else 0) ∧
      inner_product_form x y = ∫ a, (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.step a)) y - if a < 0 then y.step_mean else 0) :=
  ⟨(x.step_difference_integrable_orthogonal_pair_lattice_steps_2 y).congr (EventuallyEq.rfl.sub (ae_eq_if_nonpos_vs_neg _)),
    (x.bilinear_form_integral_formula y).trans (integral_congr_ae (EventuallyEq.rfl.sub (ae_eq_if_nonpos_vs_neg _)))⟩

theorem const_action_eq_pairing {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R)
    (S : M.Sub Unit) : (integral_element_structure.const S).local_energy_density g z R = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z := by
  rw [← integral_element_structure.ergodic_avg_eq_finite_c hg _ hz, integral_element_structure.const_ergodic_avg_eval hg]

theorem pairing_symmetry_filtration_step_bounds_pairings (c c' : step_function_structure_matrix_step_filtration_foundations M) : c.cofinite_limit_distance c' = c'.cofinite_limit_distance c := by simp only [step_function_structure_matrix_step_filtration_foundations.cofinite_limit_distance, dist_symm_normed_cone_structure]

theorem sqrt_upper_bound_filtration_step_bounds_pairings {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end filtration_step_bounds_pairings
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
