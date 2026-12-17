module
public import Proofs.lattice_discriminant_bounds
import Proofs.path_integral_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace filtration_step_bounds_pairings
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem step_sum_decomposition_filtration_step_bounds_pairings_3 {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) z + (n - R) * finite_strict_complete_distance.is_pow_of_succ S = ∑ i ∈ Finset.range n, finite_strict_complete_distance.is_pow_of_succ (M := M) (S ⊓ z.step (R - i)) := by
  have top : ∀ i ∈ Finset.Ico (2 * R) n, finite_strict_complete_distance.is_pow_of_succ (M := M) (S ⊓ z.step (R - i)) = finite_strict_complete_distance.is_pow_of_succ S := fun i hi => by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.meet_val_sum_identity S, Nat.cast_sub hn]
  push_cast; ring

theorem double_sum_reindex_filtration_step_bounds_pairings_3 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

theorem const_le_top (𝔟 : integral_element_structure M) : 𝔟 ≤ integral_element_structure.const ⊤ :=
  integral_element_structure.le_iff_forall_b_le.2 fun _ => by simp [integral_element_structure.const_top_eval]
theorem bot_le_const (𝔟 : integral_element_structure M) : integral_element_structure.const ⊥ ≤ 𝔟 :=
  integral_element_structure.le_iff_forall_b_le.2 fun _ => by simp [integral_element_structure.const_bot_eval_is_bot]
private theorem ae_indicator_nonpos_eq_neg (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

theorem integrable_step_composition_step_composition_integrability_3 (c : step_function_structure_matrix_step_filtration_foundations M) (χ : integral_element_structure M → ℝ) (h₀ : χ (integral_element_structure.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (integral_element_structure.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := And.intro c.low c.high
  have int := integrable_step_minus_boundary_correction c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => le_antisymm (const_le_top _) (hlo ▸ c.anti ha))
    (fun a ha => le_antisymm (hhi ▸ c.anti ha) (bot_le_const _)) χ h₀
  exact h₁ ▸ int.congr (EventuallyEq.rfl.sub (ae_indicator_nonpos_eq_neg _))

theorem pairing_integral_formula_orthogonal_pair_lattice_steps {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) y - if a < 0 then y.step_mean else 0) ∧
      inner_product_form x y = ∫ a, (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) y - if a < 0 then y.step_mean else 0) := by
  have e := EventuallyEq.rfl.sub (ae_indicator_nonpos_eq_neg y.step_mean) (f := fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) y)
  exact ⟨(step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable x y).congr e, (step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps x y).trans (integral_congr_ae e)⟩

theorem const_step_matrix_action {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R)
    (S : M.Sub Unit) : (integral_element_structure.const S).local_energy_density g z R = inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) z := by
  rw [integral_element_structure.local_energy_density, integral_element_structure.const_theta_identity S hg, reverse_window_sequence, pi_map_inf, card_pi_unit_eq_sum, integral_element_structure.const_step_size_eq_norm_S,
    Fin.sum_univ_eq_sum_range (fun i => finite_strict_complete_distance.is_pow_of_succ (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.meet_val_sum_identity S]

theorem symmetric_filtration_step_bounds_pairings (c c' : step_function_structure_matrix_step_filtration_foundations M) : c.cofinite_limit_distance c' = c'.cofinite_limit_distance c := by
  simp only [step_function_structure_matrix_step_filtration_foundations.cofinite_limit_distance, inner_symm_normed_cone_structure]

theorem sqrt_bound_product {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end filtration_step_bounds_pairings
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
