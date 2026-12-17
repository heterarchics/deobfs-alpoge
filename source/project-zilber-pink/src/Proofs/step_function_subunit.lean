module
public import Proofs.lattice_truncation
public import Proofs.canonical_pair_filter_map

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def truncate_sequence_matrix_step_filtration_foundations (z : M.F) (q : ℕ) : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) := pi_submodule fun i : Fin q => z.translate_step (i : ℕ)
def reverse_window_sequence (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := singletons_iInf fun i : Fin (2 * R) => z.step (R - i)

namespace integral_element_structure
variable (𝔟 : integral_element_structure M)
def local_energy_density (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  finite_strict_complete_distance.theta_log_map (M := M) (𝔟.cons_vector g (2 * R) ⊓ reverse_window_sequence z R) - R * 𝔟.rank_in_subset
def derivation_image (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (fin_sum_inclusion (truncate_sequence_matrix_step_filtration_foundations z q) (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.cons_vector g q)) - fin_sum_inclusion (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.cons_vector g q))) / q
def div_nat_map (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.cons_vector g (2 * R + 1) ⊓ singletons_iInf fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (submodule_finite_support_basis K _ j) ⊔ z.step (R - j + 1)
end integral_element_structure

def integral_element_structure.proj_map_x (𝔟 : integral_element_structure M) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.div_nat_map g c.z c.R j ⊓ c.z'.step (j - c.R)

structure step_function_structure_matrix_step_filtration_foundations (M : finite_strict_complete_distance.{0} K) where
  step : ℝ → integral_element_structure M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).bdd_above_condition
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = integral_element_structure.const ⊤
  high : ∃ a, step a = integral_element_structure.const ⊥

namespace step_function_structure_matrix_step_filtration_foundations
variable (c c' : step_function_structure_matrix_step_filtration_foundations M)
theorem monotone_map_preserves_step {L : Type*} [valued_complete_lattice L] (f : integral_element_structure M → L) (hf : Monotone f) (ht : f (integral_element_structure.const ⊤) = ⊤)
    (hb : f (integral_element_structure.const ⊥) = ⊥) : step_function_props fun a => f (c.step a) := by
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  refine step_function_props.monotone_bounded_in_class (hf.comp_antitone c.anti) (fun a => ?_) ⟨a₀, by simp only [h₀, ht]⟩
    ⟨a₁, by simp only [h₁, hb]⟩
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun s hs => congrArg f (h s hs)⟩
theorem step_is (p : K × K) : step_function_props fun a => (c.step a).box_sum_over_finite_set p :=
  c.monotone_map_preserves_step (integral_element_structure.box_sum_over_finite_set · p) (fun _ _ h => integral_element_structure.monotone_in_height_filtration_winding_number_lattice h p) (integral_element_structure.const_eq_set _ p) (integral_element_structure.const_eq_set _ p)
def box_sum_over_finite_set (p : K × K) : M.F := (c.step_is p).to_module_map
theorem step_matrix_action_is (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : step_function_props fun a => (c.step a).cons_vector g q :=
  c.monotone_map_preserves_step (integral_element_structure.cons_vector · g q) (fun _ _ h => integral_element_structure.monotone_in_lattice_order h g q) (by rw [integral_element_structure.const_theta_identity _ hg, pi_map_top])
    (by rw [integral_element_structure.const_theta_identity _ hg, pi_bot_x])
def cons_vector (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) := (c.step_matrix_action_is g hg q).to_module_map
def digit_weighted_with_piecewise_gamma : ℝ := ∫ a, (c.step a).digit_weighted_with_piecewise_gamma
def cofinite_limit_distance : ℝ := limUnder cofinite fun s : K => fin_sum_inclusion (c.box_sum_over_finite_set (s, 1)) (c'.box_sum_over_finite_set (s, 1))
def sqrt_combined_distance : ℝ := √(c.cofinite_limit_distance c + c'.cofinite_limit_distance c' - 2 * c.cofinite_limit_distance c')
def local_energy_density (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).local_energy_density g z R - if a < 0 then z.step_mean else 0)
def derivation_image (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).derivation_image g z - if a < 0 then z.step_mean else 0)
end step_function_structure_matrix_step_filtration_foundations

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
