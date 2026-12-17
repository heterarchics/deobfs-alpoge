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
  finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.truncation_submodule g (2 * R) ⊓ reverse_window_sequence z R) - R * 𝔟.rank_in_subset
def lipschitz_extension (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q)) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q))) / q
def div_nat_map (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.truncation_submodule g (2 * R + 1) ⊓ singletons_iInf fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (crt_push_filter K _ j) ⊔ z.step (R - j + 1)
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
theorem step_is (p : K × K) : step_function_props fun a => (c.step a).support_pair p :=
  c.monotone_map_preserves_step (integral_element_structure.support_pair · p) (fun _ _ h => integral_element_structure.monotone_in_height_filtration_winding_number_lattice h p) (integral_element_structure.const_eq_set _ p) (integral_element_structure.const_eq_set _ p)
def support_pair (p : K × K) : M.F := (c.step_is p).to_module_map
theorem step_matrix_action_is (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : step_function_props fun a => (c.step a).truncation_submodule g q :=
  c.monotone_map_preserves_step (integral_element_structure.truncation_submodule · g q) (fun _ _ h => integral_element_structure.monotone_in_lattice_order h g q) (by rw [integral_element_structure.const_theta_identity _ hg, pi_map_top])
    (by rw [integral_element_structure.const_theta_identity _ hg, pi_bot_x])
def truncation_submodule (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) := (c.step_matrix_action_is g hg q).to_module_map
def sup_value : ℝ := ∫ a, (c.step a).sup_value
def cofinite_limit_distance : ℝ := limUnder cofinite fun s : K => inner_product_form (c.support_pair (s, 1)) (c'.support_pair (s, 1))
def sqrt_combined_distance : ℝ := √(c.cofinite_limit_distance c + c'.cofinite_limit_distance c' - 2 * c.cofinite_limit_distance c')
def local_energy_density (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).local_energy_density g z R - if a < 0 then z.step_mean else 0)
def lipschitz_extension (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).lipschitz_extension g z - if a < 0 then z.step_mean else 0)
end step_function_structure_matrix_step_filtration_foundations

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
