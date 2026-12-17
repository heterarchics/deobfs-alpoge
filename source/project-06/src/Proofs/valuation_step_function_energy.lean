module

public import Proofs.empty_module_14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

def step_function_bounded_support_probabilistic_independence_bounds {L : Type*} [valued_complete_lattice L] (z : step_function_structure_entropy_decomposition_determinant L) (R : ℝ) : Prop := z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def step_function_periodic_bounded {L : Type*} [valued_complete_lattice L] (z : step_function_structure_entropy_decomposition_determinant L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ step_function_bounded_support_probabilistic_independence_bounds z R

variable {K : Type} [Field K] [Infinite K]

structure valuation_extension_structure (M : finite_strict_complete_distance.{0} K) (hM : M.top_val = 1) where
  S : Type
  [rk : valued_complete_lattice S]
  top_val_eq_one : top_val S = 1
  ev : K → S →o M.Sub Unit
  x1_val_eq : ∀ s x, val (ev s x) = val x
  ev_spec_iso_inv_eq_ring_hom : ∀ s, ev s ⊤ = ⊤
  card_le_pow_self : BoundedLatticeHom (M.Sub Unit) S
  ev_nat_seq_eq : ∀ s U, ev s (card_le_pow_self U) = U
  dg : S → ℝ≥0∞
  norm_of_trivial_submodule : ∀ U, dg (card_le_pow_self U) = 0
  limit_bound : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞), Tendsto (fun i => valued_lattice.join_meet_val_diff (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤ dg x + dg y
  push : ∀ φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2, (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧ (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : matrix_step_filtration_foundations.atlas_data_structure M k), ∃ h : step_function_structure_entropy_decomposition_determinant S,
    (∀ s a, ev s (h.step a) = ((D.h hM).ef (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).sup_value ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) →
      (∀ v, D.g v = matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) h
attribute [instance] valuation_extension_structure.rk

namespace valuation_extension_structure
variable {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : valuation_extension_structure M hM)
def eval_at_point_integrated_degree_energy (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : M.F := step_function_structure_entropy_decomposition_determinant.ball_map (L.ev s) (L.x1_val_eq s) (L.ev_spec_iso_inv_eq_ring_hom s) ξ
def integrated_degree (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem sub_unit_val_preserved (U : M.Sub Unit) : val (L.card_le_pow_self U) = val U := by rw [← L.x1_val_eq 0, L.ev_nat_seq_eq]
def lift_to_step_function (x : M.F) : step_function_structure_entropy_decomposition_determinant L.S :=
  step_function_structure_entropy_decomposition_determinant.ball_map (⟨L.card_le_pow_self, OrderHomClass.mono L.card_le_pow_self⟩ : M.Sub Unit →o L.S) L.sub_unit_val_preserved L.card_le_pow_self.map_top' x
variable {ι : Type} [Fintype ι]
def quadratic_energy_functional (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) ^ 2) / 2 + ϑ * (L.integrated_degree ξ).toReal
def linear_energy_functional (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ :=
  (𝔼 i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)) - ϑ * (L.integrated_degree ξ).toReal
def quadratic_energy_minimizer (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : Prop :=
  L.integrated_degree ξ ≠ ∞ ∧ ∀ ζ, L.integrated_degree ζ ≠ ∞ → L.quadratic_energy_functional ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.quadratic_energy_functional ν ϑ z ζ
end valuation_extension_structure

open Classical in
def ultraproduct_transfer_framework {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end entropy_decomposition_determinant.probabilistic_independence_bounds
