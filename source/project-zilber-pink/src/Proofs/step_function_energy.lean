module

public import Proofs.empty_module_17

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

def step_function_threshold_probabilistic_independence_bounds {L : Type*} [valued_complete_lattice L] (z : step_function_structure_entropy_decomposition_determinant L) (R : ℝ) : Prop :=
  z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def step_function_periodic_bounded {L : Type*} [valued_complete_lattice L] (z : step_function_structure_entropy_decomposition_determinant L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ step_function_threshold_probabilistic_independence_bounds z R

variable {K : Type} [Field K] [Infinite K]

structure term_znkbkc (M : finite_strict_complete_distance.{0} K) (hM : M.lift_sum_formula = 1) where
  S : Type
  [rk : valued_complete_lattice S]
  top_val_eq_one : lift_sum_formula S = 1
  ev : K → S →o M.Sub Unit
  elem_val_eq : ∀ s x, val (ev s x) = val x
  ev_spec_iso_inv_eq_ring_hom : ∀ s, ev s ⊤ = ⊤
  ring_hom_agreement_on_vanishing_elements : BoundedLatticeHom (M.Sub Unit) S
  ev_nat_seq_eq : ∀ s U, ev s (ring_hom_agreement_on_vanishing_elements U) = U
  dg : S → ℝ≥0∞
  degree_zero_membership : ∀ U, dg (ring_hom_agreement_on_vanishing_elements U) = 0
  volume_le_of_limit : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞),
    Tendsto (fun i => valued_lattice.D1_lt_d (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤
      dg x + dg y
  push : ∀ φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4,
    (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := M) (φ.app ι A) = finite_strict_complete_distance.theta_log_map A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧
      (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k), ∃ h : step_function_structure_entropy_decomposition_determinant S,
    (∀ s a, ev s (h.step a) = ((D.h hM).box_sum_over_finite_set (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).digit_weighted_with_piecewise_gamma ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) →
      (∀ v, D.g v = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv x) h
attribute [instance] term_znkbkc.rk

namespace term_znkbkc
variable {M : finite_strict_complete_distance.{0} K} {hM : M.lift_sum_formula = 1} (L : term_znkbkc M hM)
def eval_at_point_integrated_degree_energy (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : M.F := step_function_structure_entropy_decomposition_determinant.map_step_function (L.ev s) (L.elem_val_eq s) (L.ev_spec_iso_inv_eq_ring_hom s) ξ
def integrated_degree (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem val_embed_sub_unit (U : M.Sub Unit) : val (L.ring_hom_agreement_on_vanishing_elements U) = val U := by
  rw [← L.elem_val_eq 0, L.ev_nat_seq_eq]
def lift_to_step_function (x : M.F) : step_function_structure_entropy_decomposition_determinant L.S :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (⟨L.ring_hom_agreement_on_vanishing_elements, OrderHomClass.mono L.ring_hom_agreement_on_vanishing_elements⟩ : M.Sub Unit →o L.S) L.val_embed_sub_unit L.ring_hom_agreement_on_vanishing_elements.map_top' x
variable {ι : Type} [Fintype ι]
def commutant_of_J (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) ^ 2) / 2 + ϑ * (L.integrated_degree ξ).toReal
def linear_energy_functional (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ :=
  (𝔼 i, fin_sum_inclusion (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)) - ϑ * (L.integrated_degree ξ).toReal
def quadratic_energy_minimizer (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : Prop :=
  L.integrated_degree ξ ≠ ∞ ∧ ∀ ζ, L.integrated_degree ζ ≠ ∞ → L.commutant_of_J ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.commutant_of_J ν ϑ z ζ
end term_znkbkc

open Classical in
def ultraproduct_transfer_framework {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end entropy_decomposition_determinant.probabilistic_independence_bounds
