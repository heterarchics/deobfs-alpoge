module
public import Proofs.derivation_extension_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
open NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.main_implication_framework bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open Fintype (card)

def derivation_wronskian_ratio_adjugate_derivation_axiom_system {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s)
    (f : M) : M :=
  wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ b f) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ

def valuation_integrality_condition_adjugate_derivation_axiom_system {M : Type} [Field M] (O : ValuationSubring M) (strict : Prop) (r f : M) : Prop :=
  O.valuation r ≤ 1 ∧ (strict → O.valuation f = 1 → O.valuation r < 1)

variable (G H : ℕ → ℕ)

def alg_closed_valuation_transfer : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g s : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), (∀ q : ℚ, (q : E.K) ∈ O) →
  E.good_tuple_structure_truncated_gauge_approximation g c → wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 → ∀ strict : Prop,
  (∀ f ∈ gen c, bounded_dependence_with_constant (G g) E.y f → valuation_integrality_condition_adjugate_derivation_axiom_system O strict (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f) f) →
    ∀ x, IsAlgebraic (gen c) x → bounded_dependence_with_constant g E.y x → valuation_integrality_condition_adjugate_derivation_axiom_system O strict (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x) x

def alg_closure_valuation_transfer : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.good_tuple_structure_truncated_gauge_approximation g c → wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 →
  ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → ∀ strict : Prop,
  (∀ f ∈ gen c, bounded_dependence_with_constant (G g) E.y f →
    valuation_integrality_condition_adjugate_derivation_axiom_system O strict (algebraMap E.K _ (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)) (algebraMap E.K _ f)) →
    ∀ x, IsAlgebraic (gen c) x → bounded_dependence_with_constant g E.y x →
      valuation_integrality_condition_adjugate_derivation_axiom_system O strict (algebraMap E.K _ (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) (algebraMap E.K _ x)

def wronskian_height_bound : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g s : ℕ) (D : Fin s → Derivation ℚ E.K E.K) (u : Fin s → E.K),
  card E.τ ≤ g → s ≤ g → (∀ a i, bounded_dependence_with_constant g E.y (D a (E.y i))) → (∀ a, bounded_dependence_with_constant g E.y (u a)) →
    bounded_dependence_with_constant (G g) E.y (wronskian_determinant_diophantine_approximation_framework_2_2 D u) ∧ bounded_dependence_with_constant (G g) E.y (wronskian_determinant_diophantine_approximation_framework_2_2 D u)⁻¹

def schwarz_lemma_core_existence : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K)
  (τ₀ : Fin s → E.K), E.good_tuple_structure_truncated_gauge_approximation g c → s ≤ g → (∀ a i, bounded_dependence_with_constant g E.y (D a (E.y i))) →
  (∀ a, τ₀ a ∈ gen c ∧ bounded_dependence_with_constant (H g) E.y (τ₀ a)) → ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 E.K F)
  (w : AbsoluteValue F ℝ), exponent_bound_membership (G g) E.y z → z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D τ₀) ≠ 0 →
    ∃ τ : Fin s → E.K, (∀ a, τ a ∈ gen c ∧ bounded_dependence_with_constant (H g) E.y (τ a)) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 ∧
      z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) ≠ 0 ∧ ∀ b, ∀ f ∈ gen c, bounded_dependence_with_constant (H g) E.y f →
        w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)) ≤ 1 ∧
          (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)) < 1)

def schwarz_lemma_algebraic_element_bound : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.good_tuple_structure_truncated_gauge_approximation g c → s ≤ g →
  (∀ a i, bounded_dependence_with_constant g E.y (D a (E.y i))) → (∀ a, τ a ∈ gen c ∧ bounded_dependence_with_constant (H g) E.y (τ a)) → wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 →
  ∀ (F : Type) [Field F] [CharZero F] (z : valuation_data_diophantine_approximation_framework_2 E.K F) (w : AbsoluteValue F ℝ), exponent_bound_membership (G g) E.y z →
  z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) ≠ 0 → (∀ f ∈ gen c, bounded_dependence_with_constant (H g) E.y f → w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)) ≤ 1 ∧
    (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)) < 1)) →
  ∀ x, IsAlgebraic (gen c) x → bounded_dependence_with_constant g E.y x →
    (∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ w (N : F) * w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) ≤ defect_quantity w (G g)) ∧
      (IsNonarchimedean w → w ((G g).factorial : F) = 1 → w (z.val x) = 1 → w (z.val (τ b)) ≠ 1 →
        w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) < 1)

def axiom_a_implication : Prop := ∀ G, derivation_extension_algebraic_approximation_derivation_extension G → alg_closed_valuation_transfer G
def axiom_b_implication : Prop := derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → ∀ G, alg_closed_valuation_transfer G → alg_closure_valuation_transfer G
def axiom_c_fourth_power_property : Prop := ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_complexity_framework.entropy_admissibility G → wronskian_height_bound G^[4]
def axiom_d_twelfth_power_schwarz : Prop := multivariate_valuation_optimization → ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_complexity_framework.entropy_admissibility G → finite_coefficients_bound G → wronskian_height_bound G^[4] → schwarz_lemma_core_existence G^[12] G
def axiom_e_twelfth_power_schwarz_variant : Prop := ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_complexity_framework.entropy_admissibility G → finite_coefficients_bound G → valuation_lower_bound_approximation_derivation_extension G → alg_closure_valuation_transfer G →
  wronskian_height_bound G^[4] → schwarz_lemma_algebraic_element_bound G^[12] G

def main_axiom_conjunction : Prop := axiom_a_implication → axiom_b_implication → axiom_c_fourth_power_property → axiom_d_twelfth_power_schwarz → axiom_e_twelfth_power_schwarz_variant → lift_preserves_property_j_approximation_derivation_extension

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
