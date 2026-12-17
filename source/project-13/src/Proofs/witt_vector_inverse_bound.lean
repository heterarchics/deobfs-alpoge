import Proofs.valuation_rigidity_diophantine
import Proofs.bounded_height_growth_framework

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.shift_invariance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def inverse_coefficient_bound : Prop := ∀ {ι : Type} (c : ℕ) (derivation_structure_standard_etale_charts : WittVector p (witt_mv_polynomial K n ι)), 0 < n →
    derivation_structure_standard_etale_charts.coeff 0 ≠ 0 →
  (∀ j < n, derivation_structure_standard_etale_charts.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (witt_mv_polynomial K n ι)), WittVector.map (algebraMap _ _) derivation_structure_standard_etale_charts * E = 1 →
      ∀ j < n,
    ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (derivation_structure_standard_etale_charts.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end

end bounded_height_framework.height_bound_implications.shift_invariance_bounds

end

end

section

noncomputable section
namespace bounded_height_framework
open height_bound_monomial_system

theorem problem_data.representable.mono {T : problem_data} {J₀ Q J₁ Q₁ : ℕ} (h : T.representable J₀ Q) (left_kernel_of_one_minus_eps : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.representable J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 left_kernel_of_one_minus_eps) hJ') y
      ⟨hy.zero, hy.adm, fun v boolean_component_weight l => le_trans ?_ (hy.small v boolean_component_weight l), hy.wt, hy.index_to_variable⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

end bounded_height_framework

end

end
