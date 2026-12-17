import Proofs.schanuel_proposition
import Proofs.field_extension_transfer
import Proofs.height_bound_system
import Proofs.minkowski_bound_properties
import Proofs.rational_approximation_lift

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open bounded_height_framework.V bounded_height_framework.algebraic_number_theory_minkowski NumberField

namespace tower_bound_monotonicity

theorem monotone_in_Q_tower_bound_monotonicity {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : nonzero_element_reduction_property F ι κ n s k Q J) (hQ : Q ≤ Q₁) : nonzero_element_reduction_property F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (height_bound_monomial_system.nonneg_height_bound_monomial_system_2 _)).trans ((h2 i).1.2 a)

end tower_bound_monotonicity

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
