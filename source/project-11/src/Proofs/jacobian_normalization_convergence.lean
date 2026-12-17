module

public import Proofs.entropy_decomposition_nonempty_2
public import Proofs.weighted_sum_measure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

def jacobian_polynomial_compatibility (f : functional_on_states_type pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∀ {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (β : κ → ℝ), has_standard_column_property v → (∀ i j, (x i j).is_valid_path (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)), β⟩

structure normalization_structure extends valuation_model_structure_entropy_decomposition_determinant where
  normal : ∀ x x' : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product → ∃ p q r, ∀ a b,
    finite_strict_complete_distance.log_cubed_bound (M := M) ((F x).step a ⊓ (F x').step b) = bivariate_gaussian_probability p q r a b
  jacobian_compat : jacobian_polynomial_compatibility J
  h_jacobian_compat : ∀ ℓ, ℓ.Prime → jacobian_polynomial_compatibility (Δ ℓ)

namespace valuation_model_structure_entropy_decomposition_determinant
variable (P : valuation_model_structure_entropy_decomposition_determinant) (W : ℕ → weighted_finset_structure) (𝒰 : Ultrafilter ℕ)
def convergence_property_convolution_measure_ultrafilter_convergence (J : functional_on_states_type pair_index_type_entropy_decomposition_determinant) (Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ), s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product →
    Tendsto (fun i => P.J (s.map_tuples (W i).frame_sum)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.map_tuples (W i).frame_sum)) 𝒰 (𝓝 (Δ ℓ s))
end valuation_model_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
