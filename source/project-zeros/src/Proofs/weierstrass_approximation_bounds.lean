module

public import Proofs.tensor_balance_index
public import Proofs.flow_val_entropy_growth
import Proofs.coloring_fiber_expansion

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem sum_exchange {ι : Type} [Fintype ι] [DecidableEq ι] (B : dense_embedding_data g → ι → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => ∑ i, B s i) = ∑ i : dense_embedding_data g → ι, tensor_product_sum fun s => B s (i s) :=
  weighted_homogeneous_ideal_bound.sum_exchange B
theorem product_triangle_inequality_bound (B : dense_embedding_data g → (augmented_label → Q) → ℚ) (x) : |(tensor_product_sum B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  weighted_homogeneous_ideal_bound.product_triangle_inequality_bound B x
theorem convex_functional_product_bound {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) (B : dense_embedding_data g → (augmented_label → Q) → ℚ) (Φ : joint_entropy_with_auxiliary g → P) :
    F.val (mk_problem_instance (tensor_product_sum B) (Φ ∘ contract_triple_to_pair)) ≤ ∑ s, F.val (mk_problem_instance (B s) (Φ ∘ expand_pair_to_triple s)) :=
  weighted_homogeneous_ideal_bound.convex_functional_product_bound F B Φ

variable (L : Fin 3 → (augmented_label → Q) → ℚ)

theorem expand_by_powerset_card (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    tensor_product_bound_product L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * shift_erase L k τ M z :=
  weighted_homogeneous_ideal_bound.expand_by_powerset_card L τ hμ z
theorem restriction_well_defined (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : augmented_label → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : shift_erase L k τ M z = shift_erase L k τ M z' :=
  weighted_homogeneous_ideal_bound.restriction_well_defined L τ M h

theorem flat_product_sum_inequality {e b : ℝ} (h : matrix_split_data L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (weighted_family g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * power_2 j (tensor_balance_indicator_extended g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ phi_from_scaled g k j A A',
          (indexed_mul (X := fun _ _ => Fin k → Q) (fun i => sigma_reindexed_sum L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  weighted_homogeneous_ideal_bound.flat_product_sum_inequality h g k j A A' θ

theorem reindexing_of_multivariate_polynomial [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : weighted_family (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : weighted_family a → Fin n → Q,
      power_2 n (tensor_balance_indicator_extended a Q) x = power_2 j (tensor_balance_indicator_extended (a * h) (Fin k → Q)) fun e => r e (x (reduce_scale e)) :=
  weighted_homogeneous_ideal_bound.reindexing_of_multivariate_polynomial hn

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
