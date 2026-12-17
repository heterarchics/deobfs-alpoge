module

public import Proofs.tensor_balance_index
public import Proofs.entropy_valuation_growth
import Proofs.coloring_divisibility

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem sum_exchange {ι : Type} [Fintype ι] [DecidableEq ι] (B : transcendence_data_transcendence_height_bounds_2 g → ι → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => ∑ i, B s i) = ∑ i : transcendence_data_transcendence_height_bounds_2 g → ι, tensor_product_sum fun s => B s (i s) :=
  polynomial_data_structure.sum_exchange B
theorem integral_bound_product (B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) (x) : |(tensor_product_sum B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  polynomial_data_structure.integral_bound_product B x
theorem convex_bound_integral {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) (B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) (Φ : joint_entropy_with_auxiliary g → P) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (tensor_product_sum B) (Φ ∘ contract_triple_to_pair)) ≤ ∑ s, F.val (mk_valuation_data_entropy_decomposition_determinant (B s) (Φ ∘ expand_pair_to_triple s)) :=
  polynomial_data_structure.convex_bound_integral F B Φ

variable (L : Fin 3 → (augmented_label → Q) → ℚ)

theorem symmetric_function_partial_sum (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    conv_finset_prod_bound L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * lower_step_map L k τ M z :=
  polynomial_data_structure.symmetric_function_partial_sum L τ hμ z
theorem agreement_off_support_implies_equal (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : augmented_label → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : lower_step_map L k τ M z = lower_step_map L k τ M z' :=
  polynomial_data_structure.agreement_off_support_implies_equal L τ M h

theorem three_term_max_bound {e b : ℝ} (h : matrix_split_data L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (weighted_family g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * power_2 j (random_matrix_product_filter g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ eval_with_bound g k j A A', (indexed_mul (X := fun _ _ => Fin k → Q) (fun i => transport_object L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  polynomial_data_structure.three_term_max_bound h g k j A A' θ

theorem reindexing_of_multivariate_polynomial [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : weighted_family (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : weighted_family a → Fin n → Q,
      power_2 n (random_matrix_product_filter a Q) x = power_2 j (random_matrix_product_filter (a * h) (Fin k → Q)) fun e => r e (x (edge_div_nat_map e)) :=
  polynomial_data_structure.reindexing_of_multivariate_polynomial hn

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
