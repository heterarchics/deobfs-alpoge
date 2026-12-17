import Proofs.witt_frobenius_products

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
  entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction MvPolynomial

def eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : valuation_ring_structure p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (factorization_into_roots p dep c l i x) = witt_vector_product_expression c (dep l) (frobenius_iterate p i (z l)) x

def v_poly_map_commutes : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), root_of_unity_product dep c K (int_to_witt_vector p K z) = product_expansion_from_integer_weights p dep c K z

def constant_coeff_preserved_witt_vector_frobenius_product : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : valuation_ring_structure p ι K), c 0 = 1 → constantCoeff (root_of_unity_product dep c K y) = 1

def gen_eval_product_formula : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : valuation_ring_structure p ι K,
      gen dep K ν (root_of_unity_product dep c K y) =
        ev A dep (valuation_ring_structure.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, factorization_into_roots p dep c l i (ν l i))

def linear_map_support_complement_property : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), additive_polynomial_condition p c → ∀ N : ℝ, N ≤ p →
    ∃ π : computable_with_exp_bound K dep →ₗ[K] filtration_dual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : spanning_communicator_condition dep | S (digit_sequence_via_map_domain p a)}).map π =
        dual_annihilator_of_submodule p dep K N (restrictSupport K {a : spanning_communicator_condition dep | ¬ S (iterated_power_tower_bounded_height_finiteness p a)})) ∧
      ∀ (y : valuation_ring_structure p ι K) (B M : Submodule K (computable_with_exp_bound K dep)), B.map π = dual_annihilator_of_submodule p dep K N M →
        (B.map (LinearMap.mulLeft K (root_of_unity_product dep c K y))).map π =
          dual_annihilator_of_submodule p dep K N (M.comap (sqrt_eight_lambda_eta dep K y).toLinearMap)

def frobenius_verschiebung_commute : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : spanning_communicator_condition (shifted_j dep) →₀ E) (ht : multiplicative_homomorphism_structure p K t) (f : A →ₐ[K] E) (T : computable_with_exp_bound A (shifted_j dep)),
    additive_polynomial_condition p c → (∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) → Function.Injective f →
    multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : valuation_ring_structure p (tree_node_tree_pullback_submodule dep) K, f (ev A (shifted_j dep) (valuation_ring_structure.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : tree_node_tree_pullback_submodule dep → ℕ → A) (M : ℕ), partition_block p (fg_implies_finite_span ht f) D n ∧ (∀ β : tree_node_tree_pullback_submodule dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : valuation_ring_structure p (tree_node_tree_pullback_submodule dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobenius_iterate p i (x β))) (n β i))

def support_concentration_of_coefficient : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : smooth_nonvanishing_theta_structure K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ)
  (n : tree_node_tree_pullback_submodule dep → ℕ → A), partition_block p F D n → additive_polynomial_condition p c → ∀ (β : tree_node_tree_pullback_submodule dep) (ξ : WittVector p K),
    witt_product_range c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def product_coefficient_identity_witt_vector_frobenius_product : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : smooth_nonvanishing_theta_structure K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ)
  (n : tree_node_tree_pullback_submodule dep → ℕ → A), partition_block p F D n → additive_polynomial_condition p c → ∀ (β : tree_node_tree_pullback_submodule dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobenius_iterate p i ξ)) (n β i)) *
        witt_product_range c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobenius_iterate p (D + k) ξ)) (n β (D + k))

def witt_frobenius_map_truncation : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : smooth_nonvanishing_theta_structure K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A), partition_block p F D n → additive_polynomial_condition p c →
    ∀ (y : valuation_ring_structure p ι K) (x : valuation_ring_structure p (tree_node_tree_pullback_submodule dep) K),
      (∀ β : tree_node_tree_pullback_submodule dep, frobenius_iterate p (D + β.1.2) (x β) = frobenius_iterate p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (valuation_ring_structure.map (algebraMap K A) y) (main_product_construction p c D n) =
        ∏ β : tree_node_tree_pullback_submodule dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobenius_iterate p (D + k) (x β))) (n β (D + k))

def davenport_type_product_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : smooth_nonvanishing_theta_structure K A (tree_node_tree_pullback_submodule dep → ℕ)) (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    bounded_nilpotent_factorization_data p c F D n M ν → partition_block p F D n → additive_polynomial_condition p c → ∀ y : valuation_ring_structure p ι K,
      ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1) (WittVector.map (algebraMap K A) (frobenius_iterate p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (valuation_ring_structure.map (algebraMap K A) y) (main_product_construction p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def witt_coefficient_valuation_product : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), additive_polynomial_condition p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : spanning_communicator_condition (shifted_j dep) →₀ E), multiplicative_homomorphism_structure p K t →
    (∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) →
    ∃ (ϱ : computable_with_exp_bound K dep →ₐ[K] E) (ν : tree_node_tree_pullback_submodule dep → E), Lift p K D t (product_expansion_from_integer_weights p dep c K) ϱ ν ∧
      ∀ (x : valuation_ring_structure p (tree_node_tree_pullback_submodule dep) K) (y : valuation_ring_structure p ι K),
        (∀ β : tree_node_tree_pullback_submodule dep, frobenius_iterate p (D + β.1.2) (x β) = frobenius_iterate p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ span_power p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (root_of_unity_product dep c K y) - val t x * J ∈ span_power p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
