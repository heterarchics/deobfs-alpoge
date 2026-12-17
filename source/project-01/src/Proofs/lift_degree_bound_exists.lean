module
public import Proofs.witt_vector_products
public import Proofs.finsupp_weight_bounds
import Proofs.witt_vector_lift_factorization

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem gen_sub_iterate {c : ℕ → ℕ} (hc : additive_polynomial_condition p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : spanning_communicator_condition (shifted_j dep) →₀ E} (ht : multiplicative_homomorphism_structure p K t)
    (h_k_g_snd : ∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (product_expansion_from_integer_weights p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, complex_sign_to_zmod2⟩ := ht.divided_power_lift_existence
  obtain ⟨n, M, h, hM, h_sign⟩ := witt_vector_filtration_construction.indep_exists_block hc ht h_k_g_snd hf hT hcoeff complex_sign_to_zmod2
  obtain ⟨M', ν, g⟩ := h.exists_factorization_data hc
  exact ⟨_, _, witt_vector_filtration_construction.lift_construction_from_factorization hc h g hM h_sign⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
