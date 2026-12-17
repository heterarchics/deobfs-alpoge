module
public import Proofs.convolution_sieve_hypotheses

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_data
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

structure domination_data_structure {p : ℕ} [Fact p.Prime] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)) (I₀ : Finset pair_index_type_entropy_decomposition_determinant)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → saturation_set → ℤ) : Prop where
  theta_nonempty : Nonempty Θ
  nonempty_j : Nonempty J
  joint_condition_transfer : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (lifting_data_additive_combinatorics_sieve W n (sl (a j)) convolution_arg_2 convolution_arg I₀ (Lv (a j)) (Lv (a' j)) η)
  two_element_finset : ∀ θ, ∃ (v : ℤ) (L' : saturation_set → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ (Lv (ν θ)) L' η) ∨ Nonempty (lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  h_norm_bound_12 : ∀ l, p_adic_norm_formula (gamma_condition W (Lv l)) ≤ M
  h_domination : ∀ θ, ∃ (v : ℤ) (L' : saturation_set → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L' (Lv (ν θ)) η))

end additive_combinatorics_sieve.Field.field_galois_approximation.field_data
