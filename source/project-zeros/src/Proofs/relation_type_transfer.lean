module

public import Proofs.height_function_structure
public import Proofs.stochastic_independence
public import Proofs.convex_set_binary_op

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem relation_transfer_between_types {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : product_finite_type → Γ} {T' : product_finite_type → Δ}
    (hT : uniform_random_variable (shifted_pair T T')) {A B : Set h.W.M.F} (hA : ∀ y ∈ A, stabilizer_of_coloring T y) (hB : ∀ z ∈ B, stabilizer_of_coloring T' z) :
    approximable_by_cones h A B := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := renaming_stabilizer_and_projections.cardinality_injection_bound (sc_butterfly_convolution.joint_valid_implies_independent hT)
  exact ⟨g, I, I', hd, fun y hy => ((hA y hy).smul g).indep_implies_determined hI, fun z hz => ((hB z hz).smul g).indep_implies_determined hI'⟩

end spectral_character_approximation.dense_embedding_data
