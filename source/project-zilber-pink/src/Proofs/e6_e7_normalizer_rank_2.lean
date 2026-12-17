import Proofs.cayley_transform_lie_algebra_2

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
def e6_e7_normalizer_rank_bound_lie_adjoint_and_bilinear_forms : Prop := Lie.universal_frame_implication fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.approximable_by_witness H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.onepoint_image_finset_probabilistic_independence_bounds b 𝔲, μ ≠ 0) → ¬ H ≤ 𝔲.normalizer →
    4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤)
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
