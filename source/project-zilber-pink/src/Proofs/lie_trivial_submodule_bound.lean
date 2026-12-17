import Proofs.lie_algebra_local_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms

def killing_form_subalgebra_property : Prop := ∀ (𝔲 : Type) [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲]
  (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜, good_subalgebra_structure 𝔥 𝓜 → LieAlgebra.IsKilling ℂ 𝔥 ∧ (∀ t : 𝔲 →ₗ⁅ℂ⁆ 𝔲, (∀ x ∈ 𝔥, t x = x) → ∀ x, t x = x) ∧
    ∀ (𝔳 : Type) [LieRing 𝔳] [LieAlgebra ℂ 𝔳] (π : 𝔲 →ₗ⁅ℂ⁆ 𝔳), Function.Surjective π → good_subalgebra_structure (𝔥.map π) (π '' 𝓜)
def max_triv_submodule_dim_bound : Prop := Lie.universal_frame_implication fun {𝔤 _ _ H _} _ => ∀ (𝔲 : LieSubalgebra ℂ 𝔤) (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜,
  LieAlgebra.IsKilling ℂ 𝔲 → good_subalgebra_structure 𝔥 𝓜 → Lie.approximable_by_witness H 𝔲 → Lie.approximable_by_witness H (𝔥.map 𝔲.incl) →
  (∀ μ ∈ 𝓜, μ.1 ∈ H ∧ LieAlgebra.ad ℂ 𝔤 μ.1 ^ 3 = LieAlgebra.ad ℂ 𝔤 μ.1) →
  (∀ I : LieIdeal ℂ 𝔲, (∀ x ∈ I, x ∈ 𝔥) → I = ⊥) →
  (∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a : 𝔤, ⁅z, a⁆ = 0 → (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0) →
  4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤) ∨ ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0
def main_implication_chain_1_lie_adjoint_and_bilinear_forms : Prop := killing_implies_complemented_lattice → killing_form_subalgebra_property → Lie.root_system_classification_disjunction → Lie.abelian_or_exceptional_root_system → Lie.m_property → max_triv_submodule_dim_bound
def main_implication_chain_2_lie_adjoint_and_bilinear_forms : Prop := rational_point_approximation_bound → max_triv_submodule_dim_bound → uniform_conjugation_bound

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
