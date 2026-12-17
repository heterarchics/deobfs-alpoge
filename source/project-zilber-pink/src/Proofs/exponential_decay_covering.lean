import Proofs.transcendence_hypotheses

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic

def growth_data_exponential_sum_lattice_energy {D : data_bundle_almost_complex_lattice_automorphic} (c : D.cone_data_approximation_admissibility) : Prop := ∃ π : Fin 5 → sq_matrix D.n ℚ, (∀ j, π 4 *ᵥ cast_vec_int_to_rat (c.N j) = cast_vec_int_to_rat (c.N j)) ∧ ∑ a, π a = 1 ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ s : ℚ, 0 < s → D.matroid_isomorphism D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def finite_covering_exists : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧ (∀ c ∈ 𝒞, growth_data_exponential_sum_lattice_energy c) ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ c ∈ 𝒞, multiplicative_action_instance γ y ∈ c.set
def exponential_decay_bound_transcendence_main_hypotheses : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.cone_data_approximation_admissibility, ∃ C : ℝ, 0 < C ∧
  ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ product_norm_ratio_sum D θ 𝒯 y ∧ product_norm_ratio_sum D θ 𝒯 y ≤ C * Real.exp (-(‖y‖ / C))
def main_implication_transcendence_main_hypotheses_3 : Prop := finite_covering_exists → exponential_decay_bound_transcendence_main_hypotheses → iterative_auxiliary_existence
def m_def_14 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (k : ℕ), (∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) → ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.matroid_isomorphism D α → D.matroid_isomorphism D β → C.is_Galois_equivariant_pair σ x x' u → C.is_Galois_equivariant_pair σ (map_submodule_by_linear D α x) x'' u'' → canonical_submodule_pair u u'' α β →
    ∀ i j, σ (C.θ 3 (map_submodule_by_linear D α x) i / (D.twisted_determinant (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (map_submodule_by_linear D β x') i / (D.twisted_determinant (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
end almost_complex_lattice_automorphic.H
