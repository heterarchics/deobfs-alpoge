import Proofs.transcendence_norm_growth
import Proofs.valuation_ring_domination

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
abbrev box_theta_transform {n : ℕ} (γ : sq_matrix n ℤ) : sq_matrix n ℚ := γ.map Int.cast

def irreducibility_and_local_analyticity : Prop := def_inductive_property_over_bases fun D M _ _ θ => (∀ x ∈ D.X, ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ γ ∈ D.tag_of M, eval (D.co D.y₀ (multiplicative_action_instance γ x)) P = 0) → ∀ y ∈ D.X, eval (D.co D.y₀ y) P = 0) ∧
  ∀ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W → ∃ (B : Set (vec_2 D.n ℝ)) (h : vec_2 D.n ℝ → ℂ) (U : nat_le_mul_class D.n), B ⊆ W ∧ h ∈ matrix_quadratic_form_bounds.F.theta_specialization θ ∧
    (∃ y ∈ W, h y ≠ 0) ∧ (∀ y ∈ W, h y ≠ 0 → y ∈ jet_universe_contains_special_set (D.tag_of M) B) ∧
    (∀ f f', D.smooth_decay_condition f → D.smooth_decay_condition f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    ∀ y ∈ B, D.stewart_theorem_identity U y ∧ B ⊆ D.shifted_set U y ∧ (∀ f, D.smooth_decay_condition f → (∀ᶠ x in nhdsWithin y B, f x = 0) → ∀ x ∈ B, f x = 0) ∧
      ∀ P : MvPolynomial (Fin D.n) ℂ, (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.shifted_set U y, eval (D.co D.y₀ x) P = 0
def stability_implies_membership : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : D.cone_data_approximation_admissibility), ∃ π : Fin 5 → sq_matrix D.n ℚ, (∀ j, π 4 *ᵥ cast_vec_int_to_rat (c.N j) = cast_vec_int_to_rat (c.N j)) ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∑ a, π a = 1 ∧
  ∀ s : ℚ, 0 < s → D.matroid_isomorphism D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def exponential_lower_bound_transcendence_main_hypotheses : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.cone_data_approximation_admissibility,
  ∃ C : ℝ, ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ product_norm_ratio_sum D θ 𝒯 y
def main_implication_transcendence_main_hypotheses_2 : Prop := stability_implies_membership → exponential_lower_bound_transcendence_main_hypotheses → iterative_auxiliary_existence

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
structure morphism_data_spectral_diophantine_framework (k j l q Y : ℕ) (ζ : ℂ) (𝒜 : Set (sq_matrix D.n ℚ)) {m : ℕ} (b : Fin m → sq_matrix D.n ℚ → vec_2 D.n ℝ → ℂ) : Prop where
  den : ∀ α ∈ 𝒜, character_span_and_polynomial_separation D q α ∧ character_span_and_polynomial_separation D q α⁻¹ ∧ ∀ a, D.symplectic_change_of_basis (3 * q ^ 2) (k * j) (b a α)
  co_exp_ad_eq_xi : ∀ α ∈ 𝒜, ∀ γ ∈ D.tag_of 3, α * box_theta_transform γ.1 ∈ 𝒜 ∧ box_theta_transform γ.1 * α ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b a (box_theta_transform γ.1 * α) x = b a α x ∧
    b a α (multiplicative_action_instance γ x) = D.twisted_determinant (γ.1.map Int.cast) x ^ (k * j) * b a (α * box_theta_transform γ.1) x
  p_adic_main_theorem : ∀ σ x x' u, σ ζ = ζ → C.is_Galois_equivariant_pair σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ x'' u'', C.is_Galois_equivariant_pair σ (map_submodule_by_linear D α x) x'' u'' ∧ canonical_submodule_pair u u'' α β) ∧
    ∀ a i, σ (b a α x / C.θ 3 x i ^ j) = b a β x' / C.θ 3 x' i ^ j
  small : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (C.r 3)) ℤ), p.Monic ∧ p.natDegree ≤ Y ∧
    (∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e)) ∧ ∀ ν, |(p.coeff e).coeff ν| ≤ 2 ^ Y) ∧
    ∀ α ∈ 𝒜, ∀ x ∈ D.X, p.eval₂ (aeval (C.θ 3 x)).toRingHom (b a α x) = 0
  sep : ∀ U, D.stewart_theorem_identity U D.y₀ → ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b a α x = b a β x) →
    ∃ δ ∈ D.tag_of 3, ∀ v ∈ U, β *ᵥ v = (box_theta_transform δ.1 * α) *ᵥ v
  core : ∀ U, D.stewart_theorem_identity U D.y₀ → ∀ w : sq_matrix D.n ℤ, IsCoprime w.det q →
    (∀ x, congruent_mod_n (q ^ 2) (w * ad D.L ℤ x) (ad D.L ℤ (w *ᵥ x) * w)) →
    (∀ α ∈ 𝒜, ∀ v, cast_vec_int_to_rat v ∈ U.map α.mulVecLin → ∃ v', (α * box_theta_transform w * α⁻¹) *ᵥ cast_vec_int_to_rat v = cast_vec_int_to_rat v') →
      D.shifted_set U D.y₀ = D.X → ∀ v, cast_vec_int_to_rat v ∈ U → ∀ i, (l : ℤ) ∣ (w *ᵥ v - v) i
def axiom_of_persistence (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (c k j m : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ (∀ i, D.symplectic_change_of_basis 3 k fun y => (S.C D).θ 3 y i) ∧
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (sq_matrix D.n ℚ)) (b : Fin m → _), l.Prime ∧ Z ≤ l ∧
    ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ morphism_data_spectral_diophantine_framework (S.C D) k j l q (Z ^ c) ζ 𝒜 b
def main_hypothesis_chain_transcendence_main_hypotheses : Prop := homomorphism_compatibility → irreducibility_and_local_analyticity → monic_separable_prime_divisibility → N.bounded_coefficient_growth → N.eigenform_growth_bound_property → ∀ S, axiom_of_persistence S
def hypothesis_prop_a_chain : Prop := self_referential_property → def_finite_stratification → homomorphism_compatibility → irreducibility_and_local_analyticity → iterative_auxiliary_existence → ∀ S, degree_bound_from_log_prime S
def hypothesis_prop_b_chain : Prop := self_referential_property → def_finite_stratification → def_integral_approximation_bound → approximate_eigenvector_condition → bounded_lattice_approximation → homomorphism_compatibility → lie_lattice_transfer_property_matrix_quadratic_form_bounds → ring_homomorphism_properties → exponential_lower_bound_transcendence_main_hypotheses → N.embedding_difference_integrality → N.automorphism_power_factorization_analytic_structural_axioms → N.main_specialization_theorem_analytic_structural_axioms →
  ∀ S, axiom_of_persistence S → bounded_N_property S → prime_sum_vs_height_bound S
end almost_complex_lattice_automorphic.H
