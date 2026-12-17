import Proofs.adelic_cover_integral_basis

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic NumberField
abbrev vector_field_and_frame_conditions := IntermediateField ℚ ℂ
variable (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} [Fintype κ]

def product_norm_ratio_sum (θ : vec_2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) (y : vec_2 D.n ℝ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖
def map_submodule_by_linear (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : vec_2 D.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def character_span_and_polynomial_separation (q : ℕ) (α : sq_matrix D.n ℚ) : Prop := D.matroid_isomorphism D α ∧ ∀ i j, (α i j).den ∣ q

def flat_instance_indexed_norm_entropy_fiber (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (k : ℕ) (B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀), 0 < k ∧ matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀ ∧ ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X,
  ∀ g : sq_matrix (good_dim D.L D.y₀) ℂ, γ.1.map (Int.cast : ℤ → ℂ) * (D.e2 (D.co D.y₀ y) * of B₀) =
    D.e2 (D.co D.y₀ (multiplicative_action_instance γ y)) * of B₀ * g → (S.C D).θ 3 (multiplicative_action_instance γ y) = g.det ^ k • (S.C D).θ 3 y
def iterative_auxiliary_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ m : ℕ,
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ y ∈ D.X, ∃ α, character_span_and_polynomial_separation D q α ∧ c * product_norm_ratio_sum D θ 𝒯 y ≤ product_norm_ratio_sum D θ 𝒯 (map_submodule_by_linear D α y) ^ m
def analytic_zariski_density_condition : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W → ∃ U y, ∃ B ⊆ W, y ∈ B ∧ D.stewart_theorem_identity U y ∧
  B ⊆ D.shifted_set U y ∧ (∀ f ∈ matrix_quadratic_form_bounds.F.theta_specialization θ, (∀ x ∈ B, f x = 0) → ∀ x ∈ W, f x = 0) ∧ ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.shifted_set U y, eval (D.co D.y₀ x) P = 0

def monic_separable_prime_divisibility : Prop := ∀ f : Polynomial ℤ, f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom ℚ)).Separable → ∃ c : ℕ,
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l : ℕ) (a : ℤ), l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧
    |a| ≤ Z ^ c ∧ f.eval a ≠ 0 ∧ (l : ℤ) ∣ f.eval a
def derivation_ideal_coefficient_condition : Prop := ∀ (σ A : Type) [Fintype σ] [DecidableEq σ] [CommRing A] (T : σ → A) (d : σ → Derivation ℤ A A) (𝔞 : Ideal A)
  (P : MvPolynomial σ ℤ) (ν : σ →₀ ℕ), (∀ i j, d i (T j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ 𝔞, d i a ∈ 𝔞) →
  aeval T P ∈ 𝔞 → ν.degree = P.totalDegree → (((∏ i, (ν i).factorial : ℕ) * P.coeff ν : ℤ) : A) ∈ 𝔞
def telescoping_average_bound : Prop := ∀ (h : ℕ → ℝ) (H a b C : ℝ) (i J : ℕ), 0 < J → 0 ≤ C → -a ≤ h 0 → h (J * i) ≤ b →
  (∀ j < J, H ≤ C * (h ((j + 1) * i) - h (j * i))) → H ≤ C * (a + b) / J

variable {D} (C : D.galois_descent_data_approximation_admissibility)
def Ab_condition_def (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (sq_matrix D.n ℚ)),
  l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ (∀ α ∈ 𝒜, character_span_and_polynomial_separation D q α ∧ ∀ γ ∈ D.tag_of 3, α * γ.1.map Int.cast ∈ 𝒜) ∧
  (∀ γ ∈ D.tag_of 3, (∀ α ∈ 𝒜, ∃ δ ∈ D.tag_of 3, α * γ.1.map Int.cast = δ.1.map Int.cast * α) → congruent_mod_n l γ.1 1) ∧
  ∀ y ∈ D.X, ∀ i, ∃ (w : Fin ((S.C D).r 3) → ℕ) (e : ℕ) (P : Fin (e + 1) → MvPolynomial (Fin ((S.C D).r 3)) ℤ),
    (∀ j, w j ≤ Z ^ c) ∧ e ≤ Z ^ c ∧ (∀ j, (P j).IsHomogeneous (Z ^ c) ∧ ∀ ν, |(P j).coeff ν| ≤ 2 ^ Z ^ c) ∧
    aeval ((S.C D).θ 3 y) (P (Fin.last e)) ≠ 0 ∧ ∀ α ∈ 𝒜, ∀ x ∈ D.X, ∑ j : Fin (e + 1), aeval ((S.C D).θ 3 x) (P j) *
      (S.C D).θ 3 (map_submodule_by_linear D α x) i ^ (j : ℕ) * (∑ a, w a * (S.C D).θ 3 (map_submodule_by_linear D α x) a) ^ (e - j) = 0
def diophantine_triple_conditions (y : vec_2 D.n ℝ) (O : ValuationSubring ℂ) : Prop := ∃ c₀, (∀ i, C.θ 3 y i / C.θ 3 y c₀ ∈ O) ∧ C.θ 3 y c₀ ≠ 0 ∧
  ∀ T ∈ C.𝒯 3, O.valuation (∏ i ∈ T, C.θ 3 y i / C.θ 3 y c₀) < 1
def p_condition (k : vector_field_and_frame_conditions) [NumberField k] (y : vec_2 D.n ℝ) (R : ℝ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
  ((p : ℤ) ∣ discr k ∨ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ diophantine_triple_conditions C y O)) → ∑ p ∈ s, Real.log p ≤ R
def field_data (k : vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) : Prop := C.monotone_predicate_le k y ∧ ∀ k', C.monotone_predicate_le k' y → k ≤ k'
def degree_bound_from_log_prime (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (R : ℝ), (S.C D).monotone_predicate_le k y → p_condition (S.C D) k y R →
  (S.C D).bounded_growth_embeddings k y ((Module.finrank ℚ k + 2) ^ c * (R + 1))
def prime_sum_vs_height_bound (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (N : ℕ) (η A : ℝ), field_data (S.C D) k y → D.bound_predicate y N →
  (S.C D).bounded_growth_embeddings k y η → Module.finrank ℚ k + Real.log (3 * N) + 2 ≤ A → p_condition (S.C D) k y (η / A + A ^ c) ∨
    ∃ (U : nat_le_mul_class D.n) (X : ℕ), U ≠ ⊥ ∧ D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U X ∧ (X : ℝ) ≤ A ^ c
def group_generation_from_axioms : Prop := self_referential_property → def_finite_stratification → approximate_eigenvector_condition → homomorphism_compatibility → analytic_zariski_density_condition → monic_separable_prime_divisibility → ∀ S, flat_instance_indexed_norm_entropy_fiber S → Ab_condition_def S
def main_implication_independence_tower : Prop := self_referential_property → def_finite_stratification → approximate_eigenvector_condition → master_axioms → homomorphism_compatibility → analytic_zariski_density_condition → iterative_auxiliary_existence → derivation_ideal_coefficient_condition → telescoping_average_bound → ∀ S, flat_instance_indexed_norm_entropy_fiber S → degree_bound_from_log_prime S
def main_conjecture_chain_3 : Prop := self_referential_property → def_finite_stratification → def_integral_approximation_bound → approximate_eigenvector_condition → bounded_lattice_approximation → analytic_zariski_density_condition → homomorphism_compatibility → lie_lattice_transfer_property_matrix_quadratic_form_bounds → derivation_ideal_coefficient_condition → ∀ S, Ab_condition_def S → bounded_N_property S → prime_sum_vs_height_bound S
def main_conjecture_chain_4 : Prop := ∀ S, degree_bound_from_log_prime S → prime_sum_vs_height_bound S → number_theoretic_transfer S
end almost_complex_lattice_automorphic.H
