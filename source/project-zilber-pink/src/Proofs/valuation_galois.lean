import Proofs.valuation_subring_frobenius
import Proofs.graded_algebra_evaluation
import Proofs.number_theoretic_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.matrix_degree_bounded
open matrix_quadratic_form_bounds.number_theoretic_transfer (valuation_ring_contraction)

def integral_dependence_bounded_ratio : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) →
    ‖MvPolynomial.eval y a / MvPolynomial.eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 →
    Q.eval₂ (MvPolynomial.eval fun j : R => y j) (MvPolynomial.eval y a / MvPolynomial.eval y b) = 0
def eventual_multiplication_by_coordinates : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, H.character_span_and_polynomial_separation D q (𝒜 i) ∧ H.character_span_and_polynomial_separation D q (𝒜 i)⁻¹) ∧
    ∀ i, ∀ γ ∈ D.tag_of M, ∃ δ ∈ D.tag_of 3, 𝒜 i * int_vec_to_rat γ = int_vec_to_rat δ * 𝒜 i) ∧ ∀ α, H.character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i
def h_injectivity_bound : Prop := minimal_model_quantifier fun T m V _ => ∀ A, (A ∈ T.Op → A ≤ m.Γ → m.frame_structure_pade_approximation_main V A → ∀ g ∈ m.Γ, ∀ x, m.congruent_mod_n V A (g • x) x → g ∈ A) ∧
  (m.OpSubgroupStructure A → ∀ x x', m.congruent_mod_n V m.Γ x x' → ∃ g ∈ m.Γ, m.congruent_mod_n V A (g • x) x')
def primitive_root_conjugation : Prop := minimal_model_quantifier fun _ m V p => ∀ A, m.OpSubgroupStructure A → ¬ p ∣ A.relIndex m.Γ → m.frame_structure_pade_approximation_main V A
def equivariance_valuation_approximation : Prop := minimal_model_quantifier fun T m V _ => ∀ A σ Φ c, m.OpSubgroupStructure A → m.frame_structure_pade_approximation_main V A → T.approximation_property_teichmuller_lift_congruence σ Φ → valuation_ring_contraction V σ → (∀ i, Φ (m.z i) = m.z i) →
  (∀ f ∈ T.span_implies A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) → m.triplet_structure V c → m.rational_point_def algebraic_closure_Q_in_C c → T.projector_pair_structure σ Φ A c c → ∀ f ∈ m.B V A, Φ f ∈ m.B V A ∧
    (∀ w, m.height_bound_system V w → w.valuation (T.ι (Φ f - f)) < 1) ∧ ∀ x, m.triplet_structure V x → V.valuation (T.ev x (Φ f - f)) < 1
def group_element_valuation_transfer_power_series_valuation_galois : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) V p (g : T.G), hypothesis_structure_nonzero_weights m V p → (∀ x, m.rational_point_def algebraic_closure_Q_in_C x → m.triplet_structure V x → ∃ s : ℂˣ, m'.triplet_structure V (s • g • x)) →
  (∀ x, m.triplet_structure V x → ∃ s : ℂˣ, m'.triplet_structure V (s • g • x)) ∧ ∀ w, m.height_bound_system V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
    w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))
def equivalence_under_conjugation_subgroup_valuation_equivalence : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) V p (g : T.G) A A', T.galois_invariance_graded_algebra_evaluation_complex → hypothesis_structure_nonzero_weights m V p → hypothesis_structure_nonzero_weights m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.frame_structure_pade_approximation_main V A →
  m'.frame_structure_pade_approximation_main V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.triplet_structure V (s • x)) ↔ ∃ s : ℂˣ, m'.triplet_structure V (s • g • x)) → m.matroid_isomorphism V m' g
def universal_equivalence_and_implication_subgroup_valuation_equivalence : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex), (∀ g, holds_for_all_large_primes_def fun _ V => m.matroid_isomorphism V m' g) ∧ ∀ x, m.rational_point_def algebraic_closure_Q_in_C x → holds_for_all_large_primes_def fun _ V => m.triplet_structure V x
def twist_bound_statement : Prop := ∀ (T : structure_equiv_lift) (_ : T.main_structure_graded_algebra_evaluation_complex) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) (f : T.R) (u : ι → T.R) (C : ℝ), 0 < j → T.cyclic_vector_property_cartan_subalgebra_spectral j f →
  (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral j (u i)) → (∀ x, ‖T.ev x f‖ ≤ C * ‖fun i => T.ev x (u i)‖) →
    holds_for_all_large_primes_def fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))

section
variable {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ)
def filtration_pair (N : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ D'.tag_of N, α * o.mat g = map_int_to_rat γ.1 * α
def scaled_y0 (x : T.X) : vec_2 D'.n ℝ := transpose_2 α (o.pr x)
end
def parametric_property_wrapper_independence_tower (P : ∀ (T : structure_equiv_lift) (D D' : data_bundle_almost_complex_lattice_automorphic) (_ : arithmetic_data_structure_arithmetic_galois_representation_data T D) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : D'.galois_descent_data_approximation_admissibility), T.main_structure_graded_algebra_evaluation_complex → Prop) : Prop :=
  ∀ T D D' o α C m, (∃ d, multiplier_structure D D' d α) → Is o α C 3 m → P T D D' o α C m
def polynomial_data_structure {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j)
def main_conjunction_property_power_series_valuation_galois : Prop := parametric_property_wrapper_independence_tower fun T _ D' o α C m => (∀ y ∈ D'.X, ∃ x, scaled_y0 o α x = y ∧ (polynomial_data_structure C y → m.rational_point_def algebraic_closure_Q_in_C x)) ∧ (∀ x, scaled_y0 o α x ∈ D'.X ∧
    (m.rational_point_def algebraic_closure_Q_in_C x → polynomial_data_structure C (scaled_y0 o α x)) ∧ (∀ x', scaled_y0 o α x = scaled_y0 o α x' ↔ ∃ s : ℂˣ, x' = s • x) ∧
    ∀ p (v : transcendental_witness p), (∃ s : ℂˣ, m.triplet_structure v.V (s • x)) ↔ has_good_index v C (scaled_y0 o α x)) ∧
  (∀ d δ, multiplier_structure D' D' d δ → ∃ g, α * o.mat g = δ * α) ∧ (∀ g δ x, α * o.mat g = δ * α → scaled_y0 o α (g • x) = transpose_2 δ (scaled_y0 o α x)) ∧
  ∀ N, 0 < N → 3 ∣ N → ∃ A, filtration_pair o α N A ∧ m.OpSubgroupStructure A ∧ ∀ p, p.Prime → N ∈ admissible_moduli D'.n p → ¬ p ∣ A.relIndex m.Γ
def valuation_equivalence_property : Prop := parametric_property_wrapper_independence_tower fun _ _ _ o α C m => ∀ p (v : transcendental_witness p) N A, hypothesis_structure_nonzero_weights m v.V p → 0 < N → 3 ∣ N → filtration_pair o α N A → m.frame_structure_pade_approximation_main v.V A →
  ∀ x x', multiplicative_submultiplicative v C N 0 (scaled_y0 o α x) (scaled_y0 o α x') ↔ ∃ s s' : ℂˣ, m.congruent_mod_n v.V A (s • x) (s' • x')
def m_def_4 : Prop := parametric_property_wrapper_independence_tower fun T _ _ o α C m => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u N A, σ ζ = ζ → C.is_Galois_equivariant_pair σ y y' u → 0 < N → filtration_pair o α N A →
  m.OpSubgroupStructure A → congruent_mod_n (3 * N) (u (3 * N)) 1 → ∃ Φ, T.approximation_property_teichmuller_lift_congruence σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧ (∀ f ∈ T.span_implies A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧
    ∀ x x' v, C.is_Galois_equivariant_pair σ (scaled_y0 o α x) (scaled_y0 o α x') v → congruent_mod_n (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.projector_pair_structure σ Φ A x x'
def conjugate_symmetry_step : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) σ d α y y' u, multiplier_structure D D' d α → σ (C'.ζ 3) = C'.ζ 3 → C.is_Galois_equivariant_pair σ y y' u →
  congruent_mod_n (3 * d ^ 2) (u (3 * d ^ 2)) 1 → ∃ v, C'.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 α y') v ∧ canonical_submodule_pair u v α α ∧
    ∀ Q : ℕ, 0 < Q → (∀ j, congruent_mod_n (Q ^ j) (u (Q ^ j)) 1) → ∀ j, congruent_mod_n (Q ^ j) (v (Q ^ j)) 1
def lift_decomposition_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, D.matrix_entrywise_bounded_analytic y → ∀ A B : sq_matrix D.n ℚ, (∀ a, transfer_structure_congruence.spectral_sl2_analytic D y a → A *ᵥ a = 0 ∧ B *ᵥ a = 0 ∧
  Commute A (ad D.L ℚ a) ∧ Commute B (ad D.L ℚ a)) → Commute A B
def submodule_extension_structure (V : ValuationSubring ℂ) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (Q : ℕ) (s : Finset ℂ) (y : vec_2 D.n ℝ) : Prop := polynomial_data_structure C y ∧
  ∀ σ, valuation_ring_contraction V σ → (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ ∀ j, congruent_mod_n (Q ^ j) (u (Q ^ j)) 1
def local_valuation_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) y p (v : transcendental_witness p), D.matrix_entrywise_bounded_analytic y → p.Prime → ∃ s, ∀ Q ∈ admissible_moduli D.n p, submodule_extension_structure v.V C Q s y
def m_def_12 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), holds_for_all_large_primes_def fun p V => ∀ h y, polynomial_data_structure C y → has_good_index (p := p) ⟨V, h⟩ C y →
  ∃ s, ∀ Q ∈ admissible_moduli D.n p, submodule_extension_structure V C Q s y
def valuation_structure_valuation_growth_bounds_2 {p : ℕ} (v : transcendental_witness p) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (y : vec_2 D.n ℝ) (a : ℂ) : Prop := ∃ i, C.θ 3 y i ≠ 0 ∧
  (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧ ∃ A ∈ C.𝒯 3, a = ∏ j ∈ A, C.θ 3 y j / C.θ 3 y i
def m_def_10 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), ∃ q, 0 < q ∧ holds_for_all_large_primes_def fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, multiplier_structure D D q α ∧ valuation_structure_valuation_growth_bounds_2 ⟨V, h⟩ C (transpose_2 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (has_good_index ⟨V, h⟩ C (transpose_2 α y) → has_good_index ⟨V, h⟩ C y)
def m_def_6 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), ∃ Q, 0 < Q ∧ holds_for_all_large_primes_def fun p V => ∀ h s y, submodule_extension_structure V C Q s y → has_good_index (p := p) ⟨V, h⟩ C y
def prime_valuation_condition_subgroup_valuation_equivalence : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex), T.galois_invariance_graded_algebra_evaluation_complex → holds_for_all_large_primes_def fun p V => hypothesis_structure_nonzero_weights m V p
def trivial_stabilizer_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, multiplicative_action_instance γ y = y → γ = 1
def main_theorem_hypotheses_power_series_valuation_galois : Prop := matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → F.special_element_in_closure → F.product_ideal_membership_ideal_membership_bounds → trivial_stabilizer_condition → ring_homomorphism_properties → lift_decomposition_property → local_valuation_existence
def hypothesis_chain_a_thirteen_to_conclusion : Prop := matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → F.product_ideal_membership_ideal_membership_bounds → F.special_element_in_closure → germ_bijection_existence → prime_valuation_condition_subgroup_valuation_equivalence → h_injectivity_bound → primitive_root_conjugation → equivariance_valuation_approximation → universal_equivalence_and_implication_subgroup_valuation_equivalence → main_conjunction_property_power_series_valuation_galois → m_def_4 → local_valuation_existence → m_def_12
def h_main_hypothesis_a : Prop := H.iterative_auxiliary_existence → eventual_multiplication_by_coordinates → germ_bijection_existence → universal_equivalence_and_implication_subgroup_valuation_equivalence → twist_bound_statement → main_conjunction_property_power_series_valuation_galois → m_def_10
def hypothesis_chain_c_four_to_conclusion : Prop := matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → conjugate_symmetry_step → m_def_10 → m_def_6
def prop_hypothesis_chain_d : Prop := matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → F.special_element_in_closure → trivial_stabilizer_condition → germ_bijection_existence → prime_valuation_condition_subgroup_valuation_equivalence → h_injectivity_bound → primitive_root_conjugation → group_element_valuation_transfer_power_series_valuation_galois → equivalence_under_conjugation_subgroup_valuation_equivalence → main_conjunction_property_power_series_valuation_galois → valuation_equivalence_property → conjugate_symmetry_step → local_valuation_existence → m_def_12 → m_def_6 → ∀ S, is_valid_section S

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
