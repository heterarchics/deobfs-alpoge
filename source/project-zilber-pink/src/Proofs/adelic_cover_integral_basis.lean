import Proofs.almost_complex_lattice_data
import Proofs.quadratic_form_bounds_7

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
open data_bundle_almost_complex_lattice_automorphic

namespace data_bundle_almost_complex_lattice_automorphic
variable (D : data_bundle_almost_complex_lattice_automorphic)
def approximable_by_witness (P : gl_int D.n) (c : ℝ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, matrix_quadratic_form_bounds.p_adic_condition c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.real_quadratic_operator y * P.1.map (Int.cast : ℤ → ℝ)) χ
def neighborhood_set_construction (y : vec_2 D.n ℝ) : Set (vec_2 D.n ℝ) := jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set (D.minimal_sub_object y) y)
def def_is_adelic_cover (S : Set (vec_2 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.good_sequence_properties U y ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U N ∧ S = jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y)
def bound_predicate (y : vec_2 D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.good_sequence_properties U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.minimal_sub_object y) ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U N
abbrev is_toric_image_set := schneider_transcendence_height D.L D.y₀ (D.tag_of 3)
variable {D} (C : D.galois_descent_data_approximation_admissibility)
def galois_descent_data_approximation_admissibility.monotone_predicate_le (k : IntermediateField ℚ ℂ) (y : vec_2 D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def galois_descent_data_approximation_admissibility.bounded_growth_embeddings (k : IntermediateField ℚ ℂ) (y : vec_2 D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end data_bundle_almost_complex_lattice_automorphic
def def_inductive_property_over_bases (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : ℕ) (κ : Type) [Fintype κ], (vec_2 D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def self_referential_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (c : ℝ) (PP : Finset (gl_int D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ P ∈ PP, D.approximable_by_witness P c (multiplicative_action_instance γ y)
def def_finite_stratification : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧ ∀ y, D.approximable_by_witness P c y → ∃ a ∈ 𝒞, y ∈ a.set
def def_integral_approximation_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.approximable_by_witness P c y → D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
  ∃ v : sq_matrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, cast_vec_int_to_rat (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat (v *ᵥ a)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0
def divisibility_base_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def approximate_eigenvector_condition : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W ↔
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set (D.tag_of M) W = W
def good_uniformization_hypotheses : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ y c₀, D.is_good_embedding_p_adic_galois_framework y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.compatible_tau_lie U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.shifted_set U (y 0)) ∧ ∀ a b,
    is_algebraically_dependent a (fun t => D.co D.y₀ (y t)) → is_algebraically_dependent b (fun t => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (y t)) → D.product_height U (y 0) + 1 ≤ a + b
def bounded_lattice_approximation : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W →
  ∃ (B : Set (vec_2 D.n ℝ)) (h : vec_2 D.n ℝ → ℂ) (U : nat_le_mul_class D.n), B ⊆ W ∧ h ∈ matrix_quadratic_form_bounds.F.theta_specialization θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ jet_universe_contains_special_set (D.tag_of M) B) ∧
    (∀ f f', D.smooth_decay_condition f → D.smooth_decay_condition f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.stewart_theorem_identity U y ∧ B ⊆ D.shifted_set U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → gl_int D.n),
      (∀ i, γ i ∈ D.tag_of M ∧ ∀ y ∈ B, multiplicative_action_instance (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def counting_bound_abc_analytic_foundation : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ (a : D.cone_data_approximation_admissibility) V (ε : ℝ), matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (vec_2 D.n ℝ)) (v : vec_2 D.n ℝ → sq_matrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
      D.is_good_embedding_p_adic_galois_framework y ∧ matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (matrix_eq_entrywise w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)
def master_axioms : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ U y, D.compatible_tau_lie U y →
  matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) (jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) ∧
    matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) (jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) = D.product_height U y
def lie_lattice_transfer_property_matrix_quadratic_form_bounds : Prop := ∀ (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) σ y y' u, (S.C D).is_Galois_equivariant_pair σ y y' u → D.sd y' = D.sd y ∧
  perm_agreeing_below u (D.minimal_sub_object y) (D.minimal_sub_object y') ∧ ∀ U, D.stewart_theorem_identity U y → ∃ U', D.stewart_theorem_identity U' y' ∧ perm_agreeing_below u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.product_height U' y' = D.product_height U y ∧
    ∀ x ∈ D.shifted_set U y, ∃ x' ∈ D.shifted_set U' y', ∃ v, (S.C D).is_Galois_equivariant_pair σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.tag_of 3,
      multiplicative_action_instance γ '' D.shifted_set U' y' = D.shifted_set U' y' ∧ congruent_mod_n N (v N) (γ.1 * u N)
def homomorphism_compatibility : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) σ α y y' y'' u u'', D.Hom D' α → C.is_Galois_equivariant_pair σ y y' u →
  C'.is_Galois_equivariant_pair σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ canonical_submodule_pair u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ} (U : nat_le_mul_class D.n) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ) (y : vec_2 D.n ℝ) (τ : matrix_quadratic_form_bounds.triplet_structure g) : Prop :=
  D.stewart_theorem_identity U y ∧ τ ∈ matrix_quadratic_form_bounds.symm_implies g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, matrix_quadratic_form_bounds.anti_commutes_with_J (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : vec_2 D.n ℝ →ₗ[ℝ] matrix_quadratic_form_bounds.matrix_over g ℝ, (∀ x, r (int_to_rat_coe x) = matrix_quadratic_form_bounds.toR (ρ x)) ∧
      ∀ x ∈ real_span_lie U, matrix_quadratic_form_bounds.cast_to_complex τ * r x - r x * matrix_quadratic_form_bounds.cast_to_complex τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def real_transfer_property : Prop := ∀ (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (g : ℕ) U ρ σ y y' u (τ τ' : matrix_quadratic_form_bounds.triplet_structure g) v, Real D U ρ y τ →
  (S.C D).is_Galois_equivariant_pair σ y y' u → matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v → matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ perm_agreeing_below u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : matrix_quadratic_form_bounds.matrix_over g ℤ), cast_vec_int_to_rat a ∈ U → cast_vec_int_to_rat b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → matrix_quadratic_form_bounds.omega_is_good A = (d : ℚ) • ρ (cast_vec_int_to_rat a) → matrix_quadratic_form_bounds.omega_is_good B = (d : ℚ) • ρ' (cast_vec_int_to_rat b) →
        matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)
def ring_homomorphism_properties : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y u, C.is_Galois_equivariant_pair σ y y u → ∀ a, ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def sl2_decomposition_existence : Prop := ∀ (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic), matrix_quadratic_form_bounds.F.Spec D.X ((S.C D).θ 3) D.is_toric_image_set D.neighborhood_set_construction D.def_is_adelic_cover ((S.C D).ζ 3)
def spectral_data_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  matrix_quadratic_form_bounds.F.orbit_height_growth D.X θ D.neighborhood_set_construction D.def_is_adelic_cover
def siegel_parabolic_covering : Prop := (∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (r : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  matrix_quadratic_form_bounds.F.finite_witness_set D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) D.is_toric_image_set) → main_subgroup_property
def bounded_N_property (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  ∃ N, D.bound_predicate y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def number_theoretic_transfer (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k N, (S.C D).monotone_predicate_le k y → D.bound_predicate y N →
  (S.C D).bounded_growth_embeddings k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : nat_le_mul_class D.n) (X : ℕ), U ≠ ⊥ ∧
    D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def subspace_reduction (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k U X, (S.C D).monotone_predicate_le k y → D.stewart_theorem_identity U y → U ≤ D.minimal_sub_object y → U ≠ ⊥ →
  D.valuation_divisibility_property_bounded_integer_matrix_constructions U X → ∃ y₁ k₁, (S.C D).monotone_predicate_le k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.minimal_sub_object y₁) < Module.finrank ℚ (D.minimal_sub_object y) ∧ ∀ N₁, D.bound_predicate y₁ N₁ → ∃ N, D.bound_predicate y N ∧ N ≤ (X + N₁ + 2) ^ c
def trivial_spectrum (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, matrix_quadratic_form_bounds.F.polynomial_bounded_degree_condition D.X ((S.C D).θ 3) D.neighborhood_set_construction D.def_is_adelic_cover ⊥
def second_main_implication_statement : Prop := ∀ S, bounded_N_property S → number_theoretic_transfer S → subspace_reduction S → trivial_spectrum S
def dedekind_zeta_nonvanishing : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : zeta_measure_structure → Prop) (t : matrix_quadratic_form_bounds.F.axiom_main_conclusion) (sys : ∃ S, W S) (spec : sl2_decomposition_existence) (jet_universe_contains_special_set : spectral_data_statement) (st : siegel_parabolic_covering)
    (modular_form_norm_estimates : ∀ S, W S → bounded_N_property S) (ht : ∀ S, W S → bounded_N_property S → number_theoretic_transfer S) (lt : ∀ S, subspace_reduction S) (cast_to_complex : second_main_implication_statement) : main_subgroup_property := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (cast_to_complex S (modular_form_norm_estimates S w) (ht S w (modular_form_norm_estimates S w)) (lt S) D) (jet_universe_contains_special_set D _ _ _ b)⟩

end almost_complex_lattice_automorphic
