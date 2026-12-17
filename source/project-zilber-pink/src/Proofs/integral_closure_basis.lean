import Proofs.bounded_resolution
import Proofs.lie_representation_classification
import Proofs.lie_algebra_star_map
import Proofs.adic_valuation_splitting
import Proofs.uniform_diophantine_adjoint

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix MvPolynomial
open almost_complex_lattice_automorphic.Lie (root_data_structure matrix_entrywise_bounded_analytic embedding_data_automorphic_transfer_framework delta_to_real_matrix dominant_weight_condition W_x_T_l)
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition main_hypothesis_bundle_derivation_property_equivalence morphism_data_spectral_diophantine_framework weight_data_structure_analytic_structural_axioms)
open almost_complex_lattice_automorphic.W (integrality_conditions_main over_morphism_component_properties irreducibility_and_nonzero theta_functoriality)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs algebra_homomorphism_data quaternion_structure)
abbrev Sc := ℕ → ℕ
abbrev fixed_weight_structure := ℂ ≃+* ℂ
abbrev main_hypothesis_structure_hypothesis_chains_and_bounded_existence (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def integral_closure_property_basis_existence_decomposition (X : Sc → Prop) : Prop := ∀ F, fast_growing_structure F → X (iterate_99 F)

section
variable (R : ℕ) {n : ℕ}
def vector_weight_support {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, vanishing_ideal_cone_geometry R (x i)
def theta_function_properties_trace_identities_and_valuation_bounds {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, vanishing_ideal_cone_geometry R (M i j)
def bounded_by_s_class (L : structure_alt_jac n) : Prop := growth_param_conditions R ∧ choice_admissibility L R
def bounded_sum_inductive (U : nat_le_mul_class n) : Prop := U ≤ Submodule.span ℚ {x ∈ U | vector_weight_support R x}
def bounded_moment_condition (E : filtration_structure_filtration_weight_decomposition) : Prop := E ≤ IntermediateField.adjoin ℚ {z ∈ E | vanishing_ideal_cone_geometry R z}
def multiplicative_submultiplicative {L : structure_alt_jac n} {J E r U} {A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r} (P : root_data_structure L J E A U) : Prop := bounded_moment_condition R E ∧ ∀ i, vector_weight_support R (P.e i) ∧ vector_weight_support R (P.f i)
def diophantine_approximation_data_diophantine_homogeneous_fraction_bounds {L : structure_alt_jac n} {J E} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : LT.M.structure_lt_m L J E ι) : Prop :=
  Fintype.card ι ≤ R ∧ vector_weight_support R Q.h ∧ ∀ k, theta_function_properties_trace_identities_and_valuation_bounds R (Q.ρ (Pi.single k 1))
variable (D : data_bundle_almost_complex_lattice_automorphic)
def integral_decomposition_existence (E : filtration_structure_filtration_weight_decomposition) (P : main_hypothesis_bundle_derivation_property_equivalence D E → Prop) : Prop := bounded_integral_element_bounded_integrality D R ∧ bounded_moment_condition R E ∧ ∃ p : main_hypothesis_bundle_derivation_property_equivalence D E, P p ∧ ∀ j, multiplicative_submultiplicative R (p.P j)
def good_subspace_with_prime_rank (U₀ : nat_le_mul_class D.n) : Prop := bounded_sum_inductive R U₀ ∧ Top.complex_structure_matrix D U₀ ∧ ∃ E, integral_decomposition_existence R D E main_hypothesis_bundle_derivation_property_equivalence.holds_free_lattice_evaluation ∧
  ∃ r ≤ R, r.Prime ∧ 3 < r ∧ weight_data_structure_analytic_structural_axioms r (Module.finrank ℚ U₀) E
def exists_good_structure_data : Prop := bounded_integral_element_bounded_integrality D R ∧ ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r) (P : root_data_structure D.L J E A ⊤), matrix_entrywise_bounded_analytic E ∧ P.normalization_structure ∧ Aᵀ = A ∧ 2 ≤ r ∧ multiplicative_submultiplicative R P
def good_trivialization_at_R (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) : Prop := bounded_integral_element_bounded_integrality D R ∧ matrix_degree_bounded.growth_param_conditions D c 𝔱 ∧ bounded_sum_inductive R 𝔱 ∧ vector_weight_support R c
def good_pair_with_structure (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) : Prop := matrix_determinant_diophantine_approximation.involutive_structure D y t ∧ exists_good_structure_data R D ∧ vector_weight_support R y ∧ ∀ i, neighborhood_structure R (t i)
def good_decomposition_data_basis_existence_decomposition (t : sq_matrix D.n ℚ) (H : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : vec_2 D.n ℝ) : Prop := algebra_homomorphism_data D t H φ c ∧ bounded_integral_element_bounded_integrality H R ∧ neighborhood_structure R φ ∧ vector_weight_support R c
variable {D} {m k : ℕ} (ρ : Fin D.n → sq_matrix m ℚ) (ψ a : sq_matrix m ℚ)
def good_automorphism_extension (y : vec_2 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : sq_matrix m ℚ) : Prop := matrix_determinant_diophantine_approximation.good_action_structure ρ ψ a y φ e ∧ neighborhood_structure R e ∧
  ∃ Ψ : sq_matrix m (MvPolynomial (Fin m × Fin m) ℚ), (∀ i j, analytic_path_structure R (Ψ i j)) ∧ ∀ g G : sq_matrix m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * map_ofReal_formula ψ * g = map_ofReal_formula ψ → g * (1 - map_ofReal_formula e) = 1 - map_ofReal_formula e → (∀ c ∈ commutes_with_all_tovs ρ a φ, map_ofReal_formula e * c * map_ofReal_formula e * g = g * (map_ofReal_formula e * c * map_ofReal_formula e)) →
    (∀ p ∈ Algebra.adjoin ℂ {map_ofReal_formula a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * map_ofReal_formula e = g * map_ofReal_formula e ∧
      Gᵀ * map_ofReal_formula ψ * G = map_ofReal_formula ψ ∧ (∀ c ∈ commutes_with_all_tovs ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * complex_matrix_linear_combination ρ x = complex_matrix_linear_combination ρ x' * G) ∧
      ∀ x, ∃ x', G * complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ x) = complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ x') * G
structure iterative_good_structure (y : vec_2 D.n ℝ) (z : sq_matrix m ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (e : Fin 2 → sq_matrix m ℚ) : Prop where
  exists_decomposition : quaternion_structure ρ ψ a y z t e ∧ good_pair_with_structure R D y t
  sz : m ≤ R ∧ (∀ i, neighborhood_structure R (ρ i)) ∧ neighborhood_structure R ψ ∧ neighborhood_structure R a ∧ theta_function_properties_trace_identities_and_valuation_bounds R z ∧ ∀ i, neighborhood_structure R (e i)
  sub : ∀ i, ∃ H φ c y' t', good_decomposition_data_basis_existence_decomposition R D (t i) H φ c ∧ good_pair_with_structure R H y' t' ∧ ∀ j, ∃ H' φ' c' e', good_decomposition_data_basis_existence_decomposition R H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ commutes_with_all_tovs ρ a φ, b * map_ofReal_formula e' = map_ofReal_formula e' * b) ∧ good_automorphism_extension R ρ ψ a (integrality_conditions_main φ y' + c) (φ * φ') e'
variable (D)
def main_hypothesis_bundle_derivations_valuations_frobenius (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) : Prop := ∃ m ρ ψ a z e, iterative_good_structure (m := m) R ρ ψ a y z t e
def exists_good_decomposition_basis_existence_decomposition : Prop := ∃ y t, main_hypothesis_bundle_derivations_valuations_frobenius R D y t
end
variable (F : Sc)

def bounded_coefficient_growth : Prop := ∀ R (σ τ : Type) [Fintype σ] (M : Matrix τ σ ℂ) (b : τ → ℂ) (E : filtration_structure_filtration_weight_decomposition), growth_param_conditions R → Fintype.card σ ≤ R → theta_function_properties_trace_identities_and_valuation_bounds R M → vector_weight_support R b →
  ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ vector_weight_support (F R) y ∧ ∀ j, y j ∈ E}) ∧
    ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ vector_weight_support (F R) y ∧ ∀ j, y j ∈ E) ∧
  ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ vector_weight_support (F R) y
def separable_element : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R (U V : nat_le_mul_class D.n), bounded_by_s_class R D.L → (cons_bit U ≤ Submodule.span ℂ {x ∈ cons_bit U | vector_weight_support R x} → bounded_sum_inductive (F R) U) ∧
  ((∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → bounded_sum_inductive (F R) U) ∧ (∀ y, D.matrix_entrywise_bounded_analytic y → vector_weight_support R y → bounded_sum_inductive (F R) (D.minimal_sub_object y)) ∧ (bounded_sum_inductive R U → (bounded_sum_inductive R V → bounded_sum_inductive (F R) (U ⊓ V)) ∧
    bounded_sum_inductive (F R) (D.exists_commute U) ∧ bounded_sum_inductive (F R) (D.shift_deriv U) ∧ (∀ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N → ∃ N' ≤ F R, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N') ∧ (∀ y, D.good_sequence_properties U y → U ≤ D.exists_commute U → vector_weight_support (F R) y) ∧
    ∃ (m : ℕ) (φ : Matrix (Fin D.n) (Fin m) ℤ), φ.rank = m ∧ theta_function_properties_trace_identities_and_valuation_bounds (F R) φ ∧ ∀ x, cast_vec_int_to_rat x ∈ U ↔ ∃ y, x = φ *ᵥ y)
def definable_lattice_transfer : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R k N (j : vec_2 D.n ℚ →ₗ[ℚ] sq_matrix k ℂ) (v : Fin N → vec_2 D.n ℚ), growth_param_conditions R → k ≤ R → N ≤ R → Function.Injective j →
  (∀ x y, j (ad D.L ℚ x *ᵥ y) = j x * j y - j y * j x) → ⊤ ≤ Submodule.span ℚ (Set.range v) → (∀ a, theta_function_properties_trace_identities_and_valuation_bounds R (j (v a))) →
  let Λ := Submodule.span ℤ (Set.range v)
  ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (β : _) (β' : _), D'.matroid_isomorphism D β ∧ D.matroid_isomorphism D' β' ∧ β * β' = 1 ∧ integrality_conditions_main β D'.y₀ = D.y₀ ∧ bounded_by_s_class (F R) D'.L ∧
    (∀ x, theta_function_properties_trace_identities_and_valuation_bounds R (j x) → vector_weight_support (F R) (β' *ᵥ x)) ∧ (∀ i, theta_function_properties_trace_identities_and_valuation_bounds (F R) (j (β *ᵥ Pi.single i 1))) ∧
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → ∀ x, x ∈ Λ ↔ ∃ z, x = β *ᵥ cast_vec_int_to_rat z)
def local_contractibility : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) β J E r (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r) U (P : root_data_structure D.L J E A U), D.matroid_isomorphism D' β →
  ∃ P' : root_data_structure D'.L (integrality_conditions_main β J) E A (U.map β.mulVecLin), P'.μ = P.μ ∧ (P.normalization_structure → P'.normalization_structure) ∧ ∀ i, P'.e i = map_ofReal_formula β *ᵥ P.e i ∧ P'.f i = map_ofReal_formula β *ᵥ P.f i

def bounded_by_power_of_scheme : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R J E r (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r) U (P : root_data_structure D.L J E A U), bounded_by_s_class R D.L → J ∈ D.X → matrix_entrywise_bounded_analytic E → multiplicative_submultiplicative R P →
  r ≤ D.n ∧ vector_weight_support (F R) P.c ∧ bounded_sum_inductive (F R) U ∧ (J ∈ real_span_lie U → vector_weight_support (F R) J)
def existence_axiom : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R J E r (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r) U (P : root_data_structure D.L J E A U) 𝔱 E₀, bounded_by_s_class R D.L → D.good_sequence_properties 𝔱 J → D.exists_commute 𝔱 = 𝔱 → bounded_sum_inductive R 𝔱 → bounded_moment_condition R E₀ →
  (∀ a ∈ 𝔱, ∀ i, ∃ l ∈ E₀, ad D.L ℂ (unit_conjugate (int_to_rat_coe a)) *ᵥ P.e i = l • P.e i) →
  ∃ P' : root_data_structure D.L J E₀ A U, multiplicative_submultiplicative (F R) P' ∧ P'.μ = P.μ ∧ ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i
def consequences : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → (∃ 𝔱, good_trivialization_at_R (F R) D D.y₀ 𝔱) ∧ (∀ 𝔱, matrix_degree_bounded.growth_param_conditions D D.y₀ 𝔱 → good_trivialization_at_R (F R) D D.y₀ 𝔱) ∧
  (∃ E, integral_decomposition_existence (F R) D E main_hypothesis_bundle_derivation_property_equivalence.holds_free_lattice_evaluation) ∧ ∀ E (p : main_hypothesis_bundle_derivation_property_equivalence D E), p.holds_free_lattice_evaluation → 0 < D.n → integral_decomposition_existence (F R) D E main_hypothesis_bundle_derivation_property_equivalence.holds_free_lattice_evaluation
def weight_inclusion : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D R → derivation_eval_structure (F R) (· ∈ D.X)
def existence_x : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R (O : Set (vec_2 D.n ℝ)), bounded_integral_element_bounded_integrality D R → IsOpen O → derivation_eval_structure R (· ∈ O) → (O ∩ D.X).Nonempty →
  ∃ y ∈ O, ∃ 𝔱, D.good_sequence_properties 𝔱 y ∧ D.exists_commute 𝔱 = 𝔱 ∧ bounded_sum_inductive (F R) 𝔱 ∧ vector_weight_support (F R) y
def coefficient_valuation_transfer : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D R → Lie.finite_dg_structure D.L → ∃ J ∈ D.X, ∃ E r A, matrix_entrywise_bounded_analytic E ∧ ∃ P : root_data_structure D.L J E (r := r) A ⊤,
  (∀ σ, dominant_weight_condition A (P.μ σ)) ∧ multiplicative_submultiplicative (F R) P ∧ vector_weight_support (F R) J
def property_holds_on_set (Q : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (E : filtration_structure_filtration_weight_decomposition) {r : ℕ} (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r), root_data_structure D.L D.y₀ E A ⊤ → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) E r (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r) (P : root_data_structure D.L D.y₀ E A ⊤) R, bounded_integral_element_bounded_integrality D R → matrix_entrywise_bounded_analytic E → multiplicative_submultiplicative R P → Q D E A P R
def column_operation_step : Prop := property_holds_on_set fun D E _ A P R => P.normalization_structure → ∀ (σ₀ : fixed_weight_structure) i, ∃ J ∈ D.X, ∃ P' : root_data_structure D.L J E A ⊤, P'.normalization_structure ∧ multiplicative_submultiplicative (F R) P' ∧ vector_weight_support (F R) J ∧
  (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧ ∀ σ, ¬ LT.A.transcendental_witness E σ σ₀ → P'.μ σ = P.μ σ
def conjugate_symmetry_step : Prop := property_holds_on_set fun D E r A P R => P.normalization_structure → ∀ μ : fixed_weight_structure → Fin r → ℤ, (∀ σ, W_x_T_l A (P.μ σ) (μ σ)) →
  (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) → ∃ J ∈ D.X, ∃ P' : root_data_structure D.L J E A ⊤, P'.normalization_structure ∧ P'.μ = μ ∧ multiplicative_submultiplicative (F R) P' ∧ vector_weight_support (F R) J
def combined_induction_conclusion : Prop := ∀ F, fast_growing_structure F → column_operation_step F → conjugate_symmetry_step (one_le_pow_2 (iterate_99 F))
def algebra_extension_step : Prop := property_holds_on_set fun D E' _ A P' R => ∀ E, matrix_entrywise_bounded_analytic E → E' ≤ E → bounded_moment_condition R E → ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), bounded_integral_element_bounded_integrality D' (F R) ∧
  theta_function_properties_trace_identities_and_valuation_bounds (F R) φ ∧ embedding_data_automorphic_transfer_framework D'.L D.L φ ∧ D'.y₀ = delta_to_real_matrix φ *ᵥ D.y₀ ∧
  (⊤ ≤ Submodule.span ℚ {v | ∃ ω ∈ W.commutant_of_lie_element D', ∃ x, v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
  ∃ P : root_data_structure D'.L D'.y₀ E A ⊤, P.normalization_structure ∧ P.μ = P'.μ ∧ multiplicative_submultiplicative (F R) P
def abelian_range_decomposition : Prop := property_holds_on_set fun D E r A P R => Lie.Ab A (Set.range P.μ) → ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ Q : LT.M.structure_lt_m D.L D.y₀ E s, diophantine_approximation_data_diophantine_homogeneous_fraction_bounds (F R) Q
def existence_of_main_setup : Prop := property_holds_on_set fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, morphism_data_spectral_diophantine_framework D D' α 0 ∧ neighborhood_structure (F R) α ∧ integral_decomposition_existence (F R) D' E fun _ => True
def function_growth_property : Prop := property_holds_on_set fun D _ _ A P R => D.y₀ = 0 ∨ Lie.Ab A (Set.range P.μ) → ∃ g ≤ F R, ∃ m ≤ F R, ∃ c : automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m,
  (∀ i, neighborhood_structure (F R) (c.ρ i)) ∧ (∀ i, neighborhood_structure (F R) (c.z i)) ∧ vector_weight_support (F R) c.t

def rank_preserving_integrality : Prop := ∀ (D H : data_bundle_almost_complex_lattice_automorphic) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, bounded_by_s_class R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → bounded_sum_inductive R (LinearMap.range φ.mulVecLin) → vector_weight_support R y → ad D.L ℝ (y - integrality_conditions_main φ H.y₀) * map_to_real_x φ = 0 →
  ∃ (H' : data_bundle_almost_complex_lattice_automorphic) (β : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.matroid_isomorphism H β ∧ integrality_conditions_main β H'.y₀ = H.y₀ ∧ bounded_integral_element_bounded_integrality H' (F R) ∧ theta_function_properties_trace_identities_and_valuation_bounds (F R) φ' ∧
    φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, cast_vec_int_to_rat x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def step_5_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D R → ∃ m ≤ F R, ∃ (H : Fin m → data_bundle_almost_complex_lattice_automorphic) (π : ∀ j, Matrix (Fin (H j).n) (Fin D.n) ℚ),
  (∀ j, Lie.finite_dg_structure (H j).L ∧ (H j).y₀ ≠ 0 ∧ D.Hom (H j) (π j) ∧ (π j).rank = (H j).n ∧ bounded_integral_element_bounded_integrality (H j) (F R) ∧ neighborhood_structure (F R) (π j)) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0
def direct_sum_construction : Prop := ∀ R m (H : Fin m → data_bundle_almost_complex_lattice_automorphic), growth_param_conditions R → m ≤ R → (∀ j, bounded_integral_element_bounded_integrality (H j) R) → ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ι : ∀ j, Matrix (Fin D.n) (Fin (H j).n) ℚ),
  bounded_integral_element_bounded_integrality D (F R) ∧ (∀ j, neighborhood_structure (F R) (ι j)) ∧ D.y₀ = ∑ j, map_to_real_x (ι j) *ᵥ (H j).y₀ ∧
  (∀ j x, ι j * ad (H j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, vec_2 (H j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, vec_2 (H j).n ℝ, ∑ j, map_to_real_x (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (H j).X) ∧
  ∀ E, matrix_entrywise_bounded_analytic E → (∀ j, ∃ p : main_hypothesis_bundle_derivation_property_equivalence (H j) E, p.holds_free_lattice_evaluation) → ∃ p : main_hypothesis_bundle_derivation_property_equivalence D E, p.holds_free_lattice_evaluation
def prime_field_extension : Prop := ∀ R (s : Finset filtration_structure_filtration_weight_decomposition) n, growth_param_conditions R → n ≤ R → (∀ E ∈ s, matrix_entrywise_bounded_analytic E ∧ bounded_moment_condition R E) → ∃ r ≤ F R, ∃ E, r.Prime ∧ 3 < r ∧ matrix_entrywise_bounded_analytic E ∧ bounded_moment_condition (F R) E ∧
  weight_data_structure_analytic_structural_axioms r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def reduction_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D R → ∃ D' α z U₀, morphism_data_spectral_diophantine_framework D D' α z ∧ good_subspace_with_prime_rank (F R) D' U₀ ∧ neighborhood_structure (F R) α ∧ vector_weight_support (F R) z ∧
  ∀ y ∈ D.X, map_to_real_x α *ᵥ y + z ∈ real_span_lie U₀
def main_proposal_statement : Prop := ∀ F, fast_growing_structure F → bounded_by_power_of_scheme F → consequences F → coefficient_valuation_transfer F → conjugate_symmetry_step F → algebra_extension_step F → existence_of_main_setup F → rank_preserving_integrality F → step_5_property F → direct_sum_construction F → prime_field_extension F → reduction_existence (iterate_99 F)
def all_decomposable : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, irreducibility_and_nonzero D → matrix_determinant_diophantine_approximation.growth_param_conditions D → exists_good_structure_data R D → ∃ y t m ϱ ψ a z e, iterative_good_structure (D := D) (m := m) (F R) ϱ ψ a y z t e ∧
  (over_morphism_component_properties ψ * NormedSpace.exp ((Real.pi / 2) • matrix_factorization_inductive.eval2_hom_from_subring ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ vanishing_ideal_cone_geometry (F R) q ∧ ∀ i, ∀ y ∈ D.X, integrality_conditions_main (t i) y = y →
    ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v → ((∑ k, v k • over_morphism_component_properties (ϱ k)) ^ 2 * over_morphism_component_properties (e i)).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)
def extension_without_nonempty_condition : Prop := ∀ (D₁ : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D₁ R → irreducibility_and_nonzero D₁ → (¬ ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D₁.L D₁.y₀ g m)) →
  ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ), ∃ X ≤ F R, good_subspace_with_prime_rank (F R) D (LinearMap.range ι.mulVecLin) ∧ exists_good_decomposition_basis_existence_decomposition (F R) D ∧ theta_functoriality D₁ D ι 1 X ∧ neighborhood_structure (F R) ι
def combined_proposal : Prop := ∀ F, fast_growing_structure F → coefficient_valuation_transfer F → conjugate_symmetry_step F → algebra_extension_step F → prime_field_extension F → all_decomposable F → extension_without_nonempty_condition (iterate_99 F)
def prime_existence_in_cover : Prop := ∀ R D U₀, good_subspace_with_prime_rank R D U₀ → ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ real_span_lie U₀ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y

def basis_diagonalization : Prop := ∀ D c 𝔱 R, good_trivialization_at_R R D c 𝔱 → (∀ U, matrix_degree_bounded.good_submodule_condition c 𝔱 U → bounded_sum_inductive (F R) U) ∧ {U | matrix_degree_bounded.good_submodule_condition c 𝔱 U}.ncard ≤ F R ∧
  ∃ e : Module.Basis (Fin D.n) ℂ (vec_2 D.n ℂ), (∀ i, vector_weight_support (F R) (e i)) ∧ ∀ i, (∀ h ∈ cons_bit 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧
    ∀ g : sq_matrix D.n ℂ, (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ cons_bit 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
end fast_growing_bounds_algebraic.basis_existence_decomposition
