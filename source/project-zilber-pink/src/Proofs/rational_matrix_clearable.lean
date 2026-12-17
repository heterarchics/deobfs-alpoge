import Proofs.theta_series_torus_lattice
import Proofs.triangular_lie_ideal

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property bounded_by_X descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def is_clearable_by_scaling {m n : Type} (D : ℕ) (α : Matrix m n ℚ) : Prop := 0 < D ∧ ∃ A : Matrix m n ℤ, A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def theta_function_properties_trace_identities_and_valuation_bounds {m n : Type} (X : ℕ) (α : Matrix m n ℚ) : Prop := ∃ (D : ℕ) (A : Matrix m n ℤ), 0 < D ∧ D ≤ X ∧
  (∀ i j, |A i j| ≤ X) ∧ A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def digit_weighted_with_piecewise_gamma (r : ℕ) : Matrix (Fin (r + r)) (Fin r) ℤ := (1 : Matrix (Fin r) (Fin r) ℤ).submatrix (Fin.addCases id id) id
def combine_tori (T₀ : triplet_structure (g₀ + r)) (T₁ : triplet_structure (g₁ + r)) : triplet_structure ((g₀ + g₁) + r) := pull ((digit_weighted_with_piecewise_gamma r).map Int.cast) (combine_integrals T₀ T₁)
def ih (r : ℕ) (f : Fin g₀ → Fin g) : Fin (g₀ + r) → Fin (g + r) :=
  Fin.addCases (fun i => Fin.castAdd r (f i)) (Fin.natAdd g)
def core_morphism_map (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : Matrix (fin_g_coproduct g) (fin_g_coproduct g₀) R := (1 : matrix_over g R).submatrix id (Sum.map f f)
def up {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : matrix_over g₀ R) : matrix_over g R := core_morphism_map R f * A * (core_morphism_map R f)ᵀ
def pushforward_lie_algebra (f : Fin g₀ → Fin g) (𝔩 : Lie g₀) : Lie g := LieSubalgebra.lieSpan ℚ _ (up f '' (𝔩 : Set (matrix_over g₀ ℚ)))
def orbit_embedding {R : Type} (w : theta_series_lie_algebra.is_product_function g r R) : fin_g_coproduct g × Fin r → R := fun p => w p.1 p.2
def trace_equality_condition (τ : triplet_structure g) (D : ℕ) (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ) : Prop := 0 < D ∧ P * P = (D : ℤ) • P ∧
  Pᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) * P ∧ bilinear_form_shift_operator.map_int_to_rat P ∈ bilinear_form_shift_operator.commutant_of_J (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ))
def symplectic_structure (D : ℕ) (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ) (w : theta_series_lie_algebra.is_product_function g r ℚ) : Prop := bilinear_form_shift_operator.map_int_to_rat P *ᵥ orbit_embedding w = (D : ℚ) • orbit_embedding w
def minimal_idempotent_structure (M : ℕ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) : Prop := T ∈ extended_siegel_domain g r ∧ FiniteDimensional ℚ k ∧ height_bounds_and_theta_series_approximation.epsilon_M M ∈ k ∧ triangular_group_structure k (co M T)
def bounded_lie_submodule_condition (Y : ℕ) (𝔨 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (L : Sub r) : Prop :=
  principal_element_conditions 𝔨 B L ∧ bounded_rational_submodule 𝔨.toSubmodule Y ∧ bounded_rational_submodule B Y ∧ bounded_rational_submodule L Y
def good_valuation_subring_valuation_integral_closure_convergence (𝔨 : Lie g₁) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g₁ r ℚ)) (L : Sub r) (T : triplet_structure ((g₀ + g₁) + r)) : Prop :=
  theta_series_lie_algebra.shifted_set (pushforward_lie_algebra (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) T ⊆ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.minimal_sub_object T) T
def decomposition_existence_structure_compatibility_and_submodule_decomposition (Y : ℕ) (T : triplet_structure ((g₀ + g₁) + r)) : Prop := ∃ (α : matrix_over ((g₀ + g₁) + r) ℚ) (D : ℕ), ∃ T₀ ∈ extended_siegel_domain g₀ r,
  ∃ T₁ ∈ extended_siegel_domain g₁ r, ∃ 𝔨 B L, stabilizes_low_vectors α ∧ is_clearable_by_scaling D α ∧ D ≤ Y ∧ mobius_transform_matrix_quadratic_form_bounds α T = combine_tori T₀ T₁ ∧ bounded_lie_submodule_condition Y 𝔨 B L ∧ matrix_quadratic_form_bounds.good_sequence_properties 𝔨 (delta_i T₁) ∧
    abs_ev T₁ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ good_valuation_subring_valuation_integral_closure_convergence 𝔨 B L (combine_tori T₀ T₁)

def step_2_commutator_property : Prop := ∀ g, ∃ c : ℕ, ∀ (X : ℕ) (ε : matrix_over g ℚ), theta_function_properties_trace_identities_and_valuation_bounds X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, theta_function_properties_trace_identities_and_valuation_bounds ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : fin_g_coproduct g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def approximation_existence_structure_compatibility_and_submodule_decomposition : Prop := ∀ g r, ∃ c : ℕ, ∀ (α : matrix_over (g + r) ℚ) D, stabilizes_low_vectors α → is_clearable_by_scaling D α → ∃ γ, fixes_low_vectors γ ∧ theta_function_properties_trace_identities_and_valuation_bounds ((D + 2) ^ c) (omega_is_good γ.1 * α)
def approximation_pair_existence : Prop := ∀ g r, ∃ c : ℕ, ∀ (α α' : matrix_over (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', stabilizes_low_vectors α → stabilizes_low_vectors α' → is_clearable_by_scaling D α →
  is_clearable_by_scaling D α' → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → lie_algebra_approximation_property 𝔲 Y T T' → lie_algebra_approximation_property 𝔲 ((D + Y + 2) ^ c) (mobius_transform_matrix_quadratic_form_bounds α T) (mobius_transform_matrix_quadratic_form_bounds α' T')
def killing_form_nilpotent_trichotomy_lie_adjoint_and_bilinear_forms : Prop := ∀ r, ∃ c : ℕ, ∀ (L : Sub r) (Y : ℕ), automorphic_data_structure_automorphic_equivariance_bounds L → bounded_rational_submodule L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → neighborhood_structure r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : neighborhood_structure r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ extend_scalars_submodule_theta_series_lie_algebra K L
def algebraic_structure_statement : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ symm_implies g, ∀ (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (Y : ℕ), bounded_rational_submodule B Y →
  (∀ w ∈ B, cast_to_complex τ * map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ trace_equality_condition τ D P ∧ ∀ w, w ∈ B ↔ symplectic_structure D P w
def galois_orbit_coverage : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ symm_implies g, ∀ D (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ), trace_equality_condition τ D P →
  ∃ (γ : multiplicative_submultiplicative g) (𝔨 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)), matrix_quadratic_form_bounds.good_sequence_properties 𝔨 (multiplicative_action_instance γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    bounded_rational_submodule 𝔨.toSubmodule ((D + 2) ^ c) ∧ bounded_rational_submodule B ((D + 2) ^ c) ∧ ∀ w : theta_series_lie_algebra.is_product_function g r ℚ, omega_is_good γ.1 * w ∈ B ↔ symplectic_structure D P w
def conjugation_matrix_compatibility : Prop := ∀ g r σ (τ τ' : triplet_structure g) u D (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ), is_Galois_equivariant_pair σ τ τ' u → trace_equality_condition τ D P →
  ∃ P', trace_equality_condition τ' D P' ∧ ∀ N : ℕ, 0 < N → number_theoretic_transfer.p_adic_valuation_bound_spectral_decomposition_core N (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (u N) * P - P' * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (u N))
def existence_with_lie_condition : Prop := ∀ g r, ∃ c : ℕ, ∀ σ (T T' : triplet_structure (g + r)) u (Y : ℕ) 𝔨 B L, compatible_isomorphism_structure σ T T' u → bounded_lie_submodule_condition Y 𝔨 B L →
  theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) T → ∃ β D h_finite_sub B', stabilizes_low_vectors β ∧ is_clearable_by_scaling D β ∧ D ≤ (Y + 2) ^ c ∧ bounded_lie_submodule_condition ((Y + 2) ^ c) h_finite_sub B' L ∧
    theta_series_lie_algebra.good_sequence_properties (mk true h_finite_sub B' L) (mobius_transform_matrix_quadratic_form_bounds β T')
def direct_sum_construction : Prop := ∀ g₀ g₁, ∀ τ₀ ∈ symm_implies g₀, ∀ τ₁ ∈ symm_implies g₁, ∀ y : fin_g_coproduct (g₀ + g₁) → ℝ,
  theta_series_sum_theta_series_lie_algebra (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ₀ 0 0 τ₁)) y =
    theta_series_sum_theta_series_lie_algebra τ₀ (y ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) * theta_series_sum_theta_series_lie_algebra τ₁ (y ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 : Prop := ∀ g₀ g r (f : Fin g₀ → Fin g), Function.Injective f → Function.Injective (ih r f) ∧
  (∀ (R : Type) [CommRing R], (core_morphism_map R f)ᵀ * core_morphism_map R f = 1 ∧ J (Fin g) R * core_morphism_map R f = core_morphism_map R f * J (Fin g₀) R ∧
    ∀ j, core_morphism_map R (ih r f) *ᵥ low R g₀ j = low R g j) ∧
  (∀ (R : Type) [Field R] c a (v : theta_series_lie_algebra.is_product_function g₀ r R) S, up (ih r f) (submodule_of_sub c a v S) = submodule_of_sub c (up f a) (core_morphism_map R f * v) S) ∧
  ∀ 𝔩 : Lie g₀, (∀ A, A ∈ pushforward_lie_algebra f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀) ∧ ∀ Y, Y ∈ theta_series_lie_algebra.cons_bit (pushforward_lie_algebra f 𝔩) ↔ ∃ Y₀ ∈ theta_series_lie_algebra.cons_bit 𝔩, Y = up f Y₀
def integral_power_series_subring : Prop := ∀ g₀ g₁ r, (∀ T₀ ∈ extended_siegel_domain g₀ r, ∀ T₁ ∈ extended_siegel_domain g₁ r, combine_tori T₀ T₁ ∈ extended_siegel_domain (g₀ + g₁) r ∧
    cast_to_complex (delta_i (combine_tori T₀ T₁)) = up (Fin.castAdd g₁) (cast_to_complex (delta_i T₀)) + up (Fin.natAdd g₀) (cast_to_complex (delta_i T₁)) ∧
    abs_ev (combine_tori T₀ T₁) = core_morphism_map ℝ (Fin.castAdd g₁) * abs_ev T₀ + core_morphism_map ℝ (Fin.natAdd g₀) * abs_ev T₁ ∧ at_5 (combine_tori T₀ T₁) = at_5 T₀ + at_5 T₁ ∧
    to_onnf_abbrev (combine_tori T₀ T₁) = up (ih r (Fin.castAdd g₁)) (to_onnf_abbrev T₀) + up (ih r (Fin.natAdd g₀)) (to_onnf_abbrev T₁) - I • theta_series_lie_algebra.toC (central_element (g₀ + g₁) r) ∧
    (∀ S : triplet_structure r, S.IsSymm → combine_tori (T₀ + corner_pair g₀ S) (T₁ + corner_pair g₁ (-S)) = combine_tori T₀ T₁) ∧
    (∀ M o (c : separating_model_data (g₀ + g₁) M), co M (combine_tori T₀ T₁) (o, c) = co M T₀ (o, c ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) *
      co M T₁ (o, c ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))) ∧
    ∀ β D, stabilizes_low_vectors β → is_clearable_by_scaling D β → ∃ β', stabilizes_low_vectors β' ∧ is_clearable_by_scaling D β' ∧ mobius_transform_matrix_quadratic_form_bounds β' (combine_tori T₀ T₁) = combine_tori T₀ (mobius_transform_matrix_quadratic_form_bounds β T₁)) ∧
  ∀ T ∈ extended_siegel_domain (g₀ + g₁) r, cast_to_complex (delta_i T) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * cast_to_complex (delta_i T) →
    ∃ T₀ ∈ extended_siegel_domain g₀ r, ∃ T₁ ∈ extended_siegel_domain g₁ r, T = combine_tori T₀ T₁
def filtration_subset_inclusion : Prop := ∀ g r (T : triplet_structure (g + r)) 𝔨 B L, principal_element_conditions 𝔨 B L → theta_series_lie_algebra.compatible_tau_lie (mk false 𝔨 B L) T →
  L ≤ Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = make_tuple b b'} → (∀ b ∈ B, submodule_of_sub 0 0 b 0 ∈ combined_lie_algebra (symmetric_submodule r) T) →
  matrix_quadratic_form_bounds.shifted_set 𝔨 (delta_i T) ⊆ matrix_quadratic_form_bounds.shifted_set (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) (delta_i T) → theta_series_lie_algebra.shifted_set (mk false 𝔨 B L) T ⊆ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.minimal_sub_object T) T
def height_bound_monomial_system : Prop := ∀ g r, ∃ c : ℕ, ∀ X : ℝ, ∀ T ∈ extended_siegel_domain g r, bounded_by_X X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ decomposition_existence_structure_compatibility_and_submodule_decomposition Y (h ▸ T : triplet_structure ((g₀ + g₁) + r))
def measure_approximation_existence : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (T : triplet_structure (g + r)) k σ, minimal_idempotent_structure M T k → lie_algebra_height_and_submodule.symplectic_structure k σ → ∃ u, compatible_isomorphism_structure σ T T u
def measure_rank_bound : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, ∃ c : ℕ, ∀ (T : triplet_structure (g + r)) k α D, minimal_idempotent_structure M T k → stabilizes_low_vectors α → is_clearable_by_scaling D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ minimal_idempotent_structure M (mobius_transform_matrix_quadratic_form_bounds α T) k' ∧
    minimal_height_height_bounds_and_theta_series_approximation (co M (mobius_transform_matrix_quadratic_form_bounds α T)) ≤ (D + 2) ^ c * (minimal_height_height_bounds_and_theta_series_approximation (co M T) + 1)
def measure_block_decomposition_bound : Prop := ∀ g₁, chain_threshold_structure fun M => ∀ g₀ r, ∃ c : ℕ, ∀ T₀ ∈ extended_siegel_domain g₀ r, ∀ T₁ ∈ extended_siegel_domain g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  minimal_idempotent_structure M (combine_tori T₀ T₁) k → bounded_lie_submodule_condition Y 𝔨 B L → matrix_quadratic_form_bounds.good_sequence_properties 𝔨 (delta_i T₁) → abs_ev T₁ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B → ∃ (S : triplet_structure r) (k' : vector_field_and_frame_conditions), S.IsSymm ∧
    at_5 T₁ - S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ minimal_idempotent_structure M (T₀ + corner_pair g₀ S) k' ∧
    minimal_height_height_bounds_and_theta_series_approximation (co M (T₀ + corner_pair g₀ S)) ≤ (Y + 2) ^ c * (minimal_height_height_bounds_and_theta_series_approximation (co M (combine_tori T₀ T₁)) + 1)
def filtration_pair_compatibility : Prop := ∀ g₀ g₁ r (T₀ union_finset : triplet_structure (g₀ + r)) (T₁ T₁' : triplet_structure (g₁ + r)) (N : ℕ) (Y : ℝ) 𝔨 B h_finite_sub B' (L 𝔲 : Sub r),
  bounded_lie_submodule_condition N 𝔨 B L → bounded_lie_submodule_condition N h_finite_sub B' L → theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) T₁ → theta_series_lie_algebra.good_sequence_properties (mk true h_finite_sub B' L) T₁' → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
  good_valuation_subring_valuation_integral_closure_convergence 𝔨 B L (combine_tori T₀ T₁) → lie_algebra_approximation_property (𝔲 ⊔ L) Y union_finset T₀ → lie_algebra_approximation_property 𝔲 (N + Y) (combine_tori union_finset T₁') (combine_tori T₀ T₁)

def ext_implies_approximation_existence : Prop := Ext → approximation_existence_structure_compatibility_and_submodule_decomposition
def ext_implies_approximation_pair_existence : Prop := Ext → pair_product_compatibility_axioms → approximation_existence_structure_compatibility_and_submodule_decomposition → approximation_pair_existence
def ext_implies_symmetric_matrix_orthogonality_structure_compatibility_and_submodule_decomposition_2 : Prop := Ext → killing_form_nilpotent_trichotomy_lie_adjoint_and_bilinear_forms
def ext_implies_valuation_bound_for_polynomial : Prop := Ext → algebraic_structure_statement
def ext_implies_stabilizer_conjugation_bound : Prop := Ext → galois_orbit_coverage
def ext_implies_conjugation_matrix_compatibility : Prop := Ext → conjugation_matrix_compatibility
def auxiliary_theorem_from_core : Prop := Ext → killing_form_nilpotent_trichotomy_lie_adjoint_and_bilinear_forms → algebraic_structure_statement → galois_orbit_coverage → conjugation_matrix_compatibility → existence_with_lie_condition
def main_conjecture_implies_slice_dimension_bound : Prop := Ext → ultrafilter_limit_structure_probabilistic_independence_bounds_3
def ext_implies_nonvanishing_product_chain : Prop := Ext → pair_product_compatibility_axioms → direct_sum_construction → ultrafilter_limit_structure_probabilistic_independence_bounds_3 → integral_power_series_subring
def ext_implies_filtration_subset_inclusion : Prop := Ext → filtration_subset_inclusion
def ext_implies_lifting_property_chain : Prop := Ext → step_2_commutator_property → ultrafilter_limit_structure_probabilistic_independence_bounds_3 → integral_power_series_subring → filtration_subset_inclusion → height_bound_monomial_system
def ext_implies_measure_approximation_structure_compatibility_and_submodule_decomposition : Prop := Ext → measure_approximation_existence
def ext_implies_measure_rank_bound_chain : Prop := Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → universal_product_expansion_holds → prime_ideal_divisibility_tools → measure_approximation_existence → theta_value_rationality_bound → measure_rank_bound
def ext_implies_character_exponential_bound_chain : Prop := Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → universal_product_expansion_holds → algebraic_structure_statement → prime_ideal_divisibility_tools → measure_approximation_existence → theta_value_rationality_bound → character_exponential_field_bound
def ext_implies_uniform_exponent_chain : Prop := Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → killing_form_nilpotent_trichotomy_lie_adjoint_and_bilinear_forms → integral_power_series_subring → character_exponential_field_bound → measure_block_decomposition_bound
def ext_implies_filtration_pair_compatibility_chain : Prop := Ext → orbit_topology_axioms → pair_product_compatibility_axioms → ultrafilter_limit_structure_probabilistic_independence_bounds_3 → integral_power_series_subring → filtration_pair_compatibility
def implication_chain_prop_structure_compatibility_and_submodule_decomposition : Prop := Ext → composition_compatibility_prop_theta_series_lie_algebra → quotient_ker_one_minus_sigma_mod_range → approximation_pair_existence → existence_with_lie_condition → integral_power_series_subring → height_bound_monomial_system → measure_rank_bound → measure_block_decomposition_bound → filtration_pair_compatibility → descent_with_degree_bound_height_bounds_and_theta_series_approximation
end theta_series_lie_algebra.derivation_eval_structure
