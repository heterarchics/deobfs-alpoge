import Proofs.bounded_cocycle_span
import Proofs.lie_subalgebra_bounded_degree

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t bounded_rational_point fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step compatible_family_truncated_gauge_approximation sub_module_closure_inductive bounded_prime_ideal analytic_function_algebraic_dependence exponential_growth_rate integrated)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def bounded_coefficient_proposition : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → matrix_quadratic_form_bounds.number_theoretic_transfer.cocycle_like_condition y → 2 ≤ B → (∀ k γ, sub_module_closure_inductive A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, fraction_ring_embedding K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
structure triangular_structure {G : Type} [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) (π : Bool → G →* multiplicative_submultiplicative g) (𝒯 : Set (Bool → triplet_structure (g + r))) : Prop where
  mem : ∀ T ∈ 𝒯, ∀ j, T j ∈ extended_siegel_domain g r
  h_fixes_low_vectors : ∀ j γ, fixes_low_vectors (ρ j γ) ∧ (π j γ).1 = submatrix_top_left_sum_type (ρ j γ).1
  lift_matrix_invariance : ∀ γ, ∀ T ∈ 𝒯, (fun j => multiplicative_action_instance (ρ j γ).1 (T j)) ∈ 𝒯
  pure : compatible_family_truncated_gauge_approximation π ((fun T j => delta_i (T j)) '' 𝒯)
  mon : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G), ∀ Y : matrix_over (exists_renaming_subgroup g r) ℚ, is_block_upper_triangular Y →
    let D := to_onnf_abbrev (combine_integrals (T false) (T true)) - to_onnf_abbrev (combine_integrals (T' false) (T' true))
    D * toC Y - toC Y * D = ∑ i, c i • toC (omega_is_good (map_finset_sum_matrix (ρ false (γ i)).1 (ρ true (γ i)).1) * Y *
      omega_is_good (map_finset_sum_matrix (ρ false (γ i))⁻¹.1 (ρ true (γ i))⁻¹.1) - Y)
def combined_implications : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (𝔲 : Sub r), triangular_structure ρ π 𝒯 → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → ∀ s ∈ 𝒯,
  ∃ 𝔞 : Lie (g + r), (∀ A, A ∈ 𝔞 ↔ ∀ γ, omega_is_good (ρ true γ).1 * A * omega_is_good (ρ true γ)⁻¹.1 ∈ lie_subalgebra_construction 𝔲 (s true)) ∧
    (∀ T ∈ 𝒯, theta_series_lie_algebra.compatible_tau_lie 𝔞 (T true)) ∧ theta_series_lie_algebra.shifted_set 𝔞 (s true) ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 (s true)) (s true) ∧
    ∀ A, is_block_upper_triangular A → A ∈ (lie_subalgebra_construction 𝔲 (s true)).normalizer → A ∈ lie_subalgebra_construction 𝔲 (s true)
def nonarchimedean_approximation : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (𝔲 : Sub r) b, triangular_structure ρ π 𝒯 → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
  b ∈ extended_siegel_domain g r → (fun _ => b) ∈ closure 𝒯 → ∀ s ∈ 𝒯,
  (∀ γ, matrix_quadratic_form_bounds.compatible_data (omega_is_good (ρ true γ * (ρ false γ)⁻¹).1) (lie_subalgebra_construction 𝔲 (s true)) (lie_subalgebra_construction 𝔲 (s true))) →
    ∀ T ∈ 𝒯, to_onnf_abbrev (T true) - to_onnf_abbrev (T false) ∈ cons_bit (lie_subalgebra_construction 𝔲 (s true))
def uniform_bound_proposition : Prop := ∀ g r M (Y : ℕ), ∃ B : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : multiplicative_submultiplicative (g + r)) (N : ℕ) t, triangular_structure ρ π 𝒯 → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → fixes_low_vectors κ → shift_le_out Y κ.1 → b ∈ extended_siegel_domain g r →
  (fun j => cond j (multiplicative_action_instance κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) N →
  bounded_rational_submodule (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (combine_integrals (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, matrix_quadratic_form_bounds.compatible_data (omega_is_good (ρ true γ * κ * (ρ false γ)⁻¹).1) (lie_subalgebra_construction 𝔲 (s false)) (lie_subalgebra_construction 𝔲 (s true))) →
    ∀ α : Bool → multiplicative_submultiplicative (g + r), (∀ j, fixes_low_vectors (α j)) → (α true)⁻¹ * κ * α false ∈ star_preserves_lie_bracket g r M →
      main_conjunction_structure (M := M) 𝔲 N B (multiplicative_action_instance (α false)⁻¹.1 (s false)) (multiplicative_action_instance (α true)⁻¹.1 (s true)) (.inl t)
def idempotent_existence_proposition : Prop := ∀ g (𝔥 : Lie g) (τ : triplet_structure g) (ν : matrix_over g ℚ), matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ → ν ∈ 𝔥.normalizer → anti_commutes_with_J ν → IsNilpotent ν → ν ≠ 0 →
  ∃ (𝔰 : Lie g) (ε : matrix_over g ℚ), (∀ 𝔞 : Lie g, ν ∈ 𝔞 → matrix_quadratic_form_bounds.minimal_sub_object τ ≤ 𝔞.normalizer → matrix_quadratic_form_bounds.product_height 𝔥 τ = matrix_quadratic_form_bounds.sd τ → 𝔰 ≤ 𝔞) ∧ 𝔰 ≤ 𝔥 ∧
    ε * ε = ε ∧ εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε ∧ ε ∈ Algebra.adjoin ℚ (𝔰 : Set (matrix_over g ℚ)) ∧
    (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ A ∈ 𝔰, ε * A = A) ∧
    (∀ (κ : Type) (U : Submodule ℚ (Matrix (fin_g_coproduct g) κ ℚ)), (∀ A ∈ 𝔰, ∀ v ∈ U, A * v ∈ U) → ∀ v ∈ U,
      ε * v ∈ Submodule.span ℚ {x | ∃ A ∈ 𝔰, ∃ w ∈ U, x = A * w}) ∧
    ∀ τ', matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ' → 0 < matrix_quadratic_form_bounds.product_height 𝔰 τ' ∧ ∀ Y ∈ real_span_lie 𝔥 ⊓ mono_order τ', toR ε * Y ∈ real_span_lie 𝔰
def unipotent_element_bound_proposition : Prop := ∀ g r, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (R : G) (N : ℕ), triangular_structure ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → anti_commutes_with_J ((ρ true R).1 - 1) → submatrix_top_left_sum_type (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) N → (∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (combine_integrals (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, omega_is_good ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (lie_subalgebra_construction (symmetric_submodule r) (s true)).normalizer) → bounded_by_X ((N + 2) ^ c) (s true)
def p_prime_in_ring {d e : Type} (S : Set (full_point (exists_renaming_subgroup g r) d e)) : Set (Bool → triplet_structure (g + r)) := (fun p j => coordinate_growth_bound j p.2.1) '' S
def main_decomposition_proposition : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point (exists_renaming_subgroup g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  transfer_structure_embedding_tower_proportionality c₀ X h S Γ ρ → ∃ s y n β affine_transform T π, ∃ (A : Set Γ) (α : Bool → multiplicative_submultiplicative (g + r)), bounded_commuting_family (int_to_complex_polynomial h) S Γ ρ X s y n β affine_transform T ∧
    triangular_structure ρ π (p_prime_in_ring S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, fixes_low_vectors (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      shift_le_out (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ shift_le_out (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : multiplicative_submultiplicative (g + r)) b, fixes_low_vectors κ → has_limit_in_set (fun u => coordinate_growth_bound false (β i u).1) b → has_limit_in_set (fun u => coordinate_growth_bound true (β i u).1) (multiplicative_action_instance κ.1 b) →
      shift_le_out (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ p_prime_in_ring S, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (X ^ c) ∧
      bounded_rational_submodule (lie_subalgebra_construction ⊥ (combine_integrals (multiplicative_action_instance (α false).1 (a false)) (multiplicative_action_instance (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ p_prime_in_ring S, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (combine_integrals (P false) (P true))
def main_conjecture_nine_hypotheses : Prop := matrix_quadratic_form_bounds.number_theoretic_transfer.ring_homomorphism_properties → matrix_quadratic_form_bounds.number_theoretic_transfer.subvariety_rank_equivalence → symplectic_action_axioms_theta_series_lie_algebra → pair_product_compatibility_axioms → bounded_coefficient_proposition → uniform_bound_proposition → unipotent_element_bound_proposition → main_decomposition_proposition → main_existence_statement_height_bounds_and_theta_series_approximation_5

def flat_instance_indexed_norm_entropy_fiber : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k], (∀ (ι : Type) (s : Finset ι) (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ) Q,
    (∀ i ∈ s, p_adic_condition k (P i) (t i)) → (∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, P i O) →
      p_adic_condition k Q (∑ i ∈ s, t i)) ∧
  (∀ N : ℕ, 0 < N → p_adic_condition k (fun O => O.valuation (N : ℂ) < 1) (Real.log N)) ∧
  (∀ (x : k) (A : ℕ), x ≠ 0 → 0 < A → p_adic_condition k (fun O => ∃ π : k, O.valuation (π : ℂ) < 1 ∧
    O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A) (Height.logHeight₁ x / Module.finrank ℚ k / A)) ∧
  ∀ (k' : vector_field_and_frame_conditions) [NumberField k'] P t (e : ℕ), k ≤ k' → (p_adic_condition k P t → p_adic_condition k' P t) ∧
    (Module.finrank ℚ k' ≤ e * Module.finrank ℚ k → p_adic_condition k' P t → p_adic_condition k P (e * t))
def schmidt_subspace_bound_height_bounds_and_theta_series_approximation : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ),
  x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B → 0 < M₀ →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  p_adic_condition k (fun O => O.valuation (z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) →
    O'.valuation x ≤ O'.valuation (z : ℂ) ^ M₀) ((Real.log B + D * ht y) / M₀)
def bilinear_evaluation_property : Prop := ∀ g M, Lw g M → ∀ r (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y (O : ValuationSubring ℂ) (π : k)
  (c : optional_ordered_pair r → separating_model_data g M) (κ : neighborhood_structure r ℚ) (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ), family_of_points M T k y → O.valuation (M : ℂ) = 1 → divisibility_and_valuation_minimization M T O →
  O.valuation (π : ℂ) < 1 → π ≠ 0 → κ.IsSymm → (∀ o c', O.valuation (theta_series_lie_algebra.co M T (o, c')) ≤ O.valuation (theta_series_lie_algebra.co M T (o, c o))) →
  (∀ o, mod_p_map κ o = a o ∧ O.valuation (theta_series_lie_algebra.co M T (some o, c (some o)) / theta_series_lie_algebra.co M T (none, c none)) = O.valuation (π : ℂ) ^ a o) →
    submodule_of_sub 0 0 0 κ ∈ theta_series_lie_algebra.minimal_sub_object T
def floor_power_bound_existence : Prop := ∀ g r, ∃ c : ℕ, ∀ (X : ℝ) (𝔲 : Sub r), automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → ∀ T ∈ extended_siegel_domain g r, bounded_by_X X T → exists_nontrivial_section_with_bound 𝔲 (⌊(X + 2) ^ c⌋₊) T
def descent_with_degree_bound_height_bounds_and_theta_series_approximation : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, ∃ c : ℕ, ∀ (X : ℝ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, 2 ≤ X →
  family_of_points M T k y → bounded_by_X X T → ∃ g₀ < g, ∃ (T₀ : triplet_structure (g₀ + r)) (theta_series_sub : Sub r) (k₀ : vector_field_and_frame_conditions) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ family_of_points M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ automorphic_data_structure_automorphic_equivariance_bounds theta_series_sub ∧
    ∀ (σ : ℂ ≃+* ℂ) T' union_finset 𝔲 (Y : ℝ), automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M → F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T' →
      F.filtered_module_data (extended_siegel_domain g₀ r) (theta_series_lie_algebra.co M) σ T₀ union_finset → lie_algebra_approximation_property (𝔲 ⊔ theta_series_sub) Y union_finset T₀ → lie_algebra_approximation_property 𝔲 ((X + Y) ^ c) T' T
def filtration_structure_module_map_teichmuller_2 : Prop := ∀ g, chain_threshold_structure (Lw g)
def conjecture_variant_a_twelve_hypotheses : Prop := filtration_structure_module_map_teichmuller_2 → flat_instance_indexed_norm_entropy_fiber → bilinear_evaluation_property → germ_valuation_axioms → measurable_bounded_measurable_bounded_integrability → orbit_decomposition_axioms → orbit_stabilizer_axioms → stabilizer_classification_axioms → pair_product_compatibility_axioms → bounded_integer_linear_systems → apply_h_to_D_from_S2 → pairwise_with_divisibility
def conjecture_variant_b_nine_hypotheses : Prop := filtration_structure_module_map_teichmuller_2 → flat_instance_indexed_norm_entropy_fiber → galois_equivariance_prop → base_data_existence_prop → floor_power_bound_existence → descent_with_degree_bound_height_bounds_and_theta_series_approximation → pairwise_with_divisibility → main_density_or_bound → trivial_condition_all_g
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
