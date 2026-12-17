import Proofs.iterated_power_tower
import Proofs.theta_approximation_bounds
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t bounded_rational_point fraction_ring_embedding lift_zmod_equidistribution_approximation compatible_family_truncated_gauge_approximation sub_module_closure_inductive bounded_prime_ideal analytic_function_algebraic_dependence exponential_growth_rate integrated)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
open approximation_growth_bounds (E growth_param_conditions)

def valuation_subring_bounded_condition (j b : ℕ) (g r M : ℕ) (P : triplet_structure (g + r) → triplet_structure (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, c ≤ b ∧ ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, B ≤ E j (b + ⌈A⌉₊) ∧
  ∀ (𝔲 : Sub r) (T T' : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y y', automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
    family_of_points M T k y → family_of_points M T' k y' →
    (p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ lie_algebra_approximation_property 𝔲 (A ^ c) T T') ∧
    (p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧ P T T' O ∧
      (T' ∉ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) ∨ toroidal_decomposition_data M 𝔲 T' O)) (ht y / A + A ^ c) ∨ exists_nontrivial_section_with_bound 𝔲 B T')
def algebraic_closure_interpolation_property (g r M b : ℕ) : Prop := ∀ m n, ∀ R₀ : ℕ, growth_param_conditions R₀ → b ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 10 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → shift_le_x I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, SolutionBundle I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = matrix_to_complex (fun i => val ev (T i)) ∧ coordinate_growth_bound false p.2.1 = T₁ ∧ coordinate_growth_bound true p.2.1 = T₂ ∧ p.2.2 = S
def group_representation_closure_property : Prop := ∀ g r M (Y : ℕ), ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → Y ≤ R₀ → ∃ B : ℕ, B ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : multiplicative_submultiplicative (g + r)) (N : ℕ) t, triangular_structure ρ π 𝒯 → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → fixes_low_vectors κ → shift_le_out Y κ.1 → b ∈ extended_siegel_domain g r →
  (fun j => cond j (multiplicative_action_instance κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) N →
  bounded_rational_submodule (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (combine_integrals (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, matrix_quadratic_form_bounds.compatible_data (omega_is_good (ρ true γ * κ * (ρ false γ)⁻¹).1) (lie_subalgebra_construction 𝔲 (s false)) (lie_subalgebra_construction 𝔲 (s true))) →
    ∀ α : Bool → multiplicative_submultiplicative (g + r), (∀ j, fixes_low_vectors (α j)) → (α true)⁻¹ * κ * α false ∈ star_preserves_lie_bracket g r M →
      main_conjunction_structure (M := M) 𝔲 N B (multiplicative_action_instance (α false)⁻¹.1 (s false)) (multiplicative_action_instance (α true)⁻¹.1 (s true)) (.inl t)
def bounded_coefficient_integer_solution : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, growth_param_conditions R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → matrix_quadratic_form_bounds.number_theoretic_transfer.cocycle_like_condition y → 2 ≤ B → (∀ k γ, sub_module_closure_inductive A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, fraction_ring_embedding K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
def representation_normalizer_conclusion : Prop := ∀ g r, ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (R : G) (N : ℕ), triangular_structure ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → anti_commutes_with_J ((ρ true R).1 - 1) → submatrix_top_left_sum_type (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) N → (∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (combine_integrals (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, omega_is_good ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (lie_subalgebra_construction (symmetric_submodule r) (s true)).normalizer) → bounded_by_X ((N + 2) ^ c) (s true)
def mv_polynomial_solution_with_conjugation : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 40 R₀ ∧
  ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point (exists_renaming_subgroup g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  transfer_structure_embedding_tower_proportionality c₀ X h S Γ ρ → ∃ s y n β affine_transform T π, ∃ (A : Set Γ) (α : Bool → multiplicative_submultiplicative (g + r)), bounded_commuting_family (int_to_complex_polynomial h) S Γ ρ X s y n β affine_transform T ∧
    triangular_structure ρ π (p_prime_in_ring S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, fixes_low_vectors (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      shift_le_out (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ shift_le_out (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : multiplicative_submultiplicative (g + r)) b, fixes_low_vectors κ → has_limit_in_set (fun u => coordinate_growth_bound false (β i u).1) b → has_limit_in_set (fun u => coordinate_growth_bound true (β i u).1) (multiplicative_action_instance κ.1 b) →
      shift_le_out (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ p_prime_in_ring S, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (X ^ c) ∧
      bounded_rational_submodule (lie_subalgebra_construction ⊥ (combine_integrals (multiplicative_action_instance (α false).1 (a false)) (multiplicative_action_instance (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ p_prime_in_ring S, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (combine_integrals (a false) (a true))) (combine_integrals (P false) (P true))
def submodule_floor_bound : Prop := ∀ g r, ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 2 R₀ ∧
  ∀ (X : ℝ) (𝔲 : Sub r), automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → ∀ T ∈ extended_siegel_domain g r, bounded_by_X X T → exists_nontrivial_section_with_bound 𝔲 (⌊(X + 2) ^ c⌋₊) T
def mv_polynomial_prime_divisibility_solution : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 42 R₀ ∧
  ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, B ≤ E 21 (E 42 R₀ + X) ∧ ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point (exists_renaming_subgroup g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → transfer_structure_embedding_tower_proportionality c₀ X h S Γ ρ →
  ∃ s y n β affine_transform T, bounded_commuting_family (int_to_complex_polynomial h) S Γ ρ X s y n β affine_transform T ∧ ∀ (K : ℕ) (κ : Fin n → multiplicative_submultiplicative (g + r)) (t : padic_matrix_convergence g r M), ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧
    (sc_reaches_class : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
      Module.finrank ℚ (lie_subalgebra_construction 𝔲 (coordinate_growth_bound false p.2.1)) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 (coordinate_growth_bound true p.2.1)) →
      main_conjunction_structure 𝔲 (X ^ c) B (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        special_point_condition ρ (fun u => (β i u).1) (κ i) (T i) t → fraction_ring_embedding K c fun γ : Γ => ∃ γ', same_charpoly_under_rep l t.isLeft (volume_bound_measure ρ (κ i) (T i) γ t)
          (volume_bound_measure ρ (κ i) (T i) γ' t) ∧ theta_submodule (l ^ n₀) 𝔲 (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1) t (volume_bound_measure ρ (κ i) (T i) γ' t)
def algebraic_field_extension_bound : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : TransferData g r 𝕃) (L : ℕ), data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → Odd L → G.base_change_data I c₀ ξ → (∀ k, G.ζ L k ∈ over_element_in_subring T) ∧
  (∀ a, bounded_strip_region L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ over_element_in_subring T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ over_element_in_subring T) ∧ FiniteDimensional (kernel_sub T) (G.K L T ξ) ∧
  Module.finrank (kernel_sub T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (kernel_sub T) (Set.range x) ∧ ∀ i, lattice_reindexing_linear_maps T (x i) (X ^ c) (2 ^ X ^ c)
def valuation_subring_alternative : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → algebraic_closure_interpolation_property g r M R₀ →
  ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 54 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ E 22 (E 54 R₀ + X) ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → shift_le_x I c₀ T₁ T₂ S → X ^ c ≤ Z → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
  Module.finrank ℚ (lie_subalgebra_construction 𝔲 T₁) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 T₂) → main_conjunction_structure 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (sc_reaches_class : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < sc_reaches_class ∧
    sc_reaches_class ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → X ^ c < l → ∃ (n₀ e : ℕ) (G : TransferData g r 𝕃) (eval2_vanishing_specialized : integral_closure_with_rationals T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[kernel_sub T] 𝕃)), 0 < n₀ ∧ data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ eval2_vanishing_specialized N ∧ G.base_change_data I c₀ ξ ∧
      G.compat_2 c₀ (T 0) e (l ^ n₀) (val eval2_vanishing_specialized) T₁ T₂ ∧
      (∀ a, bounded_strip_region (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ integral_closure_with_rationals T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ integral_closure_with_rationals T) ∧
      good_element_structure_valuation_integral_closure_convergence T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (kernel_sub T) (G.K l T ξ) ∧ truncation_cone_approximation O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → etale_mod_p_lifting (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) M) ∧
        (matroid_structure_entropy_decomposition_determinant_4 (l ^ n₀) (theta_submodule (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) t → lift_zmod_equidistribution_approximation (G.K l T ξ) σ ∈ 𝓑)
def number_field_valuation_alternative : Prop := ∀ g r M m, Lw g M → ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → algebraic_closure_interpolation_property g r M R₀ →
  ∃ C c : ℕ, C ≤ E 11 R₀ ∧ c ≤ E 66 R₀ ∧ ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, B ≤ E 25 (E 66 R₀ + P) ∧
  ∀ (I : extended_configuration_data g r M m) (c₀ : separating_model_data g M) t
  (T T' : triplet_structure (g + r)) (𝔲 : Sub r) (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k), shift_le_x I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → Module.finrank ℚ (lie_subalgebra_construction 𝔲 T) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 T') → main_conjunction_structure 𝔲 (P ^ c) B T T' t ∨
    p_adic_condition k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → symplectic_family_condition (l ^ n) (theta_submodule (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (units_map_matrix (l ^ n) c₀ T)
          (units_map_matrix (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)
def height_or_bound_dichotomy : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → algebraic_closure_interpolation_property g r M R₀ → ∃ c : ℕ, c ≤ E 70 R₀ ∧
  ∀ A : ℝ, 2 ≤ A → ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y,
  family_of_points M T k y → p_adic_condition k (fun O => ¬ divisibility_and_valuation_minimization M T O) (ht y / A + A ^ c) ∨ bounded_by_X (A ^ c) T
def uniform_bound_27 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → algebraic_closure_interpolation_property g r M R₀ →
  valuation_subring_bounded_condition 27 (E 70 R₀) g r M fun _ T' O => divisibility_and_valuation_minimization M T' O ∧ ¬ toroidal_decomposition_data M ⊥ T' O
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
