import Proofs.valuation_height_bounds_3
import Proofs.triangular_lie_ideal

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t bounded_rational_point fraction_ring_embedding lift_zmod_equidistribution_approximation compatible_family_truncated_gauge_approximation sub_module_closure_inductive bounded_prime_ideal analytic_function_algebraic_dependence exponential_growth_rate integrated)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

structure theta_function_transformation_structure {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : lie_algebra_basis_structure (g + r) → F) : Prop where
  pure : matrix_quadratic_form_bounds.number_theoretic_transfer.zeta_measure_structure h ζ fun a => u (p_is_unit a)
  even : ∀ a, u (-a) = u a
  affine_transform : ∀ a n, u (a + (2 * h) • p_is_unit n) = ζ (4 * h ^ 2 * reindexed_product_function n + 2 * h * closure_transfer_across_spans (p_is_unit n) a) * u a
  low : ∀ a j, u (a + low ℤ g j) = ζ (closure_transfer_across_spans (low ℤ g j) a) * u a
  base_case_trivial_2 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → 2 ^ g * (u a * u b * u c * u d) = ∑ e : fin_g_coproduct g → Fin 2,
    ζ (2 * h * closure_transfer_across_spans y (p_is_unit (unit_factor_of_two e))) * (u (a + y + h • p_is_unit (unit_factor_of_two e)) * u (b + y + h • p_is_unit (unit_factor_of_two e)) * u (c + y + h • p_is_unit (unit_factor_of_two e)) *
      u (d + y + h • p_is_unit (unit_factor_of_two e)))
  nz : ∀ a, ∃ e, u (a + h • p_is_unit e) ≠ 0
def theta_function_existence_statement : Prop := ∀ g r (h : ℕ), 0 < h → ∀ T ∈ extended_siegel_domain g r, theta_function_transformation_structure h (complex_exponential_at_rational h) fun a => filtration_matroid T fun i => (a i : ℚ) / (2 * h)
def matrix_mv_polynomial_entries (L : ℕ) (a : matrix_over (g + r) ℤ) : Prop := approx_mod_integer 32 (submatrix_top_left_sum_type a) 1 ∧
  approx_mod_integer (32 * L ^ 2) (aᵀ * J (Fin (g + r)) ℤ * a) (J (Fin (g + r)) ℤ) ∧
  ∀ j, a (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 ∧ ∀ i, (16 : ℤ) ∣ a (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j))
def hypothesis_structure_nonzero_weights (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (O : ValuationSubring ℂ) : Prop := (∀ c, F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c ∈ O) ∧
  ∃ U : Finset (coefficient_sum_type g r M), is_valid_cover U ∧ ∀ c ∈ U, O.valuation (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) = 1
def main_approximation_statement_height_bounds_and_theta_series_approximation : Prop := ∀ g r M (L : ℕ) (c₀ : separating_model_data g M), 64 ∣ M → Odd L → ∀ T ∈ extended_siegel_domain g r, ∀ (κ : ℂ) (O : ValuationSubring ℂ)
  (a b : matrix_over (g + r) ℤ), O.valuation (M * L : ℂ) = 1 → O.valuation κ = 1 → hypothesis_structure_nonzero_weights c₀ T O → matrix_mv_polynomial_entries L a → matrix_mv_polynomial_entries L b →
  (∀ x, bounded_strip_region L x → O.valuation (units_map_matrix L c₀ T (a *ᵥ x) - κ * units_map_matrix L c₀ T (b *ᵥ x)) < 1) → approx_mod_integer L a b ∧
    ((∃ e : ℕ, κ ^ (M * L) ^ e = 1) → ∀ x, bounded_strip_region L x → units_map_matrix L c₀ T (a *ᵥ x) = κ * units_map_matrix L c₀ T (b *ᵥ x))
def galois_equivariance_statement_height_bounds_and_theta_series_approximation : Prop := ∀ g r M, Lw g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : separating_model_data g M), ∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r,
  theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M → (∀ c, σ (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T' c) →
  ∃ u, compatible_isomorphism_structure σ T T' u ∧ ∃ k : ℕ, ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → (σ (complex_exponential_at_rational (2 * L) 1) = complex_exponential_at_rational (2 * L) 1 → matrix_mv_polynomial_entries L (u N)) ∧
    ∀ a, σ (units_map_matrix L c₀ T a) = height_bounds_and_theta_series_approximation.epsilon_M M ^ k * units_map_matrix L c₀ T' (u N *ᵥ a)
def special_element_action_statement : Prop := ∀ g r M, Lw g M → ∀ (c₀ : separating_model_data g M) (γ : multiplicative_submultiplicative (g + r)), γ ∈ star_preserves_lie_bracket g r M → approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) 1 → good_tuple_structure_polynomial_representation_and_determinant_solvers M γ ∧
  (∀ L, matrix_mv_polynomial_entries L γ.1) ∧ ∃ k : ℕ, ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L →
    (∀ a, units_map_matrix L c₀ T a = height_bounds_and_theta_series_approximation.epsilon_M M ^ k * units_map_matrix L c₀ (multiplicative_action_instance γ.1 T) (γ.1 *ᵥ a)) ∧
    (approx_mod_integer (32 * L ^ 2 * M ^ 2) γ.1 1 → units_map_matrix L c₀ (multiplicative_action_instance γ.1 T) = units_map_matrix L c₀ T)
def algebraic_specialization_statement : Prop := ∀ g r M m, Lw g M → ∀ (I : extended_configuration_data g r M m) c₀ a T T' (S : Fin m → ℂ) C X 𝔲 (L : ℕ) (O : ValuationSubring ℂ) σ,
  shift_le_x I c₀ T T' S → Is I C X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → Odd L → O.valuation (M * L : ℂ) = 1 →
  (∀ i, S i ∈ O) → valuation_ring_contraction O σ → (∀ c, σ (S (I.u c)) = S (I.u' c)) →
    symplectic_family_condition L (theta_submodule L 𝔲 T T' (.inl a)) (S I.ζ) (S I.z) (units_map_matrix L c₀ T) (units_map_matrix L c₀ T') O (.inl a : padic_matrix_convergence g r M)
def prime_valuation_divisibility_statement : Prop := ∀ g r M, Lw g M → ∀ (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y 𝔲 (l n a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), family_of_points M T k y → theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → l.Prime → M + 2 * (g + r) < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N, ∃ s : ℤ, IsCoprime s ((l ^ n : ℕ) : ℤ) ∧ nilpotent_triple (l ^ n) N ∧ motivic_polynomial_invariant (l ^ n) (lie_subalgebra_construction 𝔲 T) N ∧
    ∀ a η D j, valuation_power_relation_height_bounds_and_theta_series_approximation (l ^ n) z (units_map_matrix (l ^ n) c₀ T) O a η D j → Q_symmetric (l ^ n) N s a D j

section
variable {n : ℕ} {𝕃 : Type} [Field 𝕃] [CharZero 𝕃]
structure TransferData (g r : ℕ) (𝕃 : Type) [Field 𝕃] where
  ζ : ℕ → ℤ → 𝕃
  (U U' : ℕ → lie_algebra_basis_structure (g + r) → 𝕃)
  j : 𝕃 →+* ℂ
  (T T' : triplet_structure (g + r))
def TransferData.compat_2 (G : TransferData g r 𝕃) (c₀ : separating_model_data g M) (w : 𝕃) (e L : ℕ) (φ : 𝕃 → ℂ) (T T' : triplet_structure (g + r)) : Prop :=
  (∀ k, φ (G.ζ L k) = complex_exponential_at_rational (2 * L) k) ∧ ∀ a, bounded_strip_region L a →
    φ (w ^ e * G.U L a) = φ w ^ e * units_map_matrix L c₀ T a ∧ φ (w ^ e * G.U' L a) = φ w ^ e * units_map_matrix L c₀ T' a
def TransferData.base_change_data (G : TransferData g r 𝕃) (I : extended_configuration_data g r M m) (c₀ : separating_model_data g M) (ξ : Fin m → 𝕃) : Prop := shift_le_x I c₀ G.T G.T' (fun i => G.j (ξ i)) ∧
  ∀ L, Odd L → (∀ k, G.j (G.ζ L k) = complex_exponential_at_rational (2 * L) k) ∧ ∀ a, G.j (G.U L a) = units_map_matrix L c₀ G.T a ∧ G.j (G.U' L a) = units_map_matrix L c₀ G.T' a
def TransferData.K (G : TransferData g r 𝕃) (L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) : IntermediateField (kernel_sub T) 𝕃 :=
  IntermediateField.adjoin (kernel_sub T) (Set.range ξ ∪ Set.range (G.ζ L) ∪ G.U L '' {a | bounded_strip_region L a} ∪ G.U' L '' {a | bounded_strip_region L a})
structure data_bundle_almost_complex_lattice_automorphic (I : extended_configuration_data g r M m) (C : ℕ) (t : padic_matrix_convergence g r M) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃)
    (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, integer_matrix_properties Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  ty : Is I C X ξ t
  ne : S I.z ≠ 0
abbrev TM (g r n m : ℕ) := full_point (exists_renaming_subgroup g r) (Option (Fin n)) (Fin m)
structure SolutionBundle (I : extended_configuration_data g r M m) (c₀ : separating_model_data g M) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (c Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ)
    (S : Set (TM g r n m)) (Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))) (ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  matrix_map_subtype : transfer_structure_embedding_tower_proportionality c Y (rename_polynomial_with_factor J) S Γ ρ
  st : ∀ j γ, good_tuple_structure_polynomial_representation_and_determinant_solvers M (ρ j γ)
  special_mu_set : ∀ p ∈ S, shift_le_x I c₀ (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1) p.2.2 ∧ ∃ φ : integral_closure_with_rationals T →+* ℂ,
    p.1 = matrix_to_complex (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integral_closure_with_rationals T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) ^ k
def submodule_extension_structure (G : TransferData g r 𝕃) (c₀ : separating_model_data g M) (e L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (φ : 𝕃 → ℂ) (p : TM g r n m) : Prop :=
  p.1 = matrix_to_complex (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.compat_2 c₀ (T 0) e L φ (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1)
end
def main_existence_statement_height_bounds_and_theta_series_approximation_3 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → shift_le_x I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, SolutionBundle I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = matrix_to_complex (fun i => val ev (T i)) ∧ coordinate_growth_bound false p.2.1 = T₁ ∧ coordinate_growth_bound true p.2.1 = T₂ ∧ p.2.2 = S
def field_extension_bound_statement : Prop := ∀ g r M m n, Lw g M → ∃ c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : TransferData g r 𝕃) (L : ℕ), data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → Odd L → G.base_change_data I c₀ ξ → (∀ k, G.ζ L k ∈ over_element_in_subring T) ∧
  (∀ a, bounded_strip_region L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ over_element_in_subring T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ over_element_in_subring T) ∧ FiniteDimensional (kernel_sub T) (G.K L T ξ) ∧
  Module.finrank (kernel_sub T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (kernel_sub T) (Set.range x) ∧ ∀ i, lattice_reindexing_linear_maps T (x i) (X ^ c) (2 ^ X ^ c)
def kernel_evaluation_property : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ
  (G : TransferData g r 𝕃) (l : ℕ), data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → SolutionBundle I c₀ T ξ c Y J 𝒮 Γ ρ → Odd l → G.base_change_data I c₀ ξ →
    good_element_structure_valuation_integral_closure_convergence T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J)
def existence_of_special_galois_object : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ,
  data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → SolutionBundle I c₀ T ξ c Y J 𝒮 Γ ρ → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ (G : TransferData g r 𝕃) (e₀ : ℕ),
    G.base_change_data I c₀ ξ ∧ G.T = coordinate_growth_bound false p₀.2.1 ∧ G.T' = coordinate_growth_bound true p₀.2.1 ∧ p₀.1 = matrix_to_complex (fun i => G.j (T i)) ∧ ∀ L, Odd L → ∀ e, e₀ ≤ e →
      (∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, submodule_extension_structure G c₀ e L T ξ (val φ) p) ∧
      (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ submodule_extension_structure G c₀ e L T ξ (fun a => G.j (σ a)) p) ∧
      ∀ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, submodule_extension_structure G c₀ e L T ξ (fun a => G.j (σ a)) p
def index_and_valuation_conditions : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮 Γ ρ
  s y k β affine_transform R, data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → SolutionBundle I c₀ T ξ c Y J 𝒮 Γ ρ → bounded_commuting_family (int_to_complex_polynomial (rename_polynomial_with_factor J)) 𝒮 Γ ρ Y s y k β affine_transform R → ∀ i,
    (∀ j, analytic_function_algebraic_dependence s y fun u => (β i u).2 j) ∧ ((∃ q, 0 < q ∧ exponential_growth_rate (fun u => (β i u).2 I.z) q) →
      ∃ κ, special_point_condition ρ (fun u => (β i u).1) κ (R i) t)
def valuation_equivalence_under_group_action_height_bounds_and_theta_series_approximation : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮
  (Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))) ρ s y k β affine_transform R i (γ : Γ) κ u₀ O (l n₀ : ℕ) 𝓗, data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N →
  SolutionBundle I c₀ T ξ c Y J 𝒮 Γ ρ → bounded_commuting_family (int_to_complex_polynomial (rename_polynomial_with_factor J)) 𝒮 Γ ρ Y s y k β affine_transform R → integrated s y u₀ O → O.valuation ((β i u₀).2 I.z) < 1 →
  special_point_condition ρ (fun u => (β i u).1) κ (R i) t → l.Prime → M + Y < l → (∀ a b, same_charpoly_under_rep (l ^ n₀) t.isLeft a b → 𝓗 b → 𝓗 a) →
    let q := fiber_action_on_point γ.1 (β i u₀)
    (matroid_structure_entropy_decomposition_determinant_4 (l ^ n₀) 𝓗 (q.2 I.ζ) (q.2 I.z) (units_map_matrix (l ^ n₀) c₀ (coordinate_growth_bound false q.1)) (units_map_matrix (l ^ n₀) c₀ (coordinate_growth_bound true q.1)) O t ↔
      𝓗 (volume_bound_measure ρ κ (R i) γ t))
def valuation_transfer_property_height_bounds_and_theta_series_approximation : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ C t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N (L e : ℕ)
  (G : TransferData g r 𝕃) 𝓗 (w : ValuationSubring ℂ) (O : ValuationSubring 𝕃), data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N → shift_le_x I c₀ T₁ T₂ S → Odd L →
  G.base_change_data I c₀ ξ → G.compat_2 c₀ (T 0) e L (val ev) T₁ T₂ → (∀ a, bounded_strip_region L a → T 0 ^ e * G.U L a ∈ integral_closure_with_rationals T ∧ T 0 ^ e * G.U' L a ∈ integral_closure_with_rationals T) →
  val ev (T 0) ≠ 0 → w.valuation (M * N : ℂ) = 1 → (∀ i, S i ∈ w) → symplectic_family_condition L 𝓗 (S I.ζ) (S I.z) (units_map_matrix L c₀ T₁) (units_map_matrix L c₀ T₂) w t →
  linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O → O.valuation (ξ I.z) < 1 → bounded_prime_ideal T (G.K L T ξ) ev w O →
  (t.isLeft → etale_mod_p_lifting L (ξ I.ζ) (G.U L) (G.U' L) O M) → matroid_structure_entropy_decomposition_determinant_4 L 𝓗 (ξ I.ζ) (ξ I.z) (G.U L) (G.U' L) O t
def main_existence_with_finite_set_bound : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : extended_configuration_data g r M m) c₀ t T₁ T₂ S Z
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
def main_implication_chain_1_height_bounds_and_theta_series_approximation : Prop := main_existence_statement_height_bounds_and_theta_series_approximation_5 → main_existence_statement_height_bounds_and_theta_series_approximation_3 → field_extension_bound_statement → kernel_evaluation_property → existence_of_special_galois_object → index_and_valuation_conditions → valuation_equivalence_under_group_action_height_bounds_and_theta_series_approximation → special_element_action_statement → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_embedding_counting → matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_growth_ordering →
  matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_via_normal_subgroup → matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_union_of_parts_number_theoretic_transfer → main_existence_with_finite_set_bound
def main_implication_chain_2_height_bounds_and_theta_series_approximation : Prop := linear_recurrence_and_polynomial_bounds.nonvanishing_or_specialization_dichotomy → linear_recurrence_and_polynomial_bounds.transcendence_degree_lower_bound_roth_type_height_bounds → linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation → matrix_quadratic_form_bounds.number_theoretic_transfer.definable_lattice_transfer → main_existence_with_finite_set_bound → field_extension_bound_statement → valuation_transfer_property_height_bounds_and_theta_series_approximation → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois → matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system → schmidt_subspace_bound_height_bounds_and_theta_series_approximation → flat_instance_indexed_norm_entropy_fiber →
  matrix_quadratic_form_bounds.number_theoretic_transfer.prime_nondivisor_existence → main_theorem_statement_height_bounds_and_theta_series_approximation
def main_implication_chain_3_height_bounds_and_theta_series_approximation : Prop := filtration_structure_module_map_teichmuller_2 → main_theorem_statement_height_bounds_and_theta_series_approximation → algebraic_specialization_statement → galois_equivariance_statement_height_bounds_and_theta_series_approximation → equal_rank_and_conjugation → matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound → flat_instance_indexed_norm_entropy_fiber → measurable_bounded_measurable_bounded_integrability → pair_product_compatibility_axioms → apply_h_to_D_from_S2
def main_implication_chain_4_height_bounds_and_theta_series_approximation : Prop := main_theorem_statement_height_bounds_and_theta_series_approximation → prime_valuation_divisibility_statement → flat_instance_indexed_norm_entropy_fiber → germ_valuation_axioms → orbit_decomposition_axioms → main_density_or_bound
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
