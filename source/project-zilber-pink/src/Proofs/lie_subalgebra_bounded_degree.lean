import Proofs.galois_descent_vanishing_transfer
import Proofs.lie_algebra_section_bound
import Proofs.theta_series_transcendence

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t bounded_rational_point fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step compatible_family_truncated_gauge_approximation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def symmetric_submodule (r : ℕ) : Sub r := Submodule.span ℚ {S | S.IsSymm}
def lie_subalgebra_construction (𝔲 : Sub r) (T : triplet_structure (g + r)) : Lie (g + r) := (combined_lie_algebra 𝔲 T).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | is_block_upper_triangular A}
def bounded_degree_property_height_bounds_and_theta_series_approximation (g M : ℕ) : Prop := ∀ r, ∃ c : ℕ, ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, family_of_points M T k y →
  ∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def bounded_degree_universal_property : Prop := ∀ g, chain_threshold_structure (bounded_degree_property_height_bounds_and_theta_series_approximation g)
def Lw (g M : ℕ) : Prop := 64 ∣ M ∧ (∀ G, G = g ∨ G = g + g → ∃ c 𝒯, good_function_structure_probabilistic_independence_bounds G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ covering_set_property U) ∧ bounded_degree_property_height_bounds_and_theta_series_approximation (g + g) M
def finite_type_cartan_matrix {G : ℕ} (L : ℕ) (𝔥 witness_lie : Lie G) (u : matrix_over G ℤ) : Prop :=
  ∀ A, omega_is_good A ∈ 𝔥 → ∃ B, omega_is_good B ∈ witness_lie ∧ approx_mod_integer L (u * A) (B * u)
def motivic_polynomial_invariant {G : ℕ} (L : ℕ) (𝔥 : Lie G) (N : matrix_over G ℤ) : Prop := ∀ A, omega_is_good A ∈ 𝔥 → ∃ B, omega_is_good B ∈ 𝔥 ∧ approx_mod_integer L (N * A - A * N) B
def equal_rank_and_conjugation : Prop := ∀ g r σ (T T' : triplet_structure (g + r)) u (𝔲 : Sub r), compatible_isomorphism_structure σ T T' u → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
  Module.finrank ℚ (lie_subalgebra_construction 𝔲 T) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 T') ∧ ∀ L, 0 < L → finite_type_cartan_matrix L (lie_subalgebra_construction 𝔲 T) (lie_subalgebra_construction 𝔲 T') (u L)
def involutive_structure (N : ℕ) (T : triplet_structure (g + r)) : Prop := ∃ (e : matrix_over g ℤ) (𝔨 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ),
  0 < N ∧ e * e = N • e ∧ eᵀ * J (Fin g) ℤ = J (Fin g) ℤ * e ∧ shift_le_out (N ^ 2) e ∧ shift_le_out (N ^ 2) v₀ ∧ anti_commuting_with_J 𝔨 ∧
  bounded_rational_submodule 𝔨.toSubmodule N ∧ bounded_rational_submodule B N ∧ (∀ A ∈ 𝔨, omega_is_good e * A = N • A ∧ ∀ b ∈ B, A * b ∈ B) ∧
  (∀ b ∈ B, omega_is_good e * b = N • b ∧ submodule_of_sub 0 0 b 0 ∈ combined_lie_algebra (symmetric_submodule r) T) ∧ toR (omega_is_good e) * cast_to_complex (delta_i T) ∈ real_span_lie 𝔨 ∧
  toR (omega_is_good e) * abs_ev T - v₀.map Int.cast ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ matrix_quadratic_form_bounds.shifted_set 𝔨 (delta_i T) ⊆ matrix_quadratic_form_bounds.shifted_set (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) (delta_i T) ∧
  ∃ τ' ∈ matrix_quadratic_form_bounds.shifted_set 𝔨 (delta_i T), τ' ≠ delta_i T
def bounded_by_X (X : ℝ) (T : triplet_structure (g + r)) : Prop := ∃ (γ : multiplicative_submultiplicative (g + r)) (N : ℕ), fixes_low_vectors γ ∧ (N : ℝ) ≤ X ∧ involutive_structure N (multiplicative_action_instance γ.1 T)
def main_density_or_bound : Prop := ∀ g M, Lw g M → ∀ r, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y,
  family_of_points M T k y → p_adic_condition k (fun O => ¬ divisibility_and_valuation_minimization M T O) (ht y / A + A ^ c) ∨ bounded_by_X (A ^ c) T

def units_map_matrix (L : ℕ) (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (y : lie_algebra_basis_structure (g + r)) : ℂ :=
  filtration_matroid T (fun i => (y i : ℚ) / (4 * L)) / theta_series_lie_algebra.co M T (none, c₀)
def structure_factorization_bound (L : ℕ) (y : lie_algebra_basis_structure (g + r)) : Prop := ∃ (o : optional_ordered_pair r) (μ : ℤ), |μ| ≤ L ∧ ∀ j, (y (.inr (Fin.natAdd g j)) : ℚ) = μ * fin_enum_to_poly_ring o j
def bounded_strip_region (L : ℕ) (y : lie_algebra_basis_structure (g + r)) : Prop := ∃ a, structure_factorization_bound L a ∧ ∀ j, y (.inr (Fin.natAdd g j)) = 4 * a (.inr (Fin.natAdd g j))
def p_is_unit (η : lie_algebra_basis_structure g) : lie_algebra_basis_structure (g + r) := Sum.elim η 0 ∘ (g_inverse_lipschitz g r).symm
structure extended_configuration_data (g r M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : coefficient_sum_type g r M → Fin m)
abbrev padic_matrix_convergence (g r M : ℕ) := (Finset (coefficient_sum_type g r M) × coefficient_sum_type g r M) ⊕ (Finset (coefficient_sum_type g r M) × (coefficient_sum_type g r M → ℕ) × separating_model_data g M)
def is_valid_cover (U : Finset (coefficient_sum_type g r M)) : Prop := (∃ U₀, covering_set_property U₀ ∧ ∀ c ∈ U₀, (none, c) ∈ U) ∧ ∀ o, ∃ c, (o, c) ∈ U
def Is {F : Type} [CommRing F] (I : extended_configuration_data g r M m) (C X : ℕ) (ξ : Fin m → F) : padic_matrix_convergence g r M → Prop
  | .inl (U, c₁) => is_valid_cover U ∧ ξ I.χ * ∏ c ∈ U, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ U, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => (none, c₁) ∉ Z ∧ 0 < a (none, c₁) ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u (none, c₁)) ∧
      (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧ (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a (none, c₁) = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ U, is_valid_cover U ∧ Disjoint U Z) ∧ (∃ b : lie_algebra_basis_structure g, ∀ c, matrix_quadratic_form_bounds.number_theoretic_transfer.local_data_structure_local_embedding_approximation_2 b c → (none, c) ∈ Z ∨ 0 < a (none, c)) ∧
      ∃ N₀ : ℕ, ∀ c ∉ Z, C * |(a c : ℚ) - N₀ * a (none, c₁) * (fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1)| ≤ N₀
def shift_le_x (I : extended_configuration_data g r M m) (c₀ : separating_model_data g M) (T T' : triplet_structure (g + r)) (ξ : Fin m → ℂ) : Prop :=
  T ∈ extended_siegel_domain g r ∧ T' ∈ extended_siegel_domain g r ∧ theta_series_lie_algebra.co M T (none, c₀) ≠ 0 ∧ theta_series_lie_algebra.co M T' (none, c₀) ≠ 0 ∧ ξ I.ζ = height_bounds_and_theta_series_approximation.epsilon_M M ∧
    ∀ c, ξ (I.u c) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c ∧ ξ (I.u' c) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T' c
section
variable {F : Type} [Field F] (L : ℕ) (𝓗 : matrix_over (g + r) ℤ → Prop) (ω z : F) (U U' : lie_algebra_basis_structure (g + r) → F) (O : ValuationSubring F)
def projection_pair_data (a : matrix_over (g + r) ℤ) : Prop := ∃ k : ℕ, ∀ x, bounded_strip_region L x → O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def good_tuple_structure_polynomial_representation_and_determinant_solvers (M : ℕ) (γ : multiplicative_submultiplicative (g + r)) : Prop := γ ∈ star_preserves_lie_bracket g r M ∧ approx_mod_integer 32 (submatrix_top_left_sum_type γ.1) 1
def etale_mod_p_lifting (M : ℕ) : Prop := ∃ γ, good_tuple_structure_polynomial_representation_and_determinant_solvers M γ ∧ projection_pair_data L ω U U' O γ.1
def nilpotent_triple (N : matrix_over (g + r) ℤ) : Prop :=
  p_adic_valuation_bound_spectral_decomposition_core L (Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) ∧ ∀ j i, (L : ℤ) ∣ (N *ᵥ low ℤ g j) i
def valuation_power_relation_height_bounds_and_theta_series_approximation (a : lie_algebra_basis_structure (g + r)) (η : lie_algebra_basis_structure g) (D : ℕ) (k : ℤ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η)) ^ D = O.valuation z ^ k
def Q_symmetric (N : matrix_over (g + r) ℤ) (s : ℤ) (a : lie_algebra_basis_structure (g + r)) (D : ℕ) (k : ℤ) : Prop :=
  ∃ b t : ℤ, IsCoprime t L ∧ t * (s * L ^ 2 * k - D * closure_transfer_across_spans (N *ᵥ a) a) = D * L * b
def matroid_structure_entropy_decomposition_determinant_4 : padic_matrix_convergence g r M → Prop
  | .inl _ => ∃ γ, good_tuple_structure_polynomial_representation_and_determinant_solvers M γ ∧ projection_pair_data L ω U U' O γ.1 ∧ 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ nilpotent_triple L N ∧ 𝓗 N ∧ ∀ a, structure_factorization_bound L a → ∃ η D k, valuation_power_relation_height_bounds_and_theta_series_approximation L z U' O a η D k ∧ Q_symmetric L N s a D k
def symplectic_family_condition : padic_matrix_convergence g r M → Prop
  | .inl _ => ∀ γ, good_tuple_structure_polynomial_representation_and_determinant_solvers M γ → projection_pair_data L ω U U' O γ.1 → 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ nilpotent_triple L N ∧ 𝓗 N ∧ ∀ a η D k, structure_factorization_bound L a → valuation_power_relation_height_bounds_and_theta_series_approximation L z U' O a η D k → Q_symmetric L N s a D k
end
def theta_submodule (L : ℕ) (𝔲 : Sub r) (T T' : triplet_structure (g + r)) : padic_matrix_convergence g r M → matrix_over (g + r) ℤ → Prop
  | .inl _ => finite_type_cartan_matrix L (lie_subalgebra_construction 𝔲 T) (lie_subalgebra_construction 𝔲 T')
  | .inr _ => motivic_polynomial_invariant L (lie_subalgebra_construction (symmetric_submodule r) T')
def main_conjunction_structure (𝔲 : Sub r) (Y : ℝ) (B : ℕ) (T T' : triplet_structure (g + r)) : padic_matrix_convergence g r M → Prop
  | .inl _ => lie_algebra_approximation_property 𝔲 Y T T' ∧ ∃ 𝔫, theta_series_lie_algebra.compatible_tau_lie 𝔫 T' ∧ (∀ A ∈ 𝔫, ∀ j, A *ᵥ low ℚ g j = 0) ∧ spectral_gap_data 𝔫 B ∧
      theta_series_lie_algebra.shifted_set 𝔫 T' ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T') T' ∧ T ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔫 T')
  | .inr _ => bounded_by_X Y T'
def main_theorem_statement_height_bounds_and_theta_series_approximation : Prop := ∀ g r M m, Lw g M → ∃ C c : ℕ, ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, ∀ (I : extended_configuration_data g r M m) (c₀ : separating_model_data g M) t
  (T T' : triplet_structure (g + r)) (𝔲 : Sub r) (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k), shift_le_x I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → Module.finrank ℚ (lie_subalgebra_construction 𝔲 T) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 T') → main_conjunction_structure 𝔲 (P ^ c) B T T' t ∨
    p_adic_condition k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → symplectic_family_condition (l ^ n) (theta_submodule (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (units_map_matrix (l ^ n) c₀ T)
          (units_map_matrix (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)

abbrev exists_renaming_subgroup (g r : ℕ) := (g + g) + (r + r)
def fintype_index (j : Bool) (i : Fin (g + r)) : Fin (exists_renaming_subgroup g r) := box_add_rearrangement g r g r (cond j (.inr i) (.inl i))
def coordinate_growth_bound (j : Bool) (v : upper_triangle_function (exists_renaming_subgroup g r)) : triplet_structure (g + r) := (sym v).submatrix (fintype_index j) (fintype_index j)
structure transfer_structure_embedding_tower_proportionality {d e : Type} [Fintype d] [Fintype e] (c₀ : ℕ) (X : ℝ) (h : MvPolynomial d ℤ) (S : Set (full_point (exists_renaming_subgroup g r) d e))
    (Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))) (ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)) : Prop where
  size : size_bound_class X h
  block_to_move_alt : good_set_conditions (int_to_complex_polynomial h) S Γ
  conn : IsConnected S
  fromBlocks_2 : ∀ p ∈ S, sym p.2.1 ∈ extended_siegel_domain (g + g) (r + r) ∧ sym p.2.1 = combine_integrals (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1)
  grp : ∀ γ : Γ, γ.1.1 = map_finset_sum_matrix (ρ false γ).1 (ρ true γ).1 ∧ approx_mod_integer 4 γ.1.1 1 ∧ ∀ j, fixes_low_vectors (ρ j γ)
  bounded_cover : finite_covering_number X S Γ
  low : ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → ∀ j,
    ((at_5 (coordinate_growth_bound j p.2.1)).map im + (X * R) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef
  two : ∃ C : ℝ, ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (int_to_complex_polynomial h)‖ →
    ∀ j i i', |(at_5 (coordinate_growth_bound j p.2.1) i i').im| ≤ C * R
  arithmetic_condition_from_level_orbit_closure_and_subspace_codimension : ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, bounded_rational_point Z p.1 → (∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ (sym p.2.1 : triplet_structure (exists_renaming_subgroup g r))) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
    ∀ j, ∃ α : multiplicative_submultiplicative (g + r), fixes_low_vectors α ∧ shift_le_out (Real.exp ((X + Z) ^ c₀)) (to_onnf_abbrev (multiplicative_action_instance α.1 (coordinate_growth_bound j p.2.1)))
def has_limit_in_set (β : ℂ → triplet_structure (g + r)) (b : triplet_structure (g + r)) : Prop := b ∈ extended_siegel_domain g r ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def bounded_growth_condition_height_bounds_and_theta_series_approximation (β : ℂ → triplet_structure (g + r)) : Prop :=
  ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ ∧ shift_le_out B (to_onnf_abbrev (multiplicative_action_instance γ.1 (β (y * I))))
structure bounded_commuting_family {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (full_point (exists_renaming_subgroup g r) (Option d) e))
    (Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))) (ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)) (X s : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) e) (affine_transform : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (zero_t s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  commutator_x : ∀ i, analytic_section_into_set S s y (β i)
  all : ∀ β', analytic_section_into_set S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β' u = fiber_action_on_point γ (β i u)
  bounded_iff_threshold : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (zero_t s y u, q) ∈ S → ∃ β', analytic_section_into_set S s y β' ∧ β' u = q
  affine_transform : ∀ i, 0 < affine_transform i ∧ (affine_transform i : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β i (u + affine_transform i) = fiber_action_on_point (T i).1 (β i u)
  teichm_ller_lift : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ anti_commutes_with_J ((ρ j (T i)).1 - 1)
  lim : ∀ i j, (bounded_growth_condition_height_bounds_and_theta_series_approximation (fun u => coordinate_growth_bound j (β i u).1) → ∃ b, has_limit_in_set (fun u => coordinate_growth_bound j (β i u).1) b) ∧
    (submatrix_top_left_sum_type (ρ j (T i)).1 = 1 → ∃ b ∈ symm_implies g, Tendsto (fun y : ℝ => delta_i (coordinate_growth_bound j (β i (y * I)).1)) atTop (𝓝 b))
def volume_bound_measure {Γ : Type} [Group Γ] (ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)) (κ : multiplicative_submultiplicative (g + r)) (R γ : Γ) : padic_matrix_convergence g r M → matrix_over (g + r) ℤ
  | .inl _ => (ρ true γ * κ * (ρ false γ)⁻¹).1
  | .inr _ => (ρ true (γ * R * γ⁻¹)).1 - 1
def same_charpoly_under_rep {G : ℕ} (l : ℕ) (b : Bool) (x y : matrix_over G ℤ) : Prop := ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ approx_mod_integer l x (s • y)
def special_point_condition {Γ : Type} [Group Γ] (ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)) (β : ℂ → upper_triangle_function (exists_renaming_subgroup g r)) (κ : multiplicative_submultiplicative (g + r)) (R : Γ) : padic_matrix_convergence g r M → Prop
  | .inl _ => good_tuple_structure_polynomial_representation_and_determinant_solvers M κ ∧ ∃ b, has_limit_in_set (fun u => coordinate_growth_bound false (β u)) b ∧ has_limit_in_set (fun u => coordinate_growth_bound true (β u)) (multiplicative_action_instance κ.1 b)
  | .inr _ => submatrix_top_left_sum_type (ρ true R).1 ≠ 1
def main_existence_statement_height_bounds_and_theta_series_approximation_5 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point (exists_renaming_subgroup g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → transfer_structure_embedding_tower_proportionality c₀ X h S Γ ρ →
  ∃ s y n β affine_transform T, bounded_commuting_family (int_to_complex_polynomial h) S Γ ρ X s y n β affine_transform T ∧ ∀ (K : ℕ) (κ : Fin n → multiplicative_submultiplicative (g + r)) (t : padic_matrix_convergence g r M), ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧
    (sc_reaches_class : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
      Module.finrank ℚ (lie_subalgebra_construction 𝔲 (coordinate_growth_bound false p.2.1)) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 (coordinate_growth_bound true p.2.1)) →
      main_conjunction_structure 𝔲 (X ^ c) B (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        special_point_condition ρ (fun u => (β i u).1) (κ i) (T i) t → fraction_ring_embedding K c fun γ : Γ => ∃ γ', same_charpoly_under_rep l t.isLeft (volume_bound_measure ρ (κ i) (T i) γ t)
          (volume_bound_measure ρ (κ i) (T i) γ' t) ∧ theta_submodule (l ^ n₀) 𝔲 (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1) t (volume_bound_measure ρ (κ i) (T i) γ' t)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
