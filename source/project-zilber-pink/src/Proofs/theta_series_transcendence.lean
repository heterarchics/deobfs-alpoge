import Proofs.symplectic_block_matrix_3
import Proofs.diophantine_lie_approximation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev optional_ordered_pair (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def theta_series_sum_theta_series_lie_algebra (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def lower_tail_sup (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * theta_series_sum_theta_series_lie_algebra τ (x + y)
def box_sum_over_finite_set (M : ℕ) (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) (c : separating_model_data g M) : ℂ := lower_tail_sup τ (fun i => ((c i : ℕ) : ℝ) / M) y
def pair_action_identity {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def algebraic_dependence_over_subfield_theta_series_lie_algebra {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (pair_action_identity K x) (y c / y c₀)
def rank_in_subset {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def bounded_prime_predicate {M : ℕ} (𝒯 : Finset (Finset (separating_model_data g M))) (x : coefficient_sum_type g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def bounded_norm_growth (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : triplet_structure g, hermite_reduction_conditions c τ → ∀ y,
  Real.exp (-(C * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖box_sum_over_finite_set M τ y‖ ∧ ‖box_sum_over_finite_set M τ y‖ ≤ C
structure good_function_structure_probabilistic_independence_bounds (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (separating_model_data g M))) : Prop where
  compatible_structure_canonical_family : filtration_pair g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)
  base : Base g M c 𝒯
  low : bounded_norm_growth g M c
  p_adic_main_theorem : galois_conjugation_condition g M
structure main_structural_conditions_theta_series_lie_algebra (g r M : ℕ) (𝒯 : Finset (Finset (separating_model_data g M))) : Prop where
  off : ∀ T ∈ extended_siegel_domain g r, bounded_prime_predicate 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∃ (π : optional_ordered_pair r → separating_model_data g M ≃ separating_model_data g M) (ζ : coefficient_sum_type g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ extended_siegel_domain g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (multiplicative_action_instance γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ star_preserves_lie_bracket g r M ↔ fixes_low_vectors γ ∧ ∀ T ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (co M T) (co M (multiplicative_action_instance γ.1 T))
  fin : ∃ G : Finset (multiplicative_submultiplicative (g + r)), ∀ γ, fixes_low_vectors γ → (∀ δ ∈ star_preserves_lie_bracket g r M, γ * δ * γ⁻¹ ∈ star_preserves_lie_bracket g r M) ∧
    ∃ γ' ∈ G, fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ star_preserves_lie_bracket g r M
  gamma_component_divisibility : ∀ γ ∈ star_preserves_lie_bracket g r M, (approx_mod_integer (2 * M) (submatrix_top_left_sum_type γ.1) 1 ∨ r = 0 ∧ approx_mod_integer (2 * M) (submatrix_top_left_sum_type γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (co M T) (co M T') → ∃ γ ∈ star_preserves_lie_bracket g r M, T' = multiplicative_action_instance γ.1 T
  derivative_injectivity : ∀ T ∈ extended_siegel_domain g r, ∀ (Δ : triplet_structure (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  grow_function : ∃ C : ℝ, ∀ T ∈ extended_siegel_domain g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(at_5 T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (coefficient_sum_type g r M → ℂ), IsCompact K → (∀ x ∈ K, bounded_prime_predicate 𝒯 x) → ∃ K' ⊆ extended_siegel_domain g r, IsCompact K' ∧
    ∀ T ∈ extended_siegel_domain g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) K'
structure poly_degree_bound_structure (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → coefficient_sum_type g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → coefficient_sum_type g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, equivalent_quadratic_forms (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def poly_degree_bound_structure.main_hypotheses_bundle_automorphic_transfer_framework_2 {M : ℕ} {𝔲 : Sub r} (Z : poly_degree_bound_structure g r M 𝔲) : Set (triplet_structure (g + r)) :=
  {T ∈ extended_siegel_domain g r | ∀ i, monomial_two_var Z.β (co M T) i ≠ 0 ∧ monomial_two_var Z.β' (co M T) i ≠ 0}
def poly_degree_bound_structure.Z {M : ℕ} {𝔲 : Sub r} (Z : poly_degree_bound_structure g r M 𝔲) : Set (triplet_structure (g + r)) :=
  {T ∈ extended_siegel_domain g r | monomial_two_var Z.β (co M T) = monomial_two_var Z.β' (co M T)}

def pushout_property : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ symm_implies g, (∀ y, box_sum_over_finite_set M τ y ≠ 0) ∧
  (∀ y y', valid_params_probabilistic_independence_bounds (box_sum_over_finite_set M τ y) (box_sum_over_finite_set M τ y') → ∃ l : fin_g_coproduct g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : fin_g_coproduct g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => box_sum_over_finite_set M τ (y + t • η) c) (s * box_sum_over_finite_set M τ y c) 0) → η = 0) ∧
  ∀ x : separating_model_data g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (separating_model_data g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (box_sum_over_finite_set M τ y) P = 0) → eval x P = 0) → ∃ y, valid_params_probabilistic_independence_bounds (box_sum_over_finite_set M τ y) x
def germ_valuation_axioms : Prop := ∀ g r, (∀ T ∈ extended_siegel_domain g r, (∀ (x : fin_g_coproduct g → ℚ) (b m : Fin r → ℚ),
    filtration_matroid T (Sum.elim x (Sum.elim b (-m)) ∘ (g_inverse_lipschitz g r).symm) = lower_tail_sup (delta_i T) (fun i => x i) (abs_ev T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (at_5 T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → filtration_matroid (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c) T) (six_zero_instance 1 b c *ᵥ y) = filtration_matroid T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => filtration_matroid (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = box_sum_over_finite_set M (delta_i T) (abs_ev T *ᵥ fun j => fin_enum_to_poly_ring k.1 j) k.2 *
      ex ((fun j => (fin_enum_to_poly_ring k.1 j : ℂ)) ⬝ᵥ at_5 T *ᵥ (fun j => (fin_enum_to_poly_ring k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = rational_theta_series M (delta_i T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : coefficient_sum_type (g₁ + g) (r₁ + r) M → coefficient_sum_type g₁ r₁ M) (π₂ : coefficient_sum_type (g₁ + g) (r₁ + r) M → coefficient_sum_type g r M),
    (∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r, ∀ k, co M (combine_integrals s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def lub_bound_property : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => bounded_norm_growth g M c
def base_data_existence_prop : Prop := ∀ g, chain_threshold_structure fun M => ∃ c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯
def character_eigenvalue_prop : Prop := ∀ g (γ : multiplicative_submultiplicative g), ∃ e : fin_g_coproduct g → ℤ, (approx_mod_integer 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, theta_series_sum_theta_series_lie_algebra (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ y) = s * lower_tail_sup τ (fun i => (e i : ℝ) / 2) y
def measurable_bounded_measurable_bounded_integrability : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → main_structural_conditions_theta_series_lie_algebra g r M 𝒯

def composition_compatibility_prop_theta_series_lie_algebra : Prop := ∀ g r σ (T T' T'' : triplet_structure (g + r)) u u'' α, stabilizes_low_vectors α → compatible_isomorphism_structure σ T T' u → compatible_isomorphism_structure σ (mobius_transform_matrix_quadratic_form_bounds α T) T'' u'' →
  ∃ β, stabilizes_low_vectors β ∧ canonical_submodule_pair u u'' α β ∧ T'' = mobius_transform_matrix_quadratic_form_bounds β T'
def relation_algebraic_properties_prop : Prop := ∀ g r, (∀ σ (T T' : triplet_structure (g + r)) u, compatible_isomorphism_structure σ T T' u →
    (∃ u', compatible_isomorphism_structure σ.symm T' T u' ∧ ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) ∧
    (∀ σ' T'' u', compatible_isomorphism_structure σ' T' T'' u' → compatible_isomorphism_structure (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : triplet_structure (g₁ + r₁)) u₁, compatible_isomorphism_structure σ s s' u₁ → compatible_isomorphism_structure σ (combine_integrals s T) (combine_integrals s' T') fun N => map_finset_sum_matrix (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', compatible_isomorphism_structure σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, submatrix_top_left_sum_type (u' N) = submatrix_top_left_sum_type (u N) ∧ (u' N).submatrix (g_inverse_lipschitz g r' ∘ .inl) (g_inverse_lipschitz g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (g_inverse_lipschitz g r ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) 1 → ∀ T ∈ extended_siegel_domain g r, compatible_isomorphism_structure (RingEquiv.refl ℂ) T (multiplicative_action_instance γ.1 T) fun _ => γ.1
def galois_equivariance_prop : Prop := ∀ g r M, 0 < M → galois_conjugation_condition g M → ∀ σ : ℂ ≃+* ℂ, σ (epsilon_M M) = epsilon_M M → ∀ T ∈ extended_siegel_domain g r,
  ∃ T' u, compatible_isomorphism_structure σ T T' u ∧ F.filtered_module_data (extended_siegel_domain g r) (co M) σ T T'

def existence_of_descent_subspace : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def transcendence_degree_bound_theta_series_lie_algebra : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def vanishing_limit_property : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ rank_in_subset K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  rank_in_subset K x + rank_in_subset (pair_action_identity K x) y = rank_in_subset K y + rank_in_subset (pair_action_identity K y) x ∧ (algebraic_dependence_over_subfield_theta_series_lie_algebra K x y ↔ rank_in_subset (pair_action_identity K x) y = 0) ∧
  ∀ K', K ≤ K' → rank_in_subset K' x ≤ rank_in_subset K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → rank_in_subset K' x = rank_in_subset K x)
def rank_bound_inequality : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ T ∈ extended_siegel_domain g r,
  rank_in_subset (pair_action_identity F.algebraic_closure_Q_in_C (rational_theta_series M (delta_i T))) (co M T) + sd (delta_i T) ≤ product_height (minimal_sub_object T) T
def refinement_existence : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, good_sequence_properties 𝔥 T →
  T ∈ closure {T' ∈ shifted_set 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.algebraic_closure_Q_in_C}
def prop_canonical_bound : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, good_sequence_properties 𝔥 T →
  (∀ T' ∈ shifted_set 𝔥 T, rank_in_subset F.algebraic_closure_Q_in_C (co M T') ≤ product_height 𝔥 T) ∧ (∃ T' ∈ shifted_set 𝔥 T, rank_in_subset F.algebraic_closure_Q_in_C (co M T') = product_height 𝔥 T ∧
    shifted_set 𝔥 T ⊆ F.unit_avoidance_subset (extended_siegel_domain g r) (co M) F.algebraic_closure_Q_in_C T') ∧ F.homogeneous_span_condition (co M) F.algebraic_closure_Q_in_C (shifted_set 𝔥 T) ∧
  ∀ x, bounded_prime_predicate 𝒯 x → (∀ k (P : MvPolynomial (coefficient_sum_type g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ shifted_set 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ shifted_set 𝔥 T, valid_params_probabilistic_independence_bounds (co M T') x
def m_property : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → (∃ hl_bound, F.presentation_data_descent_data_frobenius_lifting (extended_siegel_domain g r) (co M) hl_bound) ∧ F.homogeneous_span_condition (co M) F.algebraic_closure_Q_in_C (extended_siegel_domain g r)
def def_covering_existence : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ (𝔲 : Sub r) (D : cell_lifting_data g r M 𝔲),
  (∃ 𝒮 : Set (poly_degree_bound_structure g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ extended_siegel_domain g r, ∃ Z ∈ 𝒮, T ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2) ∧ ∀ Z : poly_degree_bound_structure g r M 𝔲, ∀ T ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2,
    shifted_set (pair_well_formed g 𝔲) T ⊆ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 ∧ (shifted_set (pair_well_formed g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → algebraic_dependence_over_subfield_theta_series_lie_algebra ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : triplet_structure (g + r) in 𝓝[extended_siegel_domain g r] T, Matrix.of (S T') ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲 ∧ T' + corner_pair g (Matrix.of (S T')) ∈ Z.Z
def transcendence_rank_stratification_properties : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ (𝔲 : Sub r) (D : cell_lifting_data g r M 𝔲), F.homogeneous_span_condition D.θ F.algebraic_closure_Q_in_C (extended_siegel_domain g r) ∧
  (∀ (K : Subfield ℂ), F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K ⊆ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) K ∧ (∀ W, F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K) W ↔
    F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) K) W ∧ ∀ T ∈ W, shifted_set (pair_well_formed g 𝔲) T ⊆ W) ∧
    ∀ T ∈ extended_siegel_domain g r, rank_in_subset K (D.θ T) ≤ rank_in_subset K (co M T) ∧ rank_in_subset K (co M T) ≤ rank_in_subset K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (extended_siegel_domain g r) D.theta_specialization (D.unit_avoidance_subset K T) = rank_in_subset K (D.θ T)) ∧
      (shifted_set (pair_well_formed g 𝔲) T ⊆ F.unit_avoidance_subset (extended_siegel_domain g r) (co M) K T → rank_in_subset K (co M T) = rank_in_subset K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, fixes_low_vectors γ → F.relation_structure (extended_siegel_domain g r) D.theta_specialization fun T T' => T ∈ extended_siegel_domain g r ∧ T' = multiplicative_action_instance γ.1 T
def subgroup_lift_for_polynomials : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) theta_series_sub (a a' : triplet_structure (g + r)), lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub → good_sequence_properties 𝔮 a →
  a' ∈ shifted_set 𝔟 a → good_sequence_properties h_lie_subalgebra a' →
    (∀ 𝔲 (D : cell_lifting_data g r M 𝔲) (D₁ : cell_lifting_data g r M theta_series_sub), pair_well_formed g 𝔲 ≤ 𝔟 → algebraic_dependence_over_subfield_theta_series_lie_algebra F.algebraic_closure_Q_in_C (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (coefficient_sum_type g r M × coefficient_sum_type g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.algebraic_closure_Q_in_C) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ star_preserves_lie_bracket g r M, ∃ γ' ∈ star_preserves_lie_bracket g r M, good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 p) ∧ good_sequence_properties h_lie_subalgebra (multiplicative_action_instance γ'.1 p') ∧ multiplicative_action_instance γ'.1 p' ∈ shifted_set 𝔟 (multiplicative_action_instance γ.1 p)
end theta_series_lie_algebra
