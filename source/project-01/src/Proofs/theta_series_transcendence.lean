import Proofs.symplectic_block_matrix_2
import Proofs.diophantine_lie_approximation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev optional_ordered_pair (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def theta_series_sum_theta_series_lie_algebra (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def B_lt_C (τ : valuation_ring_structure g) (x y : fin_g_coproduct g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * theta_series_sum_theta_series_lie_algebra τ (x + y)
def ef (M : ℕ) (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℝ) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : ℂ := B_lt_C τ (fun i => ((c i : ℕ) : ℝ) / M) y
def subfield_gen {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def algebraic_dependence_over_subfield_theta_series_lie_algebra {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (subfield_gen K x) (y c / y c₀)
def rank_in_subset {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def exists_nonvanishing_homogeneous {M : ℕ} (𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))) (x : discrete_parameter_type g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def bounded_norm_growth (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : valuation_ring_structure g, hermite_reduction_conditions c τ → ∀ y,
  Real.exp (-(C * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖ef M τ y‖ ∧ ‖ef M τ y‖ ≤ C
structure good_basis_data (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))) : Prop where
  fin_prod_embedding : filtration_pair g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (H_det_one γ.1 τ)
  base : Base g M c 𝒯
  low : bounded_norm_growth g M c
  implies_4 : galois_conjugation_condition g M
structure main_structural_conditions_theta_series_lie_algebra (g r M : ℕ) (𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))) : Prop where
  off : ∀ T ∈ extended_siegel_domain g r, exists_nonvanishing_homogeneous 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∃ (π : optional_ordered_pair r → extended_index_type_sieve_bilinear_intersection_axioms g M ≃ extended_index_type_sieve_bilinear_intersection_axioms g M) (ζ : discrete_parameter_type g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ extended_siegel_domain g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (H_det_one γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ main_result_5_2 g r M ↔ fixes_low_vectors γ ∧ ∀ T ∈ extended_siegel_domain g r, sieve_parameter_conditions (co M T) (co M (H_det_one γ.1 T))
  fin : ∃ G : Finset (multiplicative_submultiplicative (g + r)), ∀ γ, fixes_low_vectors γ → (∀ δ ∈ main_result_5_2 g r M, γ * δ * γ⁻¹ ∈ main_result_5_2 g r M) ∧
    ∃ γ' ∈ G, fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ main_result_5_2 g r M
  poly_congruent_mod_uniformizer_implies_divisibility : ∀ γ ∈ main_result_5_2 g r M, (approx_mod_integer (2 * M) (submatrix_top_left_sum_type γ.1) 1 ∨ r = 0 ∧ approx_mod_integer (2 * M) (submatrix_top_left_sum_type γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (phi_preserves_sum_condition g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r, sieve_parameter_conditions (co M T) (co M T') → ∃ γ ∈ main_result_5_2 g r M, T' = H_det_one γ.1 T
  injective_linear_preserves_rank : ∀ T ∈ extended_siegel_domain g r, ∀ (Δ : valuation_ring_structure (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  grow_function : ∃ C : ℝ, ∀ T ∈ extended_siegel_domain g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(d_tau_bound_inequality T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (discrete_parameter_type g r M → ℂ), IsCompact K → (∀ x ∈ K, exists_nonvanishing_homogeneous 𝒯 x) → ∃ K' ⊆ extended_siegel_domain g r, IsCompact K' ∧
    ∀ T ∈ extended_siegel_domain g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ orbit_action (main_result_5_2 g r M) K'
structure poly_degree_bound_structure (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → discrete_parameter_type g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → discrete_parameter_type g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, equivalent_quadratic_forms (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def poly_degree_bound_structure.computable_with_exp_bound {M : ℕ} {𝔲 : Sub r} (Z : poly_degree_bound_structure g r M 𝔲) : Set (valuation_ring_structure (g + r)) :=
  {T ∈ extended_siegel_domain g r | ∀ i, product_powers Z.β (co M T) i ≠ 0 ∧ product_powers Z.β' (co M T) i ≠ 0}
def poly_degree_bound_structure.Z {M : ℕ} {𝔲 : Sub r} (Z : poly_degree_bound_structure g r M 𝔲) : Set (valuation_ring_structure (g + r)) :=
  {T ∈ extended_siegel_domain g r | product_powers Z.β (co M T) = product_powers Z.β' (co M T)}

def complement_existence_property : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ symm_implies g, (∀ y, ef M τ y ≠ 0) ∧
  (∀ y y', sieve_parameter_conditions (ef M τ y) (ef M τ y') → ∃ l : fin_g_coproduct g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : fin_g_coproduct g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => ef M τ (y + t • η) c) (s * ef M τ y c) 0) → η = 0) ∧
  ∀ x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (ef M τ y) P = 0) → eval x P = 0) → ∃ y, sieve_parameter_conditions (ef M τ y) x
def symmetry_condition : Prop := ∀ g r, (∀ T ∈ extended_siegel_domain g r, (∀ (x : fin_g_coproduct g → ℚ) (b m : Fin r → ℚ),
    main_result T (Sum.elim x (Sum.elim b (-m)) ∘ (phi_preserves_sum_condition g r).symm) = B_lt_C (moment_matrix T) (fun i => x i) (second_projection_is_family T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (d_tau_bound_inequality T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → main_result (mobius_transform_matrix_quadratic_form_bounds (exp_image 1 b c) T) (exp_image 1 b c *ᵥ y) = main_result T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => main_result (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = ef M (moment_matrix T) (second_projection_is_family T *ᵥ fun j => to_int_finsupp k.1 j) k.2 *
      ex ((fun j => (to_int_finsupp k.1 j : ℂ)) ⬝ᵥ d_tau_bound_inequality T *ᵥ (fun j => (to_int_finsupp k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = rational_theta_series M (moment_matrix T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : discrete_parameter_type (g₁ + g) (r₁ + r) M → discrete_parameter_type g₁ r₁ M) (π₂ : discrete_parameter_type (g₁ + g) (r₁ + r) M → discrete_parameter_type g r M),
    (∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r, ∀ k, co M (product_D_functional s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def product_sd_lower_bound : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => bounded_norm_growth g M c
def base_data_existence_prop : Prop := ∀ g, chain_threshold_structure fun M => ∃ c 𝒯, good_basis_data g M c 𝒯
def character_eigenvalue_prop : Prop := ∀ g (γ : multiplicative_submultiplicative g), ∃ e : fin_g_coproduct g → ℤ, (approx_mod_integer 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, theta_series_sum_theta_series_lie_algebra (H_det_one γ.1 τ) (toR (int_to_rat_matrix γ.1) *ᵥ y) = s * B_lt_C τ (fun i => (e i : ℝ) / 2) y
def base_implies_main_prop : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → main_structural_conditions_theta_series_lie_algebra g r M 𝒯

def composition_compatibility_prop_theta_series_lie_algebra : Prop := ∀ g r σ (T T' T'' : valuation_ring_structure (g + r)) u u'' α, stabilizes_low_vectors α → compatible_isomorphism_structure σ T T' u → compatible_isomorphism_structure σ (mobius_transform_matrix_quadratic_form_bounds α T) T'' u'' →
  ∃ β, stabilizes_low_vectors β ∧ shift_invariant_data u u'' α β ∧ T'' = mobius_transform_matrix_quadratic_form_bounds β T'
def relation_algebraic_properties_prop : Prop := ∀ g r, (∀ σ (T T' : valuation_ring_structure (g + r)) u, compatible_isomorphism_structure σ T T' u →
    (∃ u', compatible_isomorphism_structure σ.symm T' T u' ∧ ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) ∧
    (∀ σ' T'' u', compatible_isomorphism_structure σ' T' T'' u' → compatible_isomorphism_structure (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : valuation_ring_structure (g₁ + r₁)) u₁, compatible_isomorphism_structure σ s s' u₁ → compatible_isomorphism_structure σ (product_D_functional s T) (product_D_functional s' T') fun N => block_matrix_reindex_holds (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', compatible_isomorphism_structure σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, submatrix_top_left_sum_type (u' N) = submatrix_top_left_sum_type (u N) ∧ (u' N).submatrix (phi_preserves_sum_condition g r' ∘ .inl) (phi_preserves_sum_condition g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (phi_preserves_sum_condition g r ∘ .inl) (phi_preserves_sum_condition g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) 1 → ∀ T ∈ extended_siegel_domain g r, compatible_isomorphism_structure (RingEquiv.refl ℂ) T (H_det_one γ.1 T) fun _ => γ.1
def galois_equivariance_prop : Prop := ∀ g r M, 0 < M → galois_conjugation_condition g M → ∀ σ : ℂ ≃+* ℂ, σ (epsilon_M M) = epsilon_M M → ∀ T ∈ extended_siegel_domain g r,
  ∃ T' u, compatible_isomorphism_structure σ T T' u ∧ F.frobenius_data_unitary_approximation_setup (extended_siegel_domain g r) (co M) σ T T'

def linear_equivalence_existence : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def transcendence_degree_bound_theta_series_lie_algebra : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def transcendence_rank_axioms : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ rank_in_subset K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  rank_in_subset K x + rank_in_subset (subfield_gen K x) y = rank_in_subset K y + rank_in_subset (subfield_gen K y) x ∧ (algebraic_dependence_over_subfield_theta_series_lie_algebra K x y ↔ rank_in_subset (subfield_gen K x) y = 0) ∧
  ∀ K', K ≤ K' → rank_in_subset K' x ≤ rank_in_subset K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → rank_in_subset K' x = rank_in_subset K x)
def rank_bound_inequality : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ T ∈ extended_siegel_domain g r,
  rank_in_subset (subfield_gen F.algebraic_closure_Q_galois_stabilizer_arithmetic (rational_theta_series M (moment_matrix T))) (co M T) + sd (moment_matrix T) ≤ ex_mem_degree_sum (minimal_sub_object T) T
def density_of_good_elements : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, good_sequence_properties 𝔥 T →
  T ∈ closure {T' ∈ shifted_set 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.algebraic_closure_Q_galois_stabilizer_arithmetic}
def uniform_reduction_to_diagonal : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, good_sequence_properties 𝔥 T →
  (∀ T' ∈ shifted_set 𝔥 T, rank_in_subset F.algebraic_closure_Q_galois_stabilizer_arithmetic (co M T') ≤ ex_mem_degree_sum 𝔥 T) ∧ (∃ T' ∈ shifted_set 𝔥 T, rank_in_subset F.algebraic_closure_Q_galois_stabilizer_arithmetic (co M T') = ex_mem_degree_sum 𝔥 T ∧
    shifted_set 𝔥 T ⊆ F.implies_loc (extended_siegel_domain g r) (co M) F.algebraic_closure_Q_galois_stabilizer_arithmetic T') ∧ F.homogeneous_span_condition (co M) F.algebraic_closure_Q_galois_stabilizer_arithmetic (shifted_set 𝔥 T) ∧
  ∀ x, exists_nonvanishing_homogeneous 𝒯 x → (∀ k (P : MvPolynomial (discrete_parameter_type g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ shifted_set 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ shifted_set 𝔥 T, sieve_parameter_conditions (co M T') x
def exists_reduction_family : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → (∃ hl_bound, F.cone_data_transcendence_cone_existence (extended_siegel_domain g r) (co M) hl_bound) ∧ F.homogeneous_span_condition (co M) F.algebraic_closure_Q_galois_stabilizer_arithmetic (extended_siegel_domain g r)
def local_analytic_stratification : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ (𝔲 : Sub r) (D : cell_lifting_data g r M 𝔲),
  (∃ 𝒮 : Set (poly_degree_bound_structure g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ extended_siegel_domain g r, ∃ Z ∈ 𝒮, T ∈ Z.computable_with_exp_bound) ∧ ∀ Z : poly_degree_bound_structure g r M 𝔲, ∀ T ∈ Z.computable_with_exp_bound,
    shifted_set (unit_is_type_fn g 𝔲) T ⊆ Z.computable_with_exp_bound ∧ (shifted_set (unit_is_type_fn g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → algebraic_dependence_over_subfield_theta_series_lie_algebra ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : valuation_ring_structure (g + r) in 𝓝[extended_siegel_domain g r] T, Matrix.of (S T') ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲 ∧ T' + corner_pair g (Matrix.of (S T')) ∈ Z.Z
def is_fraction_of_algebraic : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ (𝔲 : Sub r) (D : cell_lifting_data g r M 𝔲), F.homogeneous_span_condition D.θ F.algebraic_closure_Q_galois_stabilizer_arithmetic (extended_siegel_domain g r) ∧
  (∀ (K : Subfield ℂ), F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K ⊆ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) K ∧ (∀ W, F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K) W ↔
    F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) K) W ∧ ∀ T ∈ W, shifted_set (unit_is_type_fn g 𝔲) T ⊆ W) ∧
    ∀ T ∈ extended_siegel_domain g r, rank_in_subset K (D.θ T) ≤ rank_in_subset K (co M T) ∧ rank_in_subset K (co M T) ≤ rank_in_subset K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (extended_siegel_domain g r) D.G_composition (D.implies_loc K T) = rank_in_subset K (D.θ T)) ∧
      (shifted_set (unit_is_type_fn g 𝔲) T ⊆ F.implies_loc (extended_siegel_domain g r) (co M) K T → rank_in_subset K (co M T) = rank_in_subset K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, fixes_low_vectors γ → F.relation_structure (extended_siegel_domain g r) D.G_composition fun T T' => T ∈ extended_siegel_domain g r ∧ T' = H_det_one γ.1 T
def pairwise_comparison_property : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) theta_series_sub (a a' : valuation_ring_structure (g + r)), lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub → good_sequence_properties 𝔮 a →
  a' ∈ shifted_set 𝔟 a → good_sequence_properties h_lie_subalgebra a' →
    (∀ 𝔲 (D : cell_lifting_data g r M 𝔲) (D₁ : cell_lifting_data g r M theta_series_sub), unit_is_type_fn g 𝔲 ≤ 𝔟 → algebraic_dependence_over_subfield_theta_series_lie_algebra F.algebraic_closure_Q_galois_stabilizer_arithmetic (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (discrete_parameter_type g r M × discrete_parameter_type g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.algebraic_closure_Q_galois_stabilizer_arithmetic) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ main_result_5_2 g r M, ∃ γ' ∈ main_result_5_2 g r M, good_sequence_properties 𝔮 (H_det_one γ.1 p) ∧ good_sequence_properties h_lie_subalgebra (H_det_one γ'.1 p') ∧ H_det_one γ'.1 p' ∈ shifted_set 𝔟 (H_det_one γ.1 p)
end theta_series_lie_algebra
