import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.irreducible_component_dimension

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def lie_module_dimension_condition (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ →
  is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) ∧ dim (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) = ex_mem_degree_sum 𝔩 τ
def prime_set (B : Set (valuation_ring_structure g)) : Prop := ∀ M', ∀ f ∈ unrestricted_homogeneous_eval_set M', ∀ f' ∈ unrestricted_homogeneous_eval_set M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def divisibility_prime_filter_condition (M : ℕ) (B : Set (valuation_ring_structure g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ unrestricted_homogeneous_eval_set M', ∀ f' ∈ unrestricted_homogeneous_eval_set M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def subadditive_monotone_function_weight_system_pairing_2 (M : ℕ) (B : Set (valuation_ring_structure g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative g),
    (∀ i, γ i ∈ stab_u g M ∧ ∀ τ ∈ B, H_det_one (γ i).1 τ ∈ B) ∧ ∀ Y : real_matrix g ℚ, subring_second_projection_condition Y →
      A * Y - Y * A = ∑ i, c i • (int_to_rat_matrix (γ i).1 * Y * int_to_rat_matrix (γ i)⁻¹.1 - Y)
def nonvanishing_function_on_subset (g M : ℕ) : Prop := ∀ W : Set (valuation_ring_structure g), is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W →
  ∃ (B : Set (valuation_ring_structure g)) (h : valuation_ring_structure g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ unrestricted_homogeneous_eval_set M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ orbit_action (stab_u g M) B) ∧ prime_set B ∧ (∀ τ ∈ B, stewart_theorem_identity 𝔩 τ ∧ B ⊆ shifted_set 𝔩 τ) ∧ subadditive_monotone_function_weight_system_pairing_2 M B 𝔩
theorem number_field_extension_bound_identity : master_axioms = ∀ g, chain_threshold_structure (lie_module_dimension_condition g) := rfl
theorem valuation_subring_nonvanishing_identity : proper_valuation_subring = ∀ g, chain_threshold_structure (nonvanishing_function_on_subset g) := rfl
def bounded_nilpotent_factorization_data (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, filtration_pair g M' 𝒯
def transfer_relation_at_N (σ : ℂ ≃+* ℂ) (u : ℕ → real_matrix g ℤ) (N : ℕ) (τ τ' : valuation_ring_structure g) : Prop :=
  ∃ u₁, is_Galois_equivariant_pair σ τ τ' u₁ ∧ approx_mod_integer N (u₁ N) (u N)
def transfer_set_map (σ : ℂ ≃+* ℂ) (u : ℕ → real_matrix g ℤ) (B X : Set (valuation_ring_structure g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, transfer_relation_at_N σ u N τ τ'
def field_data (X : Set (valuation_ring_structure g)) (x : valuation_ring_structure g) : Prop := x ∈ X ∧ ∀ γ : multiplicative_submultiplicative g, H_det_one γ.1 x ∈ X → H_det_one γ.1 '' X = X

def global_approximation_property : Prop := ∀ g σ (τ τ' : valuation_ring_structure g) u, is_Galois_equivariant_pair σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ symm_implies g, ∃ τ₁', transfer_relation_at_N σ u N τ₁ τ₁'
def cocycle_and_monotonicity : Prop := ∀ g, (∀ (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℚ) (m : fin_g_coproduct g → ℤ), coefficient_true_branch τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * coefficient_true_branch τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (unrestricted_homogeneous_eval_set M : Set (valuation_ring_structure g → ℂ)) ⊆ unrestricted_homogeneous_eval_set M' ∧ stab_u g M' ≤ stab_u g M
def exists_reduction_family : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → F.cone_data_transcendence_cone_existence (symm_implies g) (rational_theta_series M) 𝒯
def primality_on_support : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → lie_module_dimension_condition g M ∧ ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ → ∀ f ∈ unrestricted_homogeneous_eval_set M, ∀ f' ∈ unrestricted_homogeneous_eval_set M,
  (∀ x ∈ shifted_set 𝔩 τ, f x * f' x = 0) → (∀ x ∈ shifted_set 𝔩 τ, f x = 0) ∨ ∀ x ∈ shifted_set 𝔩 τ, f' x = 0
theorem main_result_from_hypotheses_matrix_quadratic_form_bounds (h : forall_g_exists_base) (h' : primality_on_support) : master_axioms := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def valuation_etale_compatibility : Prop := ∀ g σ (τ τ' : valuation_ring_structure g) u, is_Galois_equivariant_pair σ τ τ' u →
  (∃ u', is_Galois_equivariant_pair σ.symm τ' τ u' ∧ ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1 ∧ approx_mod_integer N (u N * u' N) 1 ∧
    ∀ x x', transfer_relation_at_N σ u N x x' ↔ transfer_relation_at_N σ.symm u' N x' x) ∧
  ∀ (γ : multiplicative_submultiplicative g) τ'' u'', is_Galois_equivariant_pair σ (H_det_one γ.1 τ) τ'' u'' → ∃ β : multiplicative_submultiplicative g, τ'' = H_det_one β.1 τ' ∧
    ∀ N, 0 < N → approx_mod_integer N (u'' N * γ.1) (β.1 * u N)
def zero_sum_existence : Prop := ∀ g σ (τ τ' : valuation_ring_structure g) u (M N : ℕ), is_Galois_equivariant_pair σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.relation_structure (symm_implies g) (unrestricted_homogeneous_eval_set M) (transfer_relation_at_N σ u N)
def connected_component_subgroup : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def main_rank_bound : Prop := ∀ g (𝔩 : Lie g) τ (β : multiplicative_submultiplicative g), stewart_theorem_identity 𝔩 τ → H_det_one β.1 '' shifted_set 𝔩 τ = shifted_set 𝔩 τ → galois_descent_data_galois_descent_framework (int_to_rat_matrix β.1) 𝔩 𝔩 ∧
  (approx_mod_integer 4 β.1 1 ∨ approx_mod_integer 4 β.1 (-1) → ∀ z : real_matrix g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → int_to_rat_matrix β.1 * z = z * int_to_rat_matrix β.1)
def matrix_divisibility_scaling_matrix_quadratic_form_bounds : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def ring_hom_commutes : Prop := ∀ g (u : ℕ → real_matrix g ℤ), (∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, approx_mod_integer N (u N * v) 1) → ∀ U U' : Submodule ℚ (real_matrix g ℚ), permutation_agreement_data u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ u_sub : Submodule ℚ (real_matrix g ℚ), permutation_agreement_data u U u_sub → permutation_agreement_data u U (U' ⊓ u_sub : Submodule ℚ (real_matrix g ℚ))) ∧
    permutation_agreement_data u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (real_matrix g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (real_matrix g ℚ))
def small_height_null_vector : Prop := ∀ g M ρ (x' x : valuation_ring_structure g) u (𝔩 : Lie g) τ₀ (B : Set (valuation_ring_structure g)), bounded_nilpotent_factorization_data g M → is_Galois_equivariant_pair ρ x' x u → compatible_tau_lie 𝔩 τ₀ →
  x' ∈ B → divisibility_prime_filter_condition M B → (∀ τ' ∈ B, ∃ τ ∈ orbit_action (stab_u g M) (shifted_set 𝔩 τ₀), transfer_relation_at_N ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ stab_u g M, x ∈ H_det_one γ.1 '' shifted_set 𝔩 τ₀ ∧ transfer_set_map ρ u B (H_det_one γ.1 '' shifted_set 𝔩 τ₀)
def pigeonhole_height_bound_height_comparison_framework : Prop := ∀ g M 𝒯 ρ (x' x : valuation_ring_structure g) u (𝔩 coset_elem : Lie g) (B : Set (valuation_ring_structure g)), filtration_pair g M 𝒯 → is_Galois_equivariant_pair ρ x' x u →
  stewart_theorem_identity 𝔩 x → field_data (shifted_set 𝔩 x) x → x' ∈ B → transfer_set_map ρ u B (shifted_set 𝔩 x) → stewart_theorem_identity coset_elem x' → subadditive_monotone_function_weight_system_pairing_2 M B coset_elem → permutation_agreement_data u coset_elem 𝔩
def existence_of_good_step : Prop := ∀ g M ρ (y' y : valuation_ring_structure g) u₀ (𝔩 : Lie g) τ₀, bounded_nilpotent_factorization_data g M → nonvanishing_function_on_subset g M → is_Galois_equivariant_pair ρ y' y u₀ → stewart_theorem_identity 𝔩 τ₀ →
  ∃ (coset_elem : Lie g) (x' x : valuation_ring_structure g) (u : ℕ → real_matrix g ℤ), stewart_theorem_identity coset_elem x' ∧ field_data (shifted_set 𝔩 τ₀) x ∧ is_Galois_equivariant_pair ρ x' x u ∧ permutation_agreement_data u coset_elem 𝔩 ∧
    F.mapped_sub (flip (transfer_relation_at_N ρ u₀ (2 * M ^ 2))) (orbit_action (stab_u g M) (shifted_set 𝔩 τ₀)) ⊆ orbit_action (stab_u g M) (shifted_set coset_elem x')
def monomial_decomposition : Prop := ∀ g M σ (τ τ' : valuation_ring_structure g) u (𝔩 : Lie g), bounded_nilpotent_factorization_data g M → nonvanishing_function_on_subset g M → is_Galois_equivariant_pair σ τ τ' u → stewart_theorem_identity 𝔩 τ →
  ∃ coset_elem : Lie g, stewart_theorem_identity coset_elem τ' ∧ Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 ∧ ex_mem_degree_sum coset_elem τ' = ex_mem_degree_sum 𝔩 τ ∧
    transfer_set_map σ u (shifted_set 𝔩 τ) (shifted_set coset_elem τ')
def mv_poly_subst_adjoin : Prop := ∀ g M σ (τ τ' : valuation_ring_structure g) u (𝔩 coset_elem : Lie g), bounded_nilpotent_factorization_data g M → nonvanishing_function_on_subset g M → is_Galois_equivariant_pair σ τ τ' u → stewart_theorem_identity 𝔩 τ →
  stewart_theorem_identity coset_elem τ' → Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 → transfer_set_map σ u (shifted_set 𝔩 τ) (shifted_set coset_elem τ') → permutation_agreement_data u 𝔩 coset_elem ∧
    ∀ τ₁ ∈ shifted_set 𝔩 τ, ∃ τ₁' ∈ shifted_set coset_elem τ', ∃ u₁, is_Galois_equivariant_pair σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : multiplicative_submultiplicative g,
      approx_mod_integer 4 γ.1 1 ∧ H_det_one γ.1 '' shifted_set coset_elem τ' = shifted_set coset_elem τ' ∧ approx_mod_integer N (u₁ N) (γ.1 * u N)
def product_ideal_membership_ideal_membership_bounds : Prop := ∀ g σ (τ τ' : valuation_ring_structure g) u, is_Galois_equivariant_pair σ τ τ' u → trivial_ad_span_condition τ → trivial_ad_span_condition τ'
def main_theorem_chain_matrix_quadratic_form_bounds : Prop := forall_g_exists_base → proper_valuation_subring → analytic_coordinate_subalgebra → galois_gl_finite_fiber → field_descent_valuation → axiom_dimension_formula → special_element_in_closure → special_elements_countable_zero_rank → valuation_etale_compatibility → ring_hom_commutes → monomial_decomposition → mv_poly_subst_adjoin → product_ideal_membership_ideal_membership_bounds → lie_lattice_transfer_property_matrix_quadratic_form_bounds

end matrix_quadratic_form_bounds
