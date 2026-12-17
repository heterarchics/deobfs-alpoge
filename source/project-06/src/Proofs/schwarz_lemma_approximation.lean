module
public import Proofs.minkowski_lattice_height_bounds
public import Proofs.conductor_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Matrix

def generalized_approximation_property_height_and_lattice_definitions : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
    (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam

def matrix_permutation_norm_bound_height_and_lattice_definitions_3 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def schwarz_lemma_type_I (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), bounded_integral_vectors L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b| ≤ C n R d * minkowski_bound_constant K h₁

def approximation_theorem_type (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def schwarz_lemma_type_II (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), bounded_integral_vectors L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ energy_vector (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * minkowski_bound_constant K h₁) * min (lam i) (lam j)

def determinant_map_multiplicative : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    compound_matrix s (M * N) = compound_matrix s M * compound_matrix s N ∧ compound_matrix s (1 : Matrix (Fin n) (Fin n) A) = 1 ∧
    ∀ u : Fin s → Fin n → A, max_minors_matrix (fun b => M *ᵥ u b) = compound_matrix s M *ᵥ max_minors_matrix u

def determinant_bound_with_weights_height_and_lattice_definitions_2 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def ultrametric_determinant_bound_height_and_lattice_definitions_2 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def exterior_power_orthogonality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → K),
      ξ ≠ 0 ∧ weighted_sum_sieve_parameters_and_approximation ξ = weighted_sum_sieve_parameters_and_approximation (max_minors_matrix (restrict_columns u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ left_kernel_of_one_minus_eps : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = max_minors_matrix (fun a : Fin (n - k) => u (J.orderEmbOfFin left_kernel_of_one_minus_eps a))

def subspace_theorem_bound_height_and_lattice_definitions_2 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), bounded_integral_vectors L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (minkowski_bound_constant K h₁ + Real.log (product_abs_norms_finite_places T) + S₀) ≤ h →
      weighted_sum_sieve_parameters_and_approximation (max_minors_matrix (restrict_columns x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def subspace_theorem_parameter (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + aux_param_fn n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, good_element_condition_valuation_integrality_spectral_2 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def subspace_theorem_main : Prop :=
  ∀ (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn : ℕ → ℕ → ℕ → ℕ), main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2 → schwarz_lemma_type_I C₃ →
    schwarz_lemma_type_II aux_param_fn → determinant_map_multiplicative → determinant_bound_with_weights_height_and_lattice_definitions_2 → ultrametric_determinant_bound_height_and_lattice_definitions_2 → exterior_power_orthogonality → subspace_theorem_bound_height_and_lattice_definitions_2 (subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn)

def gap_principle_span (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), bounded_integral_vectors L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * weighted_sum_sieve_parameters_and_approximation (max_minors_matrix (restrict_columns x k hk.le)) + C n R d * minkowski_bound_constant K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      orthogonality_submodule L (max_minors_matrix (restrict_columns x k hk.le)) = Submodule.span K {max_minors_matrix (restrict_columns x k hk.le)}

def successive_minimum_bound : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    bounded_integral_vectors L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), is_special_submodule L T →
      submodule_max_minors T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def orthogonal_vector_existence_height_and_lattice_definitions : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ weighted_sum_sieve_parameters_and_approximation y ≤ submodule_max_minors T

def denominator_clearing_height_and_lattice_definitions (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      bounded_integral_vectors (fun r j => (m r : K) * L r j) (C n R d * (1 + sup_height_over_rows L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + sup_height_over_rows L)

def integral_scaling_bound_height_and_lattice_definitions_2 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (μ • x) ≤ Real.exp (weighted_sum_sieve_parameters_and_approximation x + C d * (1 + Real.log |(discr K : ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (μ • x)

def iteration_complexity_parameter (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + w_complexity d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def main_bounding_claim : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ), generalized_approximation_property_height_and_lattice_definitions →
    schwarz_lemma_type_I C₃ → gap_principle_span C₇ → successive_minimum_bound → orthogonal_vector_existence_height_and_lattice_definitions → denominator_clearing_height_and_lattice_definitions Cₛ → integral_scaling_bound_height_and_lattice_definitions_2 w_complexity →
    subspace_theorem_bound_height_and_lattice_definitions_2 G → orthogonal_constant_function (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity)

def galois_extension_discriminant_bound_height_and_lattice_definitions (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def height_preserved_under_embedding_height_and_lattice_definitions_3 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), weighted_sum_sieve_parameters_and_approximation (fun i => ι (x i)) = weighted_sum_sieve_parameters_and_approximation x

def height_preserved_under_automorphism : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    weighted_sum_sieve_parameters_and_approximation (fun i => g (x i)) = weighted_sum_sieve_parameters_and_approximation x

def integer_relation_height_bound_height_and_lattice_definitions : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (sup_norm_integer_vector z) ≤ (Module.finrank ℚ M : ℝ) * weighted_sum_sieve_parameters_and_approximation y + Real.log (Module.finrank ℚ M)

def bounding_function_computation_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e t) + d.factorial + 1

def main_theorem_hypotheses_height_and_lattice_definitions : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ), orthogonal_constant_function A → galois_extension_discriminant_bound_height_and_lattice_definitions C → height_preserved_under_embedding_height_and_lattice_definitions_3 →
    height_preserved_under_automorphism → integer_relation_height_bound_height_and_lattice_definitions → integer_orthogonal_constant_function (bounding_function_computation_height_and_lattice_definitions A C)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
