module
public import Proofs.height_function_structure
public import Proofs.galois_separation_bounds
public import Proofs.galois_approximation_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def local_approximation_property_lattice_approximation_and_height_bounds (c : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data w.tomasking_structure cp p) : Prop :=
  ∀ (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (N : ℕ) [NeZero N] (reindexed_Q : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q),
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      theta_automorphic_forms.parameter_conditions lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (theta_automorphic_forms.τ • u) = 0 → p.1.ι (theta_automorphic_forms.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : product_finite_type → 𝓞 L), Loc V₀ → Loc V₀' →
      probability_x (fun o => V₀ o ≠ w.twisted_module_map 1 theta_automorphic_forms.X o + u * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o) ≤ sc.τ / 4 →
      probability_x (fun o => V₀' o ≠ w.twisted_module_map 1 theta_automorphic_forms.X o + u' * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.good_reduction_element sc theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ)) x →
      w.good_reduction_element sc theta_automorphic_forms.a (fun α => α.elim V₀' fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ)) x' →
      dist (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x)) (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x')) ≤ g.β / sc.T

def local_approximation_property_with_shift (c : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data w.tomasking_structure cp p) : Prop :=
  ∀ (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (approx_condition_A : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → CoefficientData g), (∀ α i, (approx_condition_A α).φ i = 1) →
      (∀ α i, (approx_condition_A α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (approx_condition_A (none, τ)).f i = (approx_condition_A (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (approx_condition_A (none, τ)).f i = (approx_condition_A (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (approx_condition_A (none, τ')).f i = (approx_condition_A (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (X : product_finite_type → vec_mod_q w.D N) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp),
      (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T → (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T →
      uniform_random_variable (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (reindexed_Q : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (U : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)),
      (∀ γ, uniform_random_variable (U γ)) → (∀ a, measurable_wrt (U (.inl a)) T₀) → (∀ b, measurable_wrt (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ reindexed_Q γ ∧ (Fintype.card w.D : ℝ) * Real.log (reindexed_Q γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (U γ))) →
      (reindexed_Q (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : product_finite_type → 𝓞 L), Loc V₀ → Loc V₀' →
      probability_x (fun o => V₀ o ≠ w.twisted_module_map 1 X o + u * w.twisted_module_map 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      probability_x (fun o => V₀' o ≠ w.twisted_module_map 1 X o + u' * w.twisted_module_map 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.good_reduction_element sc (fun i => (approx_condition_A i).iterative_join) (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (U γ)) x →
      w.good_reduction_element sc (fun i => (approx_condition_A i).iterative_join) (fun α => α.elim V₀' fun γ => w.twisted_module_map 1 (U γ)) x' →
      dist (S.base_point (g.β.toNNReal • x)) (S.base_point (g.β.toNNReal • x')) ≤ g.β / sc.T

end spectral_character_approximation.lattice_approximation_and_height_bounds
