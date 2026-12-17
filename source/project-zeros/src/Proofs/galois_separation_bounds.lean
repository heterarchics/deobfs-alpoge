module
public import Proofs.field_sieve_construction
public import Proofs.field_approximation_sieve
public import Proofs.galois_valuation_combining
public import Proofs.p_adic_sieve_approximation
public import Proofs.unipotent_lattice_error

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve L)

def approximation_property_def_field_sieve_construction {ν : Type} [Fintype ν] (ω : prime_weight_structure) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → product_finite_type → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.weight_exception_sum_bound ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V →
    dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P n a E) ≤ e

end main_construction_data_additive_combinatorics_sieve

structure structured_data (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    (N : ℕ) [NeZero N] (reindexed_Q : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (reindexed_Q γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  iterative_join : ∀ i, decreasing_truncated_sequence_prop sc.n (a i)
  consistent_weighting_4 : ∀ i, g.consistent_weighting (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  scaled_power_matrix : ℝ
  beta_le_complexity : g.β ≤ scaled_power_matrix
  masking_complexity_bound : scaled_power_matrix ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  distance_p1X_2L : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ scaled_power_matrix * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    scaled_power_matrix * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : product_finite_type → vec_mod_q w.D N
  T₀ : product_finite_type → witt_vector_root_data
  T₁ : product_finite_type → hp_decomp
  card_le_exp_t_2 : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T
  card_le_exp_t : (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T
  unit_interval_measure : uniform_random_variable fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)
  proper_action_2 : ∀ γ, uniform_random_variable (U γ)
  measurable_inl_x : ∀ a, measurable_wrt (U (.inl a)) T₀
  measurable_on_inr : ∀ b, measurable_wrt (U (.inr b)) T₁
  h_galois_bound_3 : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ reindexed_Q γ ∧ (Fintype.card w.D : ℝ) * Real.log (reindexed_Q γ) ≤ sc.T
  galois_embedding : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
    w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (U γ))
  h_galois_bound_4 : (reindexed_Q (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace structured_data
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
  (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)

def V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L := fun α => α.elim (w.twisted_module_map 1 theta_automorphic_forms.X) fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => theta_automorphic_forms.scaled_power_matrix.toNNReal * theta_automorphic_forms.a i m μ

def parameter_conditions (lo hi : ℝ) : Prop :=
  ∀ m μ, (theta_automorphic_forms.a (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end structured_data

def main_separation_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (N : ℕ) [NeZero N] (reindexed_Q : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)
      (p : place_type_measure_minkowski_constructions L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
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
      dist ((w.pair_equiv_fin_mul p).base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x)) ((w.pair_equiv_fin_mul p).base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x')) ≤ g.β / sc.T

end additive_combinatorics_sieve.Field.field_galois_approximation
