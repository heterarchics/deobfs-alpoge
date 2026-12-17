module
public import Proofs.field_sieve_construction
public import Proofs.field_approximation_condition
public import Proofs.galois_valuation_product
public import Proofs.lipschitz_sieve_bounds
public import Proofs.unipotent_lattice_error

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve L)

def structure_morphism_data {ν : Type} [Fintype ν] (ω : prime_weight_structure) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → saturation_set → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.weight_exception_sum_bound ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V →
    dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.cone_module_from_family P n a E) ≤ e

end main_construction_data_additive_combinatorics_sieve

structure structured_data (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    (N : ℕ) [NeZero N] (algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  iterative_join : ∀ i, decreasing_truncated_sequence_prop sc.n (a i)
  consistent_weighting_4 : ∀ i, g.consistent_weighting (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ
  beta_le_complexity : g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function
  masking_complexity_bound : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  val_power_bound : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : saturation_set → uniform_ball w.D N
  T₀ : saturation_set → witt_vector_root_data
  T₁ : saturation_set → hp_decomp
  card_le_exp_t_2 : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T
  card_le_exp_t : (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T
  equiv_extension_preserves_injectivity : proper_analytic_action_data fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)
  proper_action_2 : ∀ γ, proper_analytic_action_data (U γ)
  measurable_inl_x : ∀ a, measurable_wrt (U (.inl a)) T₀
  measurable_on_inr : ∀ b, measurable_wrt (U (.inr b)) T₁
  h_galois_bound_2 : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ algebraic_closure_Q_in_C γ ∧ (Fintype.card w.D : ℝ) * Real.log (algebraic_closure_Q_in_C γ) ≤ sc.T
  galois_embedding : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
    w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (U γ))
  h_galois_bound_3 : (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace structured_data
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
  (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)

def V : Option (σ₀ ⊕ σ₁) → saturation_set → 𝓞 L := fun α => α.elim (w.twisted_module_map 1 signed_divisors.X) fun γ => w.twisted_module_map 1 (signed_divisors.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * signed_divisors.a i m μ

def parameter_conditions (lo hi : ℝ) : Prop :=
  ∀ m μ, (signed_divisors.a (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.a (some (.inr signed_divisors.j), signed_divisors.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end structured_data

def main_separation_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (N : ℕ) [NeZero N] (algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)
      (p : transcendental_witness L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      signed_divisors.parameter_conditions lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (signed_divisors.τ • u) = 0 → p.1.ι (signed_divisors.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : saturation_set → 𝓞 L), Loc V₀ → Loc V₀' →
      probability_x (fun o => V₀ o ≠ w.twisted_module_map 1 signed_divisors.X o + u * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ sc.τ / 4 →
      probability_x (fun o => V₀' o ≠ w.twisted_module_map 1 signed_divisors.X o + u' * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.good_reduction_element sc signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (signed_divisors.U γ)) x →
      w.good_reduction_element sc signed_divisors.a (fun α => α.elim V₀' fun γ => w.twisted_module_map 1 (signed_divisors.U γ)) x' →
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x')) ≤ g.β / sc.T

end additive_combinatorics_sieve.Field.field_galois_approximation
