module
public import Proofs.galois_field_decomposition
public import Proofs.galois_valuation_product
public import Proofs.field_element_sum_def
public import Proofs.sieve_density_frobenius
public import Proofs.basis_repr_zmod_quotient
public import Proofs.unbounded_heights_field
public import Proofs.disjoint_support_weighted_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

def main_approximation_property_field_galois_approximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g → ∀ (scaled_ker_projection : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → CoefficientData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).morphism_structure (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.field_sieve_data sc scaled_ker_projection (q α) (S α).iterative_join) (R D ε : ℝ), w.multi_sieve_quality J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (transcendental_witness L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : transcendental_witness L → 𝓞 L) (𝔫 : transcendental_witness L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → transcendental_witness L → ℝ) (minkowski_construction : transcendental_witness L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ minkowski_construction p) →
      (∀ p, 0 ≤ minkowski_construction p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (theta_value : σ → Type) [∀ α, Fintype (theta_value α)] [∀ α, Nonempty (theta_value α)] [∀ α, DecidableEq (theta_value α)],
      (∀ α, Real.log (Fintype.card (theta_value α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, saturation_set → uniform_ball w.D (q k.1)) (Rx : ∀ k : σ × Fin N, saturation_set → theta_value k.1),
      proper_analytic_action_data (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.geometric_data, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • gamma_condition w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.twisted_module_map scaled_ker_projection (X k) o), quotient_by_omega (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.supported_by_K_only * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.corrected_integral_def ν y ≤ N * (D - ∑ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α, ((S α).power_param (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.supported_by_K_only * ε * minkowski_construction p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def local_uniqueness_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (p : transcendental_witness L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → CoefficientData g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (X : saturation_set → uniform_ball w.D N) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp),
      (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T → (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T →
      proper_analytic_action_data (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (U : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)),
      (∀ γ, proper_analytic_action_data (U γ)) → (∀ a, measurable_wrt (U (.inl a)) T₀) → (∀ b, measurable_wrt (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ algebraic_closure_Q_in_C γ ∧ (Fintype.card w.D : ℝ) * Real.log (algebraic_closure_Q_in_C γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
        w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (U γ))) →
      (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : saturation_set → 𝓞 L), Loc V₀ → Loc V₀' →
      probability_x (fun o => V₀ o ≠ w.twisted_module_map 1 X o + u * w.twisted_module_map 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      probability_x (fun o => V₀' o ≠ w.twisted_module_map 1 X o + u' * w.twisted_module_map 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.good_reduction_element sc (fun i => (S i).iterative_join) (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (U γ)) x →
      w.good_reduction_element sc (fun i => (S i).iterative_join) (fun α => α.elim V₀' fun γ => w.twisted_module_map 1 (U γ)) x' →
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ≤ g.β / sc.T

def auxiliary_construction_property_field_galois_approximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA commuting_subalgebra_def : κ → ℕ), (∀ α, iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K) →
    ∀ (S : κ → CoefficientData g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α), proper_analytic_action_data (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (transcendental_witness L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.supported_by_K_only < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((commuting_subalgebra_def α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → transcendental_witness L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (tiling_type : Type) (_ : Fintype tiling_type) (_ : DecidableEq tiling_type) (Z : saturation_set → tiling_type) (pure_shimura_bounds_composite_structure : w.W.M.F),
      proper_analytic_action_data (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ is_nonpositive_on_special_set pure_shimura_bounds_composite_structure ∧ stabilizer_of_coloring Z pure_shimura_bounds_composite_structure ∧ p_adic_norm_formula pure_shimura_bounds_composite_structure ≤ sc.T ^ 4 ∧
      w.approximation_sequence pure_shimura_bounds_composite_structure (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((w.product_over_indexed_galois_families J X ⊞₂ pure_shimura_bounds_composite_structure) ⊞₂ gamma_condition w.W (fun o α => V α o))
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W (fun α o => (p.1.ι (w.twisted_module_map 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def main_theorem_statement_additive_combinatorics_sieve (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  unbounded_heights_exist L → uniform_nonempty_property L → galois_field_decomposition_property L → main_approximation_property_field_galois_approximation L → local_uniqueness_property L → auxiliary_construction_property_field_galois_approximation L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → sieve_inequality_with_initial_segment (arith_frob_density L) (totally_split_primes_set L) δ

end additive_combinatorics_sieve.Field.field_galois_approximation
