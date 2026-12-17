module
public import Proofs.swap_decomposition_weight_lift
public import Proofs.pair_extension_independence
public import Proofs.entropy_configuration_update
public import Proofs.step_function_eval

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

variable {c₂ cF : ℕ} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem swap_construction (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.bounded_family_condition algebraic_closure_Q_in_C a) (hν : (Fintype.card ν : ℝ) ≤ r_val ^ 4 + 2)
    {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (algebraic_closure_Q_in_C y : ℝ) * sc.T ^ c ≤ algebraic_closure_Q_in_C x) (τ : L ≃ₐ[ℚ] L) {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (h_key_result_3 : g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (consistency_condition_masking : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (sieve_nonzero_cond : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y),
      decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors := by
  exact pair_extension_independence.swap_construction K hc hc₂ hK hν hX hxy hQ τ h_key_result_3 consistency_condition_masking hint sieve_nonzero_cond heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ}
  {signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y)}

theorem swap_update_preserves_property (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition algebraic_closure_Q_in_C a) (hX : proper_analytic_action_data fun o γ => X γ o)
    (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) {o : ℝ} (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a o) (X' : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C x)) (hX' : proper_analytic_action_data X') :
    w.good_reduction_element sc signed_divisors.a (fun α => α.elim (w.twisted_module_map 1 X') fun γ => w.twisted_module_map 1 (signed_divisors.U γ))
      (Λ.scaled_y0 (Function.update X x X')) := by
  exact entropy_swap_bounds.swap_update_preserves_property K hK hX h_weighted_bound_5 Λ X' hX'

open scoped Classical in
theorem entropy_bound_under_configuration_swap (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition algebraic_closure_Q_in_C a) (hX : proper_analytic_action_data fun o γ => X γ o)
    (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a' o') :
    w.good_reduction_element sc (signed_divisors.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) signed_divisors.V (Λ'.scaled_y0 X) := by
  exact entropy_swap_bounds.entropy_bound_under_configuration_swap K hK hX h_weighted_bound_5 ha' Λ'

theorem swap_none_sum_equals_a_x (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) :
    ∑ τ', single_weight_integral_sum sc.n (signed_divisors.a (none, τ')) = main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_weighted_bound_5
  simp [hA, decode_node, main_construction_data_additive_combinatorics_sieve.sum_local_weights]

theorem swap_some_sum_equals_a_y (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) :
    ∑ τ', single_weight_integral_sum sc.n (signed_divisors.a (some (.inr ()), τ')) = main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_weighted_bound_5
  simp [hA, decode_node, main_construction_data_additive_combinatorics_sieve.sum_local_weights]

theorem swap_remaining_sum (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) :
    ∑ γ : composite_structure x y, ∑ τ', single_weight_integral_sum sc.n (signed_divisors.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_weighted_bound_5
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ => γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hA, decode_node, main_construction_data_additive_combinatorics_sieve.sum_local_weights]
  · infer_instance

variable {lo hi : ℝ}

theorem ordering_from_gap_condition (h : is_trivial_section (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := by
  obtain ⟨A, B, hA, hB, -, -, hM⟩ := h
  intro m μ
  rw [hA, hB]
  simp only [CoefficientData.iterative_join]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, hle, -, -⟩ := hM i
    by_cases h1 : m < (B τ).f i
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle), hφ]
    · rw [if_neg h1]; exact bot_le
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, -, hle', -⟩ := hM i
    by_cases h1 : m + 1 < (A τ).f i
    · rw [if_pos h1, if_pos (by omega), hφ]
    · rw [if_neg h1]; exact bot_le

theorem equality_away_from_tau (h : is_trivial_section (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

theorem gap_bound_from_condition (h : is_trivial_section (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_key_result_3 : g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function)
    (consistency_condition_masking : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ lo ∨ matrix_entrywise_analytic_analytic_matrix_implicit_function = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact step_function_evaluation.gap_bound_from_condition h hT hlo h_key_result_3 consistency_condition_masking

theorem interval_bound_from_condition (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) (h : is_trivial_section (g := g) a x y τ lo hi) : signed_divisors.parameter_conditions lo hi := by
  exact step_function_evaluation.interval_bound_from_condition h_weighted_bound_5 h

theorem d1_upper_bound_by_hi (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) (h : is_trivial_section (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : signed_divisors.D₁ ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * hi := by
  exact step_function_evaluation.d1_upper_bound_by_hi h_weighted_bound_5 h hlo

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
