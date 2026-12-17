module
public import Proofs.swap_decomposition_lift
public import Proofs.pair_extension_independence
public import Proofs.entropy_configuration_bound
public import Proofs.step_function_eval

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

variable {c₂ cF : ℕ} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem swap_construction (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.bounded_family_condition reindexed_Q a) (hν : (Fintype.card ν : ℝ) ≤ r_val ^ 4 + 2)
    {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} (hX : uniform_random_variable fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (reindexed_Q y : ℝ) * sc.T ^ c ≤ reindexed_Q x) (τ : L ≃ₐ[ℚ] L) {scaled_power_matrix : ℝ} (h_key_result_3 : g.β ≤ scaled_power_matrix) (consistency_condition_masking : scaled_power_matrix ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (sieve_nonzero_cond : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ scaled_power_matrix * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ scaled_power_matrix * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ theta_automorphic_forms : structured_data w sc g c (ne_pair_subtype x y) Unit (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y),
      decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms := by
  exact pair_extension_independence.swap_construction K hc hc₂ hK hν hX hxy hQ τ h_key_result_3 consistency_condition_masking hint sieve_nonzero_cond heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {scaled_power_matrix : ℝ}
  {theta_automorphic_forms : structured_data w sc g c (ne_pair_subtype x y) Unit (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y)}

theorem swap_update_preserves_property (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition reindexed_Q a) (hX : uniform_random_variable fun o γ => X γ o)
    (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) {o : ℝ} (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a o) (X' : product_finite_type → vec_mod_q w.D (reindexed_Q x)) (hX' : uniform_random_variable X') :
    w.good_reduction_element sc theta_automorphic_forms.a (fun α => α.elim (w.twisted_module_map 1 X') fun γ => w.twisted_module_map 1 (theta_automorphic_forms.U γ))
      (Λ.def_height_bounds_and_constructions_3 (Function.update X x X')) := by
  exact entropy_swap_bounds.swap_update_preserves_property K hK hX h_weighted_bound_4 Λ X' hX'

open scoped Classical in
theorem entropy_bound_under_configuration_swap (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hK : K.bounded_family_condition reindexed_Q a) (hX : uniform_random_variable fun o γ => X γ o)
    (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.approximation_data_field_sieve_construction sc ν reindexed_Q a' o') :
    w.good_reduction_element sc (theta_automorphic_forms.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) theta_automorphic_forms.V (Λ'.def_height_bounds_and_constructions_3 X) := by
  exact entropy_swap_bounds.entropy_bound_under_configuration_swap K hK hX h_weighted_bound_4 ha' Λ'

theorem swap_none_sum_equals_a_x (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) :
    ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.a (none, τ')) = main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_weighted_bound_4
  simp [hA, decode_node, main_construction_data_additive_combinatorics_sieve.sum_local_weights]

theorem swap_some_sum_equals_a_y (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) :
    ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.a (some (.inr ()), τ')) = main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_weighted_bound_4
  simp [hA, decode_node, main_construction_data_additive_combinatorics_sieve.sum_local_weights]

theorem swap_remaining_sum (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) :
    ∑ γ : ne_pair_subtype x y, ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_weighted_bound_4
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

theorem gap_bound_from_condition (h : is_trivial_section (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_key_result_3 : g.β ≤ scaled_power_matrix)
    (consistency_condition_masking : scaled_power_matrix ≤ lo ∨ scaled_power_matrix = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ scaled_power_matrix * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ scaled_power_matrix * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact step_function_evaluation.gap_bound_from_condition h hT hlo h_key_result_3 consistency_condition_masking

theorem interval_bound_from_condition (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) (h : is_trivial_section (g := g) a x y τ lo hi) : theta_automorphic_forms.parameter_conditions lo hi := by
  exact step_function_evaluation.interval_bound_from_condition h_weighted_bound_4 h

theorem d1_upper_bound_by_hi (h_weighted_bound_4 : decomposition_data_prop x y hxy X a τ scaled_power_matrix theta_automorphic_forms) (h : is_trivial_section (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : theta_automorphic_forms.D₁ ≤ theta_automorphic_forms.scaled_power_matrix * hi := by
  exact step_function_evaluation.d1_upper_bound_by_hi h_weighted_bound_4 h hlo

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
