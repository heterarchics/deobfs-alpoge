module
public import Proofs.conditional_independence
import Proofs.independence_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem integral_formula_field_independent_family_orthogonality {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n : ℕ} (hn : 1 ≤ n) :
    single_weight_integral_sum n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold single_weight_integral_sum
  refine Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem power_invariance_field_independent_family_orthogonality (g : Parameters) (iA : ℕ) (Q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    single_weight_integral_sum n (auxiliary_nonneg_function g iA Q) = single_weight_integral_sum 1 (auxiliary_nonneg_function g iA Q) := by
  have ha : ∀ m, m ≠ 0 → auxiliary_nonneg_function g iA Q m = 0 := fun m hm => by
    funext μ
    simp [auxiliary_nonneg_function, Parameters.interval_indicator_sum, hm]
  rw [integral_formula_field_independent_family_orthogonality ha hn, integral_formula_field_independent_family_orthogonality ha le_rfl]

private theorem indep_from_family {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, saturation_set → Γ α} (h : mutually_independent Z)
    {j k : σ} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, not_indep_x⟩ := h.exists_disjoint_pair
  have h' := (indep_of_disjoint_index_sets (not_indep_x j) (not_indep_x k) (hd hjk)).loc_action g⁻¹
  have e : ∀ {Θ : Type} (Y : saturation_set → Θ), loc_action g⁻¹ (loc_action g Y) = Y := fun Y => by
    simpa using independent_family_measure.rename_involutive g⁻¹ Y
  rwa [e, e] at h'

theorem lower_bound_field_independent_family_orthogonality {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.good_sequence_properties N) (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball w.D (N α)) (hL : proper_analytic_action_data (fun o α => AuxiliaryDataStructure α o)) (α : κ) :
    single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - (sc.T ^ 5)⁻¹ ≤ fin_sum_inclusion (K.U.combine_2 N hN AuxiliaryDataStructure) (gamma_condition w.W (AuxiliaryDataStructure α)) := by
  classical
  haveI : w.W.IsDense := Ext.is_dense_field_ext _
  obtain ⟨Λ, existence_special_eigenvector, -⟩ := K.good κ N id Function.injective_id hN
  have h_witt_cond : K.U.combine_2 N hN AuxiliaryDataStructure = Λ.scaled_y0 AuxiliaryDataStructure := (existence_special_eigenvector AuxiliaryDataStructure hL).symm
  have hU := indep_pi_iff.1 hL
  have hsum : ∑ γ, fin_sum_inclusion (gamma_condition w.W (AuxiliaryDataStructure α)) (Λ.part γ (AuxiliaryDataStructure γ)) ≤ fin_sum_inclusion (K.U.combine_2 N hN AuxiliaryDataStructure) (gamma_condition w.W (AuxiliaryDataStructure α)) := by
    rw [h_witt_cond, hermitian_trace_form_symmetric]
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum _ _ _
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ γ, γ ≠ α → fin_sum_inclusion (gamma_condition w.W (AuxiliaryDataStructure α)) (Λ.part γ (AuxiliaryDataStructure γ)) = 0 := by
    intro γ hγ
    rw [hermitian_trace_form_symmetric]
    exact (indep_conditional_expectation_orthogonality (indep_from_family hU.2 hγ) (Λ.fix γ (AuxiliaryDataStructure γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h => house_zero_eq_zero_house_function_and_theta_polynomials γ h) (by simp)] at hsum
  have hα := Λ.approximation_error_bound_4 α (AuxiliaryDataStructure α) (hU.1 α)
  have he : Function.extend id (fun β => auxiliary_nonneg_function g (K.iA β) (prime_power_exponent p)) 0 α = auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p) :=
    Function.injective_id.extend_apply _ _ α
  have hm : main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset id σ fun β => auxiliary_nonneg_function g (K.iA β) (prime_power_exponent p)) α =
      single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) := by
    unfold main_construction_data_additive_combinatorics_sieve.sum_local_weights
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, hτ, single_weight_integral_sum]) (by simp)]
    simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, if_pos rfl]
    rw [he]
    exact power_invariance_field_independent_family_orthogonality g (K.iA α) (prime_power_exponent p) sc.n_at_least_one
  rw [hm, hermitian_trace_form_symmetric] at hα
  linarith [(abs_le.1 hα).1]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality
