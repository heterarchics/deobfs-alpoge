module
public import Proofs.field_sieve_construction
public import Proofs.inner_product_bounds
public import Proofs.weighted_integral_cone
public import Proofs.independent_family_cones

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def sum_local_weights (sc : sieve_parameter_context) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, single_weight_integral_sum sc.n (a (γ, τ'))

def sum_local_weights_squared (sc : sieve_parameter_context) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, weighted_integral_sum_additive_combinatorics_sieve sc.n (a (γ, τ')) (a (γ, τ'))

structure compatible_family_truncated_gauge_approximation (sc : sieve_parameter_context) (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  valid_implies_well_formed : ∀ γ (X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)), proper_analytic_action_data X → is_nonpositive_on_special_set (part γ X)
  fix : ∀ γ (X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)), proper_analytic_action_data X → probabilistic_independence_bounds.stabilizer_of_coloring X (part γ X)
  h_main_bound_6 : ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), (∀ γ, proper_analytic_action_data (X γ)) →
    w.good_reduction_element sc a (fun γ => w.twisted_module_map 1 (X γ)) (span_of_finset_pairwise Finset.univ fun γ => part γ (X γ))
  approximation_error_bound_4 : ∀ γ (X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)), proper_analytic_action_data X → |fin_sum_inclusion (part γ X) (gamma_condition w.W X) - sum_local_weights sc a γ| ≤ o
  neg_le : ∀ γ (X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)), proper_analytic_action_data X → ∀ B : partition_block, p_adic_norm_formula (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -sum_local_weights sc a γ - o ≤ fin_sum_inclusion (part γ X) (B.neg_2 w.W)
  gram : ∀ γ (X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)), proper_analytic_action_data X → |p_adic_norm_formula (part γ X) ^ 2 - sum_local_weights_squared sc a γ| ≤ o
  norm_sq_of_G_eq_j_times_v : ∀ γ (X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)), proper_analytic_action_data X →
    p_adic_norm_formula (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

private theorem local_weight_zero_second_arg (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : weighted_integral_sum_additive_combinatorics_sieve n 0 b = 0 := by
  simp [weighted_integral_sum_additive_combinatorics_sieve]

private theorem local_weight_zero_first_arg (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : weighted_integral_sum_additive_combinatorics_sieve n b 0 = 0 := by
  simp [weighted_integral_sum_additive_combinatorics_sieve]

private theorem local_weight_zero_of_zero (n : ℕ) : single_weight_integral_sum n 0 = 0 := by
  simp [single_weight_integral_sum]

private theorem local_weight_binary_coincidence (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (h : ∀ m μ, b m μ = 0 ∨ b m μ = 1) :
    weighted_integral_sum_additive_combinatorics_sieve n b b = single_weight_integral_sum n b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve single_weight_integral_sum
  refine Finset.sum_congr rfl fun m _ => ?_
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases h m μ with h | h <;> simp [h]

private theorem gram_equals_sum_under_support (sc : sieve_parameter_context) {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (height_zero_one_bound_2 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) (γ : ν) : sum_local_weights_squared sc a γ = sum_local_weights sc a γ := by
  classical
  have hg : ∀ τ' τ'', weighted_integral_sum_additive_combinatorics_sieve sc.n (a (γ, τ')) (a (γ, τ'')) =
      if τ'' = β then (if τ' = β then single_weight_integral_sum sc.n (a (γ, β)) else 0) else 0 := by
    intro τ' τ''
    split_ifs with h h'
    · rw [h, h', local_weight_binary_coincidence _ _ (height_zero_one_bound_2 γ)]
    · rw [hβ γ τ' h', local_weight_zero_second_arg]
    · rw [hβ γ τ'' h, local_weight_zero_first_arg]
  unfold sum_local_weights_squared sum_local_weights
  simp_rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single β (fun b _ hb =>  by rw [hβ γ b hb, local_weight_zero_of_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

variable {w} {sc : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def compatible_family_truncated_gauge_approximation.scaled_y0 (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a o) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) : w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun γ => Λ.part γ (X γ)

theorem compatible_family_truncated_gauge_approximation.combine_satisfies_property (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a o) {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : ∀ γ, proper_analytic_action_data (X γ)) :
    w.good_reduction_element sc a (fun γ => w.twisted_module_map 1 (X γ)) (Λ.scaled_y0 X) :=
  Λ.h_main_bound_6 X hX

theorem compatible_family_truncated_gauge_approximation.gram_error_bound (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (height_zero_one_bound_2 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)}
    (hX : proper_analytic_action_data (fun t γ => X γ t)) :
    |p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 - ∑ γ, sum_local_weights sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := indep_pi_iff.mp hX
  have hx : ∀ γ, is_nonpositive_on_special_set (Λ.part γ (X γ)) ∧ probabilistic_independence_bounds.stabilizer_of_coloring (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.valid_implies_well_formed γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 = ∑ γ, p_adic_norm_formula (Λ.part γ (X γ)) ^ 2 :=
    (butterfly_exchange_law (h := w.tomasking_structure) hI hx hx).2.1
  have hg : ∀ γ, sum_local_weights_squared sc a γ = sum_local_weights sc a γ := gram_equals_sum_under_support sc β hβ height_zero_one_bound_2
  rw [hn, ← Finset.sum_sub_distrib]
  calc |∑ γ, (p_adic_norm_formula (Λ.part γ (X γ)) ^ 2 - sum_local_weights sc a γ)|
      ≤ ∑ γ, |p_adic_norm_formula (Λ.part γ (X γ)) ^ 2 - sum_local_weights sc a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ sum_over_gamma : ν, o := Finset.sum_le_sum fun γ _ => by rw [← hg γ]; exact Λ.gram γ (X γ) (hU γ)
    _ = Fintype.card ν * o := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (w)

structure uniform_bound_data (scale_params_3 : sieve_parameter_context) (σ : L ≃ₐ[ℚ] L) (κ : Type) (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  truncated_polynomial_derivative_eval : ∀ (α : κ) (N : ℕ) [NeZero N], scale_params_3.Y ^ scale_params_3.n * (β * scale_params_3.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ scale_params_3.T → w.field_sieve_data scale_params_3 σ N (ad_invariant_set α)

variable {w}

def uniform_bound_data.good_sequence_properties {scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ scale_params_3.Y ^ scale_params_3.n * (β * scale_params_3.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ scale_params_3.T

def uniform_bound_data.combine_2 {scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) (N : κ → ℕ) (hN : U.good_sequence_properties N) (X : ∀ α, saturation_set → uniform_ball w.D (N α)) : w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.truncated_polynomial_derivative_eval α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
