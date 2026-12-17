module
public import Proofs.local_weight_approximation
public import Proofs.foldr_filter_sum_bounds
public import Proofs.quotient_seminorm_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem main_inequality_field {sc : sieve_parameter_context} {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) (hc : w.supported_by_K_only ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data X) :
    is_nonpositive_on_special_set (w.truncated_sum_operator restrict_theta_to_j J γ X) := by
  have hC := w.tomasking_structure.toExt.norm_add_nonneg_smul
  have h0 : is_nonpositive_on_special_set (0 : w.W.M.F) := fun p _ => by simp
  have key : ∀ l : List w.W.M.F, (∀ x ∈ l, is_nonpositive_on_special_set x) → is_nonpositive_on_special_set (l.foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons y l ih =>
      intro hl
      simp only [List.foldr_cons]
      exact hC.2.1 _ _ (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator span_of_finset_pairwise
  refine key _ fun x hx => ?_
  obtain ⟨τ', -, rfl⟩ := List.mem_map.1 hx
  split
  next h => exact (J ⟨(γ, τ'), h⟩).valid_implies_well_formed X hX
  next => exact h0

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift
