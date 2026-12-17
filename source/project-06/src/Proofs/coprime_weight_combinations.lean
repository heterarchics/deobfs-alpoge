import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)

namespace sum_stability_property

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem loc_zero_for_finite_type_family {τ : Type} (Z : τ → integer_valued_function) : twisted_all_steps_in_complement Z Z 0 := by
  simp [twisted_all_steps_in_complement, probabilistic_independence_bounds.probability_x]

theorem coprime_inl_component [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    compatible_weight_transfer (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (sum_elim_weight w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [submodule_x, Fintype.sum_sum_type, sum_elim_weight]

theorem coprime_inr_component [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    compatible_weight_transfer (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (sum_elim_weight w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [submodule_x, Fintype.sum_sum_type, sum_elim_weight]

theorem coprime_preserved_under_combination {A : masking_structure} (P : A.pair_type_of_A_F) (w : σ → 𝒜 → A.computable_with_exp_bound) (w' : σ' → 𝒜' → A.computable_with_exp_bound)
    (hw : matrix_nonsingularity_mod_p P w) (hw' : matrix_nonsingularity_mod_p P w') : matrix_nonsingularity_mod_p P (sum_elim_weight w w') := by
  unfold matrix_nonsingularity_mod_p matrix_submodule_retraction at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ))
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, sum_elim_weight]

end sum_stability_property

theorem main_result_62 : implication_chain_to_sieve_bilinear_intersection_axioms_4 := by
  intro embedding_exists_alias_2 approx_implies_alias A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP morphism_evaluation_at_points hZ' h
    h' ht
  have hF := sum_stability_property.coprime_preserved_under_combination P w w' h.1 h'.1
  have local_transfer : ∀ {τ : Type} [Fintype τ] (X : τ → integer_valued_function), transformed_process 1 X = X :=
    fun X => funext fun _ => probabilistic_independence_bounds.kernel_distance_bounds.action_one_id _
  have hl : S.approx_with_error_bound P (Sum.elim Z Z') (sum_elim_weight w w' ∘ Sum.inl) a y e p := by
    have := (approx_implies_alias S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 morphism_evaluation_at_points
      (by rw [local_transfer]; exact sum_stability_property.loc_zero_for_finite_type_family Z) (sum_stability_property.coprime_inl_component w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.approx_with_error_bound P (Sum.elim Z Z') (sum_elim_weight w w' ∘ Sum.inr) a' y' e' p := by
    have := (approx_implies_alias S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [local_transfer]; exact sum_stability_property.loc_zero_for_finite_type_family Z') (sum_stability_property.coprime_inr_component w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.approx_with_error_bound P (Sum.elim Z Z') (sum_elim_weight w w') (sum_elim_coeff a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((embedding_exists_alias_2 S P (sum_elim_weight w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.approx_with_error_bound P (Sum.elim Z Z') (sum_elim_weight w w') (sum_elim_coeff (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((embedding_exists_alias_2 S P (sum_elim_weight w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (approx_implies_alias S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : sum_elim_coeff a (0 : σ' × Fin n → ℝ≥0) + sum_elim_coeff 0 a' = sum_elim_coeff a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [sum_elim_coeff]
  rwa [hw] at hsum

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
