module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
theorem derivation_sum_apply_ultrafilter_height_main_assembly {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem dual_derivations_linear_independent {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K)
    (dual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun E : Derivation ℚ K K => E (T j)) hg
  simp only [derivation_sum_apply_ultrafilter_height_main_assembly, Derivation.smul_apply, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Derivation.zero_apply] at h
  exact h

theorem structure_submodule_embedding_data.element_is_lie_closed (expansion : derivation_span_by_transcendence_basis) {𝒮 : setup_data} (X : structure_submodule_embedding_data 𝒮) : X.lie_closed X.D := by
  refine ⟨⟨X.vertical, dual_derivations_linear_independent X.T X.D X.dual⟩, fun a b => ?_⟩
  have h_matrix_identity_2 : derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_forall_b_y : ∀ x ∈ X.κ, ⁅X.D a, X.D b⁆ x = 0 := by
    intro x hx
    rw [Derivation.commutator_apply, X.vertical b x hx, X.vertical a x hx, map_zero, map_zero, sub_zero]
  rw [expansion X.K X.κ X.s X.T X.D X.basis h_matrix_identity_2 _ h_forall_b_y]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem dual_generated_span_implies_main_holds : dual_generated_span_implies_main := by
  intro dual_exists_theorem h_dual_intro generated expansion 𝒮
  refine ⟨fun y => ?_, fun X => structure_submodule_embedding_data.element_is_lie_closed expansion X⟩
  obtain ⟨κ, hκ⟩ := h_dual_intro 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 𝒮.tendsto
  obtain ⟨K, exponential_growth_bound_height_bound_thue_siegel, large_bound_formula, ι, κ', s, T, hmem, hfg, hbasis, hrange⟩ := generated 𝒮.𝔸.L κ y
  obtain ⟨D, h_dual_result_2, h_matrix_identity_2⟩ := dual_exists_theorem K κ' s T hbasis
  have h_set_eq_singleton : ((κ : Set 𝒮.𝔸.L) ∪ (y : Set 𝒮.𝔸.L)) = {x | 𝒮.𝔸.height_bound_algebraic_independence x} ∪ (y : Set 𝒮.𝔸.L) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hκ]
  refine ⟨{ K := K, field := exponential_growth_bound_height_bound_thue_siegel, charZero := large_bound_formula, ι := ι, κ := κ'
            mem_iff := fun x => (hmem x).trans (hκ _)
            surjective_cover := fun z hz => ?_
            fg := hfg, s := s, T := T, basis := hbasis, D := D, vertical := h_dual_result_2, dual := h_matrix_identity_2 }, ?_⟩
  · have hz' : z ∈ ι.fieldRange := by
      rw [hrange]
      exact Subfield.subset_closure (Or.inl ((hκ z).2 hz))
    exact RingHom.mem_fieldRange.1 hz'
  · show ι.fieldRange = _
    rw [hrange, h_set_eq_singleton]

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
