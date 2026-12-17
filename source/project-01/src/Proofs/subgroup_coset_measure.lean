module
public import Proofs.empty_module_30

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.zmod_baer_module
open probabilistic_independence_bounds
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : product_finite_type → A}

theorem coset_measure_equals_inverse_index (hT : proper_analytic_action_data T) (K : AddSubgroup A) (x : A) : probability_x (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have bool_generator := hT.comp (surj_hom_preserves_independence (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← bool_generator.2 (QuotientAddGroup.mk' K x)]
  exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem subgroup_index_modular_law (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem kernel_composition_property (hT : proper_analytic_action_data T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (existence_of_differentiable_determinant_function : e.ker = f.ker ⊔ f'.ker) :
    conditionally_independent (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have jacobian_det_quotient_formula_quotient_eval_jacobian_determinant : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (existence_of_differentiable_determinant_function ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have ceil_bound : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (existence_of_differentiable_determinant_function ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : probability_x (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← coset_measure_equals_inverse_index hT _ x]
      refine independent_family_measure.prob_congr_modular_update_probability_2 fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (jacobian_det_quotient_formula_quotient_eval_jacobian_determinant h)
    have h₂ : probability_x (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← coset_measure_equals_inverse_index hT _ x, ← existence_of_differentiable_determinant_function]
      exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => e.sub_mem_ker_iff.symm
    have h₃ : probability_x (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← coset_measure_equals_inverse_index hT _ x]
      exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => (and_iff_left_of_imp jacobian_det_quotient_formula_quotient_eval_jacobian_determinant).trans f.sub_mem_ker_iff.symm
    have h₄ : probability_x (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← coset_measure_equals_inverse_index hT _ x]
      exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => (and_iff_left_of_imp ceil_bound).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      subgroup_index_modular_law]
  ·
    rw [independent_family_measure.measure_of_false fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (independent_family_measure.measure_of_false h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (independent_family_measure.measure_of_false h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (existence_of_differentiable_determinant_function ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (jacobian_det_quotient_formula_quotient_eval_jacobian_determinant hf).trans ht⟩

end entropy_decomposition_determinant.module_map_teichmuller.zmod_baer_module
