module
public import Proofs.empty_module_18

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.zmod_baer_module
open probabilistic_independence_bounds independent_family_measure
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ]
  [AddCommGroup Θ] {T : saturation_set → A}

theorem coset_indicator_probability (hT : proper_analytic_action_data T) (K : AddSubgroup A) (x : A) :
    probability_x (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have hc : (Finset.univ.filter (· - x ∈ K)).card = Nat.card K := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
    exact Finset.card_nbij' (· - x) (· + x) (fun a ha => by simpa using ha)
      (fun a ha => by simpa using ha) (fun a _ => by simp) (fun a _ => by simp)
  have hK : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [independent_family_measure.probability_of_preimage hT (· - x ∈ K), holomorphic_function.probability_x, hc, Fintype.card_eq_nat_card,
    ← K.card_mul_index, Nat.cast_mul, ← div_div, div_self hK]

omit [Fintype A] in
theorem index_meet_join_formula (K K' : AddSubgroup A) :
    (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_left : K ⊓ K' ≤ K), AddSubgroup.inf_relIndex_left,
    ← AddSubgroup.relIndex_mul_index (le_sup_right : K' ≤ K ⊔ K'),
    AddSubgroup.relIndex_sup_right]
  ring

theorem kernel_coprime_preservation (hT : proper_analytic_action_data T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ)
    (existence_of_differentiable_determinant_function : e.ker = f.ker ⊔ f'.ker) : conditionally_independent (f ∘ T) (f' ∘ T) (e ∘ T) := by
  have hle : f.ker ≤ e.ker := existence_of_differentiable_determinant_function ▸ le_sup_left
  have hle' : f'.ker ≤ e.ker := existence_of_differentiable_determinant_function ▸ le_sup_right
  refine ⟨hT.1.comp _, hT.1.comp _, hT.1.comp _, fun c z t => ?_⟩
  simp only [Function.comp_apply]
  by_cases h : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := h
    simp only [← AddMonoidHom.sub_mem_ker_iff, ← AddSubgroup.mem_inf, inf_eq_left.2 hle,
      inf_eq_left.2 hle', coset_indicator_probability hT, one_div_mul_one_div, ← Nat.cast_mul]
    rw [existence_of_differentiable_determinant_function, index_meet_join_formula]
  · rw [probability_of_false_event fun ω hω => h ⟨T ω, hω⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! kernel_nonzero
    obtain ⟨ω, rfl, rfl⟩ : ∃ ω, f (T ω) = c ∧ e (T ω) = t :=
      not_forall_not.1 fun h0 => kernel_nonzero.1 (probability_of_false_event h0)
    obtain ⟨ω', rfl, he⟩ : ∃ ω', f' (T ω') = z ∧ e (T ω') = e (T ω) :=
      not_forall_not.1 fun h0 => kernel_nonzero.2 (probability_of_false_event h0)
    obtain ⟨k, hk, k', hk', degree_le_x⟩ :=
      AddSubgroup.mem_sup.1 (existence_of_differentiable_determinant_function ▸ e.sub_mem_ker_iff.2 he : T ω' - T ω ∈ _)
    refine h ⟨T ω' - k', ?_, ?_, by rw [map_sub, hle' hk', sub_zero, he]⟩ <;>
      rw [← AddMonoidHom.sub_mem_ker_iff]
    · rwa [sub_right_comm, ← degree_le_x, add_sub_cancel_right]
    · simpa using hk'

end entropy_decomposition_determinant.module_map_teichmuller.zmod_baer_module
