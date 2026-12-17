module
public import Proofs.power_basis_height_bound

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

namespace norm_structure_quotient_norm_decomposition

private lemma norm_zero_at_zero (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma norm_neg_eq_pos (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  have h := N.smul w (-1) s
  rwa [neg_one_smul, ← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one,
    one_mul] at h

private lemma norm_nonneg_norm_axioms_number_field_3 (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, norm_zero_at_zero, norm_neg_eq_pos] at h
  linarith

end norm_structure_quotient_norm_decomposition

open norm_structure_quotient_norm_decomposition

private noncomputable def quotient_norm_def (N : norm_structure_quotient_norm_decomposition K E) (f : E) (w : InfinitePlace K)
    (x : E ⧸ Submodule.span K {f}) : ℝ :=
  sInf (N.toFun w '' {s | (Submodule.span K {f}).mkQ s = x})

variable (N : norm_structure_quotient_norm_decomposition K E) (f : E) (w : InfinitePlace K)

private lemma quotient_norm_preimage_nonempty (x : E ⧸ Submodule.span K {f}) :
    (N.toFun w '' {s | (Submodule.span K {f}).mkQ s = x}).Nonempty := by
  obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ x
  exact ⟨_, s, hs, rfl⟩

private lemma quotient_norm_le_representative {x : E ⧸ Submodule.span K {f}} {s : E}
    (hs : (Submodule.span K {f}).mkQ s = x) : quotient_norm_def N f w x ≤ N.toFun w s :=
  csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact norm_nonneg_norm_axioms_number_field_3 N w t⟩ ⟨s, hs, rfl⟩

private lemma quotient_norm_scaled_lower_bound {x : E ⧸ Submodule.span K {f}} {y c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, (Submodule.span K {f}).mkQ s = x → y ≤ c * N.toFun w s) :
    y ≤ c * quotient_norm_def N f w x := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ x
    simpa using h s hs
  · rw [← div_le_iff₀' hc]
    refine le_csInf (quotient_norm_preimage_nonempty N f w x) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [div_le_iff₀' hc]
    exact h s hs

private lemma quotient_norm_lower_bound {x : E ⧸ Submodule.span K {f}} {y : ℝ}
    (h : ∀ s, (Submodule.span K {f}).mkQ s = x → y ≤ N.toFun w s) :
    y ≤ quotient_norm_def N f w x := by
  simpa using quotient_norm_scaled_lower_bound N f w zero_le_one (c := 1) (by simpa using h)

private lemma quotient_norm_smul_le (a : K) (x : E ⧸ Submodule.span K {f}) :
    quotient_norm_def N f w (a • x) ≤ w a * quotient_norm_def N f w x :=
  quotient_norm_scaled_lower_bound N f w (apply_nonneg w a) fun s hs => by
    rw [← N.smul]
    exact quotient_norm_le_representative N f w (by rw [map_smul, hs])

private noncomputable def quotient_norm_instance : norm_structure_quotient_norm_decomposition K (E ⧸ Submodule.span K {f}) where
  toFun := quotient_norm_def N f
  add_le w x y := by
    rw [← sub_le_iff_le_add]
    refine quotient_norm_lower_bound N f w fun s hs => ?_
    rw [sub_le_comm]
    refine quotient_norm_lower_bound N f w fun t ht => ?_
    rw [sub_le_iff_le_add']
    exact (quotient_norm_le_representative N f w (by rw [map_add, hs, ht])).trans (N.add_le w s t)
  smul w a x := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, map_zero, zero_mul]
      exact le_antisymm ((quotient_norm_le_representative N f w (map_zero _)).trans_eq (norm_zero_at_zero N w))
        (quotient_norm_lower_bound N f w fun s _ => norm_nonneg_norm_axioms_number_field_3 N w s)
    refine le_antisymm (quotient_norm_smul_le N f w a x) ?_
    have h := quotient_norm_smul_le N f w a⁻¹ (a • x)
    rwa [inv_smul_smul₀ ha, map_inv₀, le_inv_mul_iff₀ (w.pos_iff.mpr ha)] at h
  bounded g w := by
    obtain ⟨B, hB⟩ := N.bounded (g ∘ₗ (Submodule.span K {f}).mkQ) w
    refine ⟨max B 0, fun x => quotient_norm_scaled_lower_bound N f w (le_max_right _ _) ?_⟩
    rintro s rfl
    exact (hB s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg_norm_axioms_number_field_3 N w s))

theorem quotient_norm_decomposition_main : quotient_norm_decomposition_2 := by
  intro K _ _ E _ _ N f
  refine ⟨quotient_norm_instance N f, fun w s => quotient_norm_le_representative N f w rfl, fun w s => ?_⟩
  change ∃ t : K, _ ≤ 2 * quotient_norm_def N f w _
  rcases (quotient_norm_lower_bound N f w fun t _ => norm_nonneg_norm_axioms_number_field_3 N w t).eq_or_lt with h | h
  · have hs : s ∈ Submodule.span K {f} := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      by_contra hx
      obtain ⟨g, hg⟩ : ∃ g : Module.Dual K (E ⧸ Submodule.span K {f}),
          g ((Submodule.span K {f}).mkQ s) ≠ 0 := by
        by_contra! H
        exact hx ((Module.forall_dual_apply_eq_zero_iff K _).mp H)
      obtain ⟨C, hC⟩ := (quotient_norm_instance N f).bounded g w
      have hle : w (g ((Submodule.span K {f}).mkQ s)) ≤ C * quotient_norm_def N f w _ := hC _
      rw [← h, mul_zero] at hle
      exact (w.pos_iff.mpr hg).not_ge hle
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
    refine ⟨t, ?_⟩
    rw [sub_self, norm_zero_at_zero, ← h, mul_zero]
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (quotient_norm_preimage_nonempty N f w _) (by linarith : quotient_norm_def N f w
        ((Submodule.span K {f}).mkQ s) < 2 * quotient_norm_def N f w _)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hs₀.symm)
    exact ⟨t, by rw [ht, sub_sub_cancel]; exact hlt.le⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
