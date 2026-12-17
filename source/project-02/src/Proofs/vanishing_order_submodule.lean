import Proofs.vanishing_order_bump_functions

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def weighted_growth_submodule (U : structure_with_polynomial_data X n) (φ : X → ℝ) : Submodule ℂ (X → ℂ) where
  carrier := U.bounded_function_subalgebra φ
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, rational_in_zmultiples_implies_zero, C, hC⟩ ⟨hg, hg0, D, hD⟩
    refine ⟨fun O σ h => (hf O σ h).add (hg O σ h), fun y hy => by simp [rational_in_zmultiples_implies_zero y hy, hg0 y hy],
      2 * C + 2 * D, fun y hy => ?_⟩
    have h1 := hC y hy
    have h2 := hD y hy
    have h3 : ‖f y + g y‖ ^ 2 ≤ 2 * ‖f y‖ ^ 2 + 2 * ‖g y‖ ^ 2 := by
      nlinarith [norm_add_le (f y) (g y), norm_nonneg (f y + g y), sq_nonneg (‖f y‖ - ‖g y‖)]
    simp only [Pi.add_apply]
    nlinarith
  smul_mem' := by
    rintro a f ⟨hf, rational_in_zmultiples_implies_zero, C, hC⟩
    refine ⟨fun O σ h => (hf O σ h).const_smul a, fun y hy => by simp [rational_in_zmultiples_implies_zero y hy], ‖a‖ ^ 2 * C,
      fun y hy => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC y hy) (sq_nonneg _)

private def vanishing_order_submodule_analytic_approximation_and_vanishing (U : structure_with_polynomial_data X n) (φ : X → ℝ) (x : X) (μ : ℕ) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | f ∈ U.bounded_function_subalgebra φ ∧ U.integral_element_at_point f x μ}
  zero_mem' := ⟨(weighted_growth_submodule U φ).zero_mem, 0, Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨(weighted_growth_submodule U φ).add_mem hf hg, C + D, (hC.and hD).mono fun z hz => ?_⟩
    calc ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
      _ ≤ C * ‖U.p z - U.p x‖ ^ μ + D * ‖U.p z - U.p x‖ ^ μ := add_le_add hz.1 hz.2
      _ = (C + D) * ‖U.p z - U.p x‖ ^ μ := by ring
  smul_mem' := by
    rintro a f ⟨hf, C, hC⟩
    refine ⟨(weighted_growth_submodule U φ).smul_mem a hf, ‖a‖ * C, hC.mono fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg a)

theorem fiber_card_bound_and_zero_set_decomposition_statement : core_two_hypotheses_to_conclusion := by
  intro f_is_additive taylor n c μ X _ U hU hsep x hx
  have hα : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := (f_is_additive.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.1
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((c : ℝ) • U.α) := by
    unfold structure_with_polynomial_data.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation
    exact Submodule.smul_mem _ (c : ℝ) (Submodule.subset_span hα)
  have hfin : Module.Finite ℂ (Submodule.span ℂ (U.bounded_function_subalgebra ((c : ℝ) • U.α))) :=
    ((f_is_additive.chart_growth_finiteness n X U hU).2 _ h_cong_lift).2.1
  refine ⟨fun ξ => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := (taylor n μ X U hU x hx).2.2 (weighted_growth_submodule U ((c : ℝ) • U.α)) fun f hf => hf.1
    set S := U.lift_to_extended_index c x μ ∩ U.fiber_of_p ξ
    rcases S.finite_or_infinite with hS | hS
    swap
    · simp [hS.ncard]
    have : Fintype S := hS.fintype
    choose f hf using fun s : S => hsep s.1 s.2.1.1
    let F : S → weighted_growth_submodule U ((c : ℝ) • U.α) := fun s => ⟨f s, (hf s).1⟩
    have hinj : Function.Injective (l ∘ₗ Fintype.linearCombination ℂ F) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      funext t
      have h := t.2.1.2 _ (Fintype.linearCombination ℂ F a).2 (hl _ ha)
      simp only [Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F] at h
      rw [Finset.sum_eq_single t] at h
      · simpa [(hf t).2.1] using h
      · intro s _ hst
        have hp : U.p t = U.p s := by
          rw [mem_singleton_iff.mp t.2.2.2, mem_singleton_iff.mp s.2.2.2]
        rw [(hf s).2.2 t ⟨t.2.2.1, hp⟩ fun h => hst (Subtype.ext h).symm, mul_zero]
      · simp
    calc S.ncard = Fintype.card S := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      _ = Module.finrank ℂ (S → ℂ) := (Module.finrank_pi ℂ).symm
      _ ≤ Module.finrank ℂ (Fin ((μ + n - 1).choose n) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      _ = (μ + n - 1).choose n := by simp
  · have : Module.Finite ℂ (vanishing_order_submodule_analytic_approximation_and_vanishing U ((c : ℝ) • U.α) x μ) :=
      Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (U.bounded_function_subalgebra ((c : ℝ) • U.α)))
        fun f hf => Submodule.subset_span hf.1
    obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := ℂ) (M := vanishing_order_submodule_analytic_approximation_and_vanishing U ((c : ℝ) • U.α) x μ)
    refine ⟨r, fun i => g i, fun i => (g i).2, ?_⟩
    ext z
    refine ⟨fun hz => ⟨hz.1, fun i => hz.2 _ (g i).2.1 (g i).2.2⟩, fun hz => ⟨hz.1, fun f hf frame_derivative_formula => ?_⟩⟩
    let ev : vanishing_order_submodule_analytic_approximation_and_vanishing U ((c : ℝ) • U.α) x μ →ₗ[ℂ] ℂ := (LinearMap.proj z).comp (Submodule.subtype _)
    have hle : Submodule.span ℂ (range g) ≤ LinearMap.ker ev :=
      Submodule.span_le.mpr (range_subset_iff.mpr fun i => hz.2 i)
    have hmem : (⟨f, hf, frame_derivative_formula⟩ : vanishing_order_submodule_analytic_approximation_and_vanishing U ((c : ℝ) • U.α) x μ) ∈ Submodule.span ℂ (range g) :=
      hg ▸ Submodule.mem_top
    exact hle hmem

end bounded_height_framework.height_bound_conjectures_2.Core
