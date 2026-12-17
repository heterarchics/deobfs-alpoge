import Proofs.discriminant_height_main

noncomputable section

open Set

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation)

private lemma cover_has_partition_of_unity {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma chart_inverse_continuous_on {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n)
    (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => squared_norm_sum_main_multivariable_approximation (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma determinant_continuous_on {X ι : Type} [TopologicalSpace X] [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (le_sq_bound s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

theorem main_hypothesis_bundle_weight_bound : main_theorem_hypotheses_implies_weight_bound := by
  intro f_is_additive common comb finite norm_bound_term h_limit_var limit n d N c X _ U y κ T σ a hU hy hA
  refine ⟨⟨c, hA.free⟩, finite n d N c X U y κ T σ a hU hy hA, norm_bound_term n d N c X U y κ T σ a hU hy hA,
    ⟨c * (n + 2), fun v k r s hk hs => ?_⟩⟩
  obtain ⟨C, hC⟩ := h_limit_var n d N c X U y κ T σ a hU hy hA v k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have lintegral_tsum_ite_eq_change_of_vars := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  have dense : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} :=
    (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X id 1 (cover_has_partition_of_unity U)
  have quotient_property : U.HasGoodLimit fun x => U.weighted_sum_of_generators y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x := by
    have h₁ := (comb n d N c X U y κ T σ a hU hy hA v).1
    have h₂ := (comb n d N c X U y κ T σ a hU hy hA (1, 0, 0)).1
    have e : (fun x => U.weighted_sum_of_generators y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) =
        U.weighted_sum_of_generators y κ v + ((c * (n + 2) : ℕ) : ℝ) • U.weighted_sum_of_generators y κ (1, 0, 0) := by
      funext x
      simp [structure_with_polynomial_data.weighted_sum_of_generators]
    rw [e]
    exact Submodule.add_mem _ h₁ (Submodule.smul_mem _ _ h₂)
  have cont : ContinuousOn (fun x => le_sq_bound s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    ((determinant_continuous_on fun i => lintegral_tsum_ite_eq_change_of_vars.2.2.2.2.2.1 _ (hs i).1).rpow_const fun _ _ => Or.inr (by positivity)).mul
      ((continuousOn_const.mul (chart_inverse_continuous_on U lintegral_tsum_ite_eq_change_of_vars.1)).rexp)
  exact limit n X U _ _ _ C hU.1 quotient_property cont (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀ ⟨hx₀, dense hx₀⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
