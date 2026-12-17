import Proofs.vanishing_order_bump_functions

noncomputable section

open Filter Set Module

namespace bounded_height_framework.height_bound_conjectures_2.Core.dimension_scaling_and_limsup

theorem dim_relation_from_injection_surjection {Y K : Type} [Fintype K] (B S : Set (Y → ℂ))
    (T X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ)) (hT : ∀ k, ∀ f ∈ B, T k f ∈ S) (hX : ∀ k, ∀ g ∈ S, X' k g ∈ B)
    (h_span_injective : ∀ f ∈ Submodule.span ℂ B, (∀ k, T k f = 0) → f = 0)
    (span_vanishing : ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ S) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0) :
    dim B = Fintype.card K * dim S := by
  classical
  unfold dim
  set bounded_quadratic_form_condition_main_reduction_assembly := Submodule.span ℂ B
  set triple_interaction_limit := Submodule.span ℂ S
  have hTs : ∀ k, ∀ f ∈ bounded_quadratic_form_condition_main_reduction_assembly, T k f ∈ triple_interaction_limit := by
    intro k f hf
    have hle : bounded_quadratic_form_condition_main_reduction_assembly.map (T k) ≤ triple_interaction_limit := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨g, hg, rfl⟩; exact hT k g hg)
    exact hle ⟨f, hf, rfl⟩
  have hXs : ∀ k, ∀ g ∈ triple_interaction_limit, X' k g ∈ bounded_quadratic_form_condition_main_reduction_assembly := by
    intro k g hg
    have hle : triple_interaction_limit.map (X' k) ≤ bounded_quadratic_form_condition_main_reduction_assembly := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hX k f hf)
    exact hle ⟨g, hg, rfl⟩
  let Φ : bounded_quadratic_form_condition_main_reduction_assembly →ₗ[ℂ] (K → triple_interaction_limit) := LinearMap.pi fun k => (T k).restrict (hTs k)
  let Ψ : (K → triple_interaction_limit) →ₗ[ℂ] bounded_quadratic_form_condition_main_reduction_assembly := ∑ k, ((X' k).restrict (hXs k)).comp (LinearMap.proj k)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    refine h_span_injective f f.2 fun k => ?_
    have := congrArg Subtype.val (congrFun hf k)
    simpa [Φ] using this
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    funext k
    apply Subtype.ext
    have h1 : ∑ k, X' k (g k) = 0 := by
      have := congrArg Subtype.val hg
      simpa [Ψ, Submodule.coe_sum] using this
    exact span_vanishing (fun k => g k) (fun k => (g k).2) h1 k
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k₀⟩⟩
  · have : Subsingleton bounded_quadratic_form_condition_main_reduction_assembly := hΦ.subsingleton
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero, zero_mul]
  by_cases hfin : Module.Finite ℂ triple_interaction_limit
  · have h_b_finite : Module.Finite ℂ bounded_quadratic_form_condition_main_reduction_assembly := FiniteDimensional.of_injective Φ hΦ
    have hpi : finrank ℂ (K → triple_interaction_limit) = Fintype.card K * finrank ℂ triple_interaction_limit := by
      rw [Module.finrank_pi_fintype]; simp
    apply le_antisymm
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΦ
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΨ
  · rw [Module.finrank_of_not_finite hfin, mul_zero]
    apply Module.finrank_of_not_finite
    intro hB
    apply hfin
    let ι : triple_interaction_limit →ₗ[ℂ] bounded_quadratic_form_condition_main_reduction_assembly := (X' k₀).restrict (hXs k₀)
    have hι : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      apply Subtype.ext
      have hg' : X' k₀ g = 0 := by simpa [ι] using congrArg Subtype.val hg
      have hmem : ∀ k, (Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k ∈ triple_interaction_limit := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk]
      have hsum : ∑ k, X' k ((Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k) = 0 := by
        rw [Finset.sum_eq_single k₀]
        · simpa using hg'
        · intro k _ hk; simp [hk]
        · simp
      simpa using span_vanishing _ hmem hsum k₀
    exact FiniteDimensional.of_injective ι hι

private lemma limsup_mul_const_x {c : ℝ} (hc : 0 ≤ c) (u : ℝ → ℝ) :
    limsup (fun s => c * u s) atTop = c * limsup u atTop := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rw [Filter.limsup_eq, Filter.limsup_eq, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
  congr 1
  ext a
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · intro h
    filter_upwards [h] with s hs
    rw [smul_eq_mul]
    rw [le_inv_mul_iff₀ hc]
    exact hs
  · intro h
    filter_upwards [h] with s hs
    rw [smul_eq_mul, le_inv_mul_iff₀ hc] at hs
    exact hs

theorem dimension_scaling_under_perturbation {X : Type} [TopologicalSpace X] {n : ℕ} (V V₀ : structure_with_polynomial_data X n) (r : ℕ)
    (φ : X → ℝ) (h : ∀ s ε : ℝ, dim (V.adjoin_element_reduction_mod_p (s • (φ + ε • V.α))) = r * dim (V₀.adjoin_element_reduction_mod_p (s • (φ + ε • V₀.α)))) :
    V.atom_2 φ = r * V₀.atom_2 φ := by
  unfold structure_with_polynomial_data.atom_2
  rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg r)]
  congr 1
  funext ε
  rw [← limsup_mul_const_x (Nat.cast_nonneg r)]
  congr 1
  funext s
  rw [h s ε]
  push_cast
  ring

end bounded_height_framework.height_bound_conjectures_2.Core.dimension_scaling_and_limsup
