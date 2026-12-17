import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma span_support_preservation {W : structure_with_polynomial_data X n} {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.holomorphic_on_chart f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.holomorphic_on_chart f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

private lemma power_shift_module_membership {W : structure_with_polynomial_data X n} {φ β ψ : X → ℝ} {h f : X → ℂ} (k : ℕ)
    (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.cauchy_bounded_distance β) (hf : f ∈ W.adjoin_element_reduction_mod_p φ) :
    (fun x => h x ^ k) * f ∈ W.adjoin_element_reduction_mod_p ψ := by
  obtain ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, hC⟩ := hh
  obtain ⟨h_factor, h_dual_pair, h_denom⟩ := hf
  refine ⟨fun O σ hσ => ?_, fun x hx => by simp [h_dual_pair x hx], ?_⟩
  · exact ((non_splitting_chain O σ hσ).pow k).mul (h_factor O σ hσ)
  set C₀ := max C 0
  have key : ∀ x ∈ W.Ω, ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ≤
      ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
    intro x hx
    have hb : ‖h x‖ ^ 2 ≤ C₀ * Real.exp (β x) :=
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    simp only [Pi.mul_apply, hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have house_pow_le_pow_house : (‖h x‖ ^ 2) ^ k ≤ (C₀ * Real.exp (β x)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
    calc ‖h x ^ k * f x‖ ^ 2 * Real.exp (-(φ x + k * β x))
        = (‖h x‖ ^ 2) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ (C₀ * Real.exp (β x)) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) :=
          mul_le_mul_of_nonneg_right house_pow_le_pow_house (by positivity)
      _ = C₀ ^ k * (‖f x‖ ^ 2 * (Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k)) := by ring
      _ = C₀ ^ k * (‖f x‖ ^ 2 * Real.exp (-φ x)) := by rw [e1]
  calc W.top_val (fun x => ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)))
      ≤ W.top_val (fun x => ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))) := by
        refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
    _ = ENNReal.ofReal (C₀ ^ k) * W.top_val (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
        simp only [structure_with_polynomial_data.top_val, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_denom

private lemma dimension_inequality_via_shift (lintegral_tsum_ite_eq_change_of_vars : covering_basic_properties) {W : structure_with_polynomial_data X n} (hW : W.valid_branch_chart) {φ β ψ : X → ℝ}
    {h : X → ℂ} (k : ℕ) (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.cauchy_bounded_distance β)
    (h_second_component_14 : W.Ω ⊆ closure {x ∈ W.Ω | h x ≠ 0}) (hfin : Module.Finite ℂ (Submodule.span ℂ (W.adjoin_element_reduction_mod_p ψ))) :
    dim (W.adjoin_element_reduction_mod_p φ) ≤ dim (W.adjoin_element_reduction_mod_p ψ) := by
  have f_is_additive := lintegral_tsum_ite_eq_change_of_vars n X W hW
  set M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ (fun x => h x ^ k)
  have height_invariance_under_field_embedding : (Submodule.span ℂ (W.adjoin_element_reduction_mod_p φ)).map M ≤ Submodule.span ℂ (W.adjoin_element_reduction_mod_p ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact power_shift_module_membership k hψ hh hf
  let L : Submodule.span ℂ (W.adjoin_element_reduction_mod_p φ) →ₗ[ℂ] Submodule.span ℂ (W.adjoin_element_reduction_mod_p ψ) :=
    (M.comp (Submodule.span ℂ (W.adjoin_element_reduction_mod_p φ)).subtype).codRestrict _ fun f => height_invariance_under_field_embedding (Submodule.mem_map_of_mem f.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ spectral_diophantine_witness
    have hMf : ∀ x, h x ^ k * f x = 0 := fun x => congrFun (congrArg Subtype.val spectral_diophantine_witness) x
    obtain ⟨h_factor, h_dual_pair⟩ := span_support_preservation (fun g hg => ⟨hg.1, hg.2.1⟩) hf
    have hcont := f_is_additive.2.2.2.2.2.1 f h_factor
    have heq : EqOn f 0 W.Ω := by
      refine EqOn.of_subset_closure (s := {x ∈ W.Ω | h x ≠ 0}) ?_ hcont continuousOn_const
        (fun x hx => hx.1) h_second_component_14
      intro x hx
      simpa [hx.2] using hMf x
    ext x
    by_cases hx : x ∈ W.Ω
    · exact heq hx
    · exact h_dual_pair x hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma covering_map_closure_preimage {X' : Type} [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, h_pos_im, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', h_mem_closure_5, rfl⟩, h_mem_closure_2⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds h_pos_im ht)
  exact ⟨z', h_mem_closure_5, h_mem_closure_2⟩

theorem main_result_93 : box_twist_len_implies_dimension_bound_pullback := by
  intro l n X X' _ _ U π d φ β h k hU hcov hφ hβ hh h0
  have homogeneous_submodule_as_span : U.valid_branch_chart := hU.1
  have cover := l.cover n X X' U π d homogeneous_submodule_as_span hcov
  have h_cong_lift : U.HasGoodLimit (φ + (k : ℝ) • β) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp h0
  have x_property : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ (hh.2.1 x₀ hx)
  have h_second_component_14 : U.Ω ⊆ closure {x ∈ U.Ω | h x ≠ 0} :=
    ((l.lintegral_tsum_ite_eq_change_of_vars n X U homogeneous_submodule_as_span).2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, x_property, hx₀⟩).1
  refine ⟨dimension_inequality_via_shift l.lintegral_tsum_ite_eq_change_of_vars homogeneous_submodule_as_span k (fun _ => rfl) hh h_second_component_14
    (l.chart_growth_finiteness n X U homogeneous_submodule_as_span |>.2 _ h_cong_lift).1, ?_⟩
  have bounded_set_pullback : h ∘ π ∈ (U.pull π).cauchy_bounded_distance (β ∘ π) := by
    obtain ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, hC⟩ := hh
    exact ⟨cover.2.2.1 h non_splitting_chain, fun z hz => house_zero_eq_zero_house_function_and_theta_polynomials (π z) hz, C, fun z hz => hC (π z) hz⟩
  have omega_subset_closure : (U.pull π).Ω ⊆ closure {z ∈ (U.pull π).Ω | (h ∘ π) z ≠ 0} := by
    exact covering_map_closure_preimage hcov.1 h_second_component_14
  exact dimension_inequality_via_shift l.lintegral_tsum_ite_eq_change_of_vars cover.1 k (fun _ => rfl) bounded_set_pullback omega_subset_closure
    (l.chart_growth_finiteness n X' (U.pull π) cover.1 |>.2 _ (cover.2.2.2.2.2.1 _ h_cong_lift)).1

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
