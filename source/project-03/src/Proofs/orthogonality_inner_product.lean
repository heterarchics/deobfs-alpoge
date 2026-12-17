module

public import Proofs.inner_product_convergence
public import Proofs.lp2_nonneg_cone

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → full_equivalence_data a) (e : ι → H)
inductive homogeneous_eval_membership_relation : full_equivalence_data a → H → Prop
  | gen (i) : homogeneous_eval_membership_relation (E i) (e i)
  | sum {A B C f g} : good_tuple_structure_growth_sequence_moments A B C → homogeneous_eval_membership_relation A f → homogeneous_eval_membership_relation B g → homogeneous_eval_membership_relation C (f + g)
  | diff {A B C f g} : good_tuple_structure_growth_sequence_moments A B C → homogeneous_eval_membership_relation A f → homogeneous_eval_membership_relation C g → homogeneous_eval_membership_relation B (g - f)
  | smul {A f} (c : ℝ≥0) : homogeneous_eval_membership_relation A f → homogeneous_eval_membership_relation (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → full_equivalence_data a} {f : ℕ → H} {B g} : (∀ k, homogeneous_eval_membership_relation (A k) (f k)) → structure_good_function A B →
      (∀ W, (∀ k, all_four_evals_vanish (A k) W) → all_four_evals_vanish B W) → Tendsto f atTop (𝓝 g) → homogeneous_eval_membership_relation B g
variable {E e} {A B W : full_equivalence_data a} {f g w : H}
theorem homogeneous_eval_membership_relation.Le_implies_mem (h : homogeneous_eval_membership_relation E e A f) (hW : ∀ i, all_four_evals_vanish (E i) W) : all_four_evals_vanish A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.Le_implies_mem h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.triangle_mem_left_third h₁ h₂
  | smul c _ h₁ => exact le_smul_left h₁ c
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem homogeneous_eval_membership_relation.inner_product_compatibility (h : homogeneous_eval_membership_relation E e A f) (hW : ∀ i, all_four_evals_vanish (E i) W) (hw : ∀ i, f_zero_distance (E i) W = ⟪e i, w⟫_ℝ) :
    f_zero_distance A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.f_zero_distance (r₁.Le_implies_mem hW) (r₂.Le_implies_mem hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.f_zero_distance (r₁.Le_implies_mem hW) (hs.triangle_mem_left_third (r₁.Le_implies_mem hW) (r₂.Le_implies_mem hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [inner_product_smul_left_inner_product_convergence, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.f_zero_distance W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, all_four_evals_vanish (E i) (E j)) (he : ∀ i j, f_zero_distance (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem homogeneous_eval_membership_relation.computable_pair_computable_function_closure_5_2 (h : homogeneous_eval_membership_relation E e A f) (h' : homogeneous_eval_membership_relation E e B g) : all_four_evals_vanish A B ∧ f_zero_distance A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, all_four_evals_vanish (E i) B := fun i => (h'.Le_implies_mem fun j => hc j i).symm
  refine ⟨h.Le_implies_mem h₁, h.inner_product_compatibility h₁ fun i => ?_⟩
  rw [inner_product_symmetry_inner_product_convergence, h'.inner_product_compatibility (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem homogeneous_eval_membership_relation.lift_dist_eq_dist (h : homogeneous_eval_membership_relation E e A f) (h' : homogeneous_eval_membership_relation E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_law_of_cosines_inner_product_convergence_2, (h.computable_pair_computable_function_closure_5_2 hc he h).2, (h'.computable_pair_computable_function_closure_5_2 hc he h').2,
    (h.computable_pair_computable_function_closure_5_2 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem generated_set_is_closed : IsClosed {f | ∃ A, homogeneous_eval_membership_relation E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have cauchy_seq_f_zero : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).lift_dist_eq_dist hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := full_limit_construction A (fun m k => ((hA m).computable_pair_computable_function_closure_5_2 hc he (hA k)).1) cauchy_seq_f_zero
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
end Rep

variable {n : Measure ℝ}
structure Integral (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → full_equivalence_data a
  compat : ∀ {φ ψ}, good_sequence_properties n φ → good_sequence_properties n ψ → all_four_evals_vanish (I φ) (I ψ)
  inner_product_form : ∀ {φ ψ}, good_sequence_properties n φ → good_sequence_properties n ψ → f_zero_distance (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n

theorem lp_inner_product_eq_integral {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

theorem kernel_period_integer_matrix [IsFiniteMeasure n] (E : ℝ → full_equivalence_data a) (hc : ∀ s t, all_four_evals_vanish (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → f_zero_distance (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, all_four_evals_vanish (E t) W) → ∀ φ, good_sequence_properties n φ → all_four_evals_vanish (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => ite_one_zero n (measurableSet_Iic (a := t))
  have coroot_commutes_with_other_e : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, ite_one_zero]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, f_zero_distance (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, coroot_commutes_with_other_e s t h]
    · rw [inner_product_symmetry_inner_product_convergence, hip t s h, real_inner_comm, coroot_commutes_with_other_e t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, homogeneous_eval_membership_relation E e A f := fun f hf => by
    refine closed_cone_contains_nonneg_functions (generated_set_is_closed hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (box_is_box_of (hA.computable_pair_computable_function_closure_5_2 hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert homogeneous_eval_membership_relation.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, ite_one_zero]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : good_sequence_properties n φ, homogeneous_eval_membership_relation E e A (h.1.toLp φ) := fun φ => by
    by_cases h : good_sequence_properties n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).computable_pair_computable_function_closure_5_2 hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).computable_pair_computable_function_closure_5_2 hc he (hI _ hψ)).2.trans (lp_inner_product_eq_integral _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).Le_implies_mem hW⟩
  have hφ : good_sequence_properties n ((Iic t).indicator 1) := (good_sequence_properties.const zero_le_one).indicator_constant measurableSet_Iic
  have r₁ : homogeneous_eval_membership_relation E e (I _) (e t) := hI _ hφ
  have r₂ : homogeneous_eval_membership_relation E e (E t) (e t) := .gen t
  refine equiv_of_le_and_nonpos_inner (r₁.computable_pair_computable_function_closure_5_2 hc he r₂).1 ?_
  rw [(r₁.computable_pair_computable_function_closure_5_2 hc he r₁).2, (r₂.computable_pair_computable_function_closure_5_2 hc he r₂).2, (r₁.computable_pair_computable_function_closure_5_2 hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem integral_additive (hφ : good_sequence_properties n φ) (hψ : good_sequence_properties n ψ) (hχ : good_sequence_properties n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    good_tuple_structure_growth_sequence_moments (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, good_sequence_properties n ω → f_zero_distance (J.I χ) (J.I ω) = f_zero_distance (J.I φ) (J.I ω) + f_zero_distance (J.I ψ) (J.I ω) := fun hω => by
    rw [J.inner_product_form hχ hω, J.inner_product_form hφ hω, J.inner_product_form hψ hω, ← integral_add (hφ.linear_gaussian_integrable hω) (hψ.linear_gaussian_integrable hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact between_from_inner_conditions (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem equivalence_preserved_under_scaling (c : ℝ≥0) (hφ : good_sequence_properties n φ) (hψ : good_sequence_properties n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, good_sequence_properties n ω → f_zero_distance (J.I ψ) (J.I ω) = c * f_zero_distance (J.I φ) (J.I ω) := fun hω => by
    rw [J.inner_product_form hψ hω, J.inner_product_form hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine equiv_of_le_and_nonpos_inner (le_smul_right (J.compat hψ hφ) c) ?_
  rw [inner_product_smul_left_inner_product_convergence, inner_product_smul_right_inner_product_convergence, inner_product_smul_right_inner_product_convergence, key hψ, inner_product_symmetry_inner_product_convergence (J.I φ) (J.I ψ), key hφ]
  linarith
theorem box_eqv (hφ : good_sequence_properties n φ) (hψ : good_sequence_properties n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using J.equivalence_preserved_under_scaling 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
