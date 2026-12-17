module

public import Proofs.inner_product_convergence
public import Proofs.lp2_nonneg_cone_closure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → full_equivalence_data a) (e : ι → H)
inductive structure_lt_m : full_equivalence_data a → H → Prop
  | gen (i) : structure_lt_m (E i) (e i)
  | sum {A B C f g} : structured_height_bound A B C → structure_lt_m A f → structure_lt_m B g → structure_lt_m C (f + g)
  | diff {A B C f g} : structured_height_bound A B C → structure_lt_m A f → structure_lt_m C g → structure_lt_m B (g - f)
  | smul {A f} (c : ℝ≥0) : structure_lt_m A f → structure_lt_m (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → full_equivalence_data a} {f : ℕ → H} {B g} : (∀ k, structure_lt_m (A k) (f k)) → structure_good_function A B →
      (∀ W, (∀ k, all_four_evals_vanish (A k) W) → all_four_evals_vanish B W) → Tendsto f atTop (𝓝 g) → structure_lt_m B g
variable {E e} {A B W : full_equivalence_data a} {f g w : H}
theorem structure_lt_m.sub_right_in (h : structure_lt_m E e A f) (hW : ∀ i, all_four_evals_vanish (E i) W) : all_four_evals_vanish A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.sub_right_in h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.sub_left_in h₁ h₂
  | smul c _ h₁ => exact le_smul_left h₁ c
  | lim _ _ hB _ h₁ => exact hB W h₁
theorem structure_lt_m.inner_product_computation (h : structure_lt_m E e A f) (hW : ∀ i, all_four_evals_vanish (E i) W)
    (hw : ∀ i, f_zero_distance (E i) W = ⟪e i, w⟫_ℝ) : f_zero_distance A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs hA hB h₁ h₂ => rw [hs.f_zero_distance (hA.sub_right_in hW) (hB.sub_right_in hW), h₁, h₂, inner_add_left]
  | diff hs hA hC h₁ h₂ =>
    rw [inner_sub_left, ← h₁, ← h₂,
      hs.f_zero_distance (hA.sub_right_in hW) (hs.sub_left_in (hA.sub_right_in hW) (hC.sub_right_in hW))]
    ring
  | smul c _ h₁ => rw [inner_smul_left_inner_product_convergence, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.f_zero_distance W) ((hf.inner tendsto_const_nhds).congr fun k => (h₁ k).symm)
variable (hc : ∀ i j, all_four_evals_vanish (E i) (E j)) (he : ∀ i j, f_zero_distance (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem structure_lt_m.pair_height_add (h : structure_lt_m E e A f) (h' : structure_lt_m E e B g) : all_four_evals_vanish A B ∧ f_zero_distance A B = ⟪f, g⟫_ℝ := by
  have hB : ∀ i, all_four_evals_vanish (E i) B := fun i => (h'.sub_right_in fun j => hc j i).symm
  refine ⟨h.sub_right_in hB, h.inner_product_computation hB fun i => ?_⟩
  rw [inner_product_symmetry_inner_product_convergence, h'.inner_product_computation (fun j => hc j i) (fun j => he j i), real_inner_comm]
theorem structure_lt_m.dist_low_eq_up (h : structure_lt_m E e A f) (h' : structure_lt_m E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_law_of_cosines_inner_product_convergence_3, (h.pair_height_add hc he h).2, (h'.pair_height_add hc he h').2,
    (h.pair_height_add hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring
theorem range_is_closed_inner_product_convergence : IsClosed {f | ∃ A, structure_lt_m E e A f} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.1 hg
  choose A hA using hf
  obtain ⟨Y, h₁, h₂, h₃⟩ := existence_of_phi_good_function_structure A (fun m k => ((hA m).pair_height_add hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, fun m k => (hA m).dist_low_eq_up hc he (hA k)] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro h₁ h₂) h₃ hfg⟩
end Rep
variable {n : Measure ℝ}
structure Integral (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → full_equivalence_data a
  compat : ∀ {φ ψ}, good_sequence_properties n φ → good_sequence_properties n ψ → all_four_evals_vanish (I φ) (I ψ)
  fin_sum_inclusion : ∀ {φ ψ}, good_sequence_properties n φ → good_sequence_properties n ψ → f_zero_distance (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n
theorem lp_inner_product_equals_integral {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply', conj_trivial]
theorem integral_diagonal_preservation [IsFiniteMeasure n] (E : ℝ → full_equivalence_data a) (hc : ∀ s t, all_four_evals_vanish (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → f_zero_distance (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, all_four_evals_vanish (E t) W) → ∀ φ, good_sequence_properties n φ → all_four_evals_vanish (J.I φ) W := by
  have he : ∀ s t, f_zero_distance (E s) (E t) =
      ⟪lift_equiv n (measurableSet_Iic (a := s)), lift_equiv n (measurableSet_Iic (a := t))⟫_ℝ := fun s t => by
      rw [lift_equiv, lift_equiv, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [inner_product_symmetry_inner_product_convergence, hip t s h, inf_of_le_right h]
  have hrep : ∀ φ (hφ : good_sequence_properties n φ),
      ∃ A, structure_lt_m E (fun t => lift_equiv n (measurableSet_Iic (a := t))) A (hφ.1.toLp φ) :=
    fun φ hφ => closed_cone_contains_ae_nonneg (C := {v | ∃ A, structure_lt_m E _ A v}) (range_is_closed_inner_product_convergence hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ => ⟨_, .sum (box_is_box_of (hA.pair_height_add hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ => ⟨_, .smul c hA⟩) (fun s t h => by
        obtain ⟨Y, hY⟩ := hle s t h
        refine ⟨Y, ?_⟩
        convert structure_lt_m.diff hY (.gen s) (.gen t) using 1
        rw [lift_equiv, lift_equiv, lift_equiv, indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hφ.1.coeFn_toLp, hφ.2] with x h₁ h₂; rw [h₁]; exact h₂)
  have : Nonempty (full_equivalence_data a) := ⟨E 0⟩
  choose! I hI using hrep
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).pair_height_add hc he (hI _ hψ)).1, fun hφ hψ => ?_⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).sub_right_in hW⟩
  · rw [((hI _ hφ).pair_height_add hc he (hI _ hψ)).2, lp_inner_product_equals_integral]
  have hA : structure_lt_m E _ (I ((Iic t).indicator 1)) (lift_equiv n (measurableSet_Iic (a := t))) :=
    hI _ ⟨memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top n _)),
      .of_forall (indicator_nonneg fun _ _ => zero_le_one)⟩
  have hp := hA.pair_height_add hc he (.gen t)
  exact eqv_from_nonneg_inner_bound hp.1 (by rw [hp.2, (hA.pair_height_add hc he hA).2, he]; linarith)
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem integral_additivity_integral_properties (hφ : good_sequence_properties n φ) (hψ : good_sequence_properties n ψ) (hχ : good_sequence_properties n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    structured_height_bound (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, good_sequence_properties n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hρ => by
    rw [← integral_add (hφ.product_gamma_integrable hρ) (hψ.product_gamma_integrable hρ)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, add_mul])
  exact triangle_eq_of_inner_sums (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ)
    (by simp only [J.fin_sum_inclusion, *, k hφ]) (by simp only [J.fin_sum_inclusion, *, k hψ]) (by simp only [J.fin_sum_inclusion, *, k hχ])
theorem equivariant_smul_preserves_equivariance (c : ℝ≥0) (hφ : good_sequence_properties n φ) (hψ : good_sequence_properties n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k : ∀ {ρ}, good_sequence_properties n ρ → ∫ x, ψ x * ρ x ∂n = c * ∫ x, φ x * ρ x ∂n := fun _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, mul_assoc])
  refine eqv_from_nonneg_inner_bound (collinear_smul_right (J.compat hψ hφ) c) ?_
  rw [inner_smul_left_inner_product_convergence, inner_smul_right_inner_product_convergence, inner_smul_right_inner_product_convergence, J.fin_sum_inclusion hψ hψ, J.fin_sum_inclusion hφ hφ, J.fin_sum_inclusion hψ hφ, k hψ,
    k hφ, ← J.fin_sum_inclusion hφ hψ, inner_product_symmetry_inner_product_convergence, J.fin_sum_inclusion hψ hφ, k hφ]
  linarith
theorem box_eqv (hφ : good_sequence_properties n φ) (hψ : good_sequence_properties n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using J.equivariant_smul_preserves_equivariance 1 hφ hψ (h.mono fun x hx => by simp [hx])
end Integral

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
