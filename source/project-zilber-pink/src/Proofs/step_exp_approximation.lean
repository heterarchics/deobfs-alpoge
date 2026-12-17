module

public import Proofs.modular_relation_identities

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation


def action_2 (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def iterative_join (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => action_2 (φ b) b x

section iterative_join
variable {φ : ℝ → ℝ}

private theorem shifted_exp_indicator_formula (c b : ℝ) :
    action_2 c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [action_2, indicator_apply]

theorem shifted_exp_measurable (c b : ℝ) : Measurable (action_2 c b) := by
  rw [shifted_exp_indicator_formula]; exact measurable_const.indicator measurableSet_Ici

theorem lintop_shifted_exp_indicator (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, action_2 c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [shifted_exp_indicator_formula, lintegral_indicator_const measurableSet_Ici]

theorem step_function_insert_decomposition (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    iterative_join φ (insert b B) x = action_2 (φ b) b x ⊔ iterative_join φ B x :=
  Finset.sup_insert

theorem eval_measurable (B : Finset ℝ) : Measurable (iterative_join φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold action_2; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem step_approx_bounded_by_exp (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    iterative_join φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold action_2; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem step_approx_truncation_at_max (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    action_2 (φ b) b x ⊓ iterative_join φ B x = action_2 (φ b') b x := by
  unfold action_2; split_ifs with hx
  · have hs : iterative_join φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [action_2, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => action_2 (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

theorem exp_integral_sup_over_rational_finite_sets (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, iterative_join φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, iterative_join φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [iterative_join, action_2, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => eval_measurable _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end iterative_join

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : finite_generation_bound E E}

def step_sub_sup (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.index_var e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem insert_decompose_gaussian_measure_step_approximation (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    step_sub_sup ρ e φ (insert b B) = ρ.index_var e b ⟨0, φ b⟩ ⊔ step_sub_sup ρ e φ B := by
  simp [step_sub_sup, sup_assoc]

theorem lower_bound_by_K_zero (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ step_sub_sup ρ e φ B :=
  le_sup_right

theorem step_sub_ge_generator (ρ : relation_data_indexed_norm_entropy_fiber r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.index_var e b ⟨0, φ b⟩ ≤ step_sub_sup ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.index_var e b ⟨0, φ b⟩) hb)

variable (h : gaussian_convexity_structure r) {ρ : relation_data_indexed_norm_entropy_fiber r} (W : parameter_conditions ρ) {φ : ℝ → ℝ}
include h

theorem rel_K_zero_single_point_integral (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.index_var e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, action_2 c b x ∂(threshold_time h W e).measure_m_equals_opaque_constant := by
  rw [lintop_shifted_exp_indicator, h.rho_rel_exp_scaling, ← eq_rel_ENNReal h ρ, ← real_on_Ici_equals h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem inf_at_max (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.index_var e b ⟨0, φ b⟩ ⊓ step_sub_sup ρ e φ B = ρ.index_var e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.rho_inf_U_K_le_rho ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (antitone_bc ρ e (hφ (last c hc)) le_rfl).trans (fiber_count_zero_upper_bound ρ e c _))
      le_sup_right)))
    (le_inf (antitone_bc ρ e (hφ hb) le_rfl)
      ((antitone_bc ρ e le_rfl hb).trans (step_sub_ge_generator ρ e φ hb')))

theorem rel_K_zero_integral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (step_sub_sup ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, iterative_join φ B x ∂(threshold_time h W e).measure_m_equals_opaque_constant := by
  induction B using Finset.induction_on_max with
  | empty => simp [step_sub_sup, iterative_join, ρ.M.rel_self_zero_ultrafilter_limit_completeness]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [step_sub_sup, iterative_join, ρ.M.rel_sup_right_eq_submodule_relation_properties] using rel_K_zero_single_point_integral h W e a (φ a)
    have infimum_related_value := rel_modular_identity_submodule_relation_properties (lower_bound_K ρ e a ⟨0, φ a⟩) (lower_bound_by_K_zero ρ e φ s)
    have key := step_approx_truncation_at_max hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [inf_at_max h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← insert_decompose_gaussian_measure_step_approximation, rel_K_zero_single_point_integral h W, rel_K_zero_single_point_integral h W, ih] at infimum_related_value
    refine (ENNReal.add_left_inj ?_).1 (infimum_related_value.trans ?_)
    · rw [← rel_K_zero_single_point_integral h W]; exact rel_finite h ρ e a _
    rw [← lintegral_add_left (shifted_exp_measurable _ _), ← lintegral_add_left (eval_measurable _)]
    exact lintegral_congr fun x => by
      rw [step_function_insert_decomposition, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

theorem rel_K_zero_exp_integral_limit (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.index_var e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (step_sub_sup ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(threshold_time h W e).measure_m_equals_opaque_constant := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((exp_integral_sup_over_rational_finite_sets hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.rel_triangle_ineq _ _ _).trans (add_le_add hB
      ((rel_K_zero_integral h W hφ e B).trans_le (lintegral_mono (step_approx_bounded_by_exp hφ B))))
  · rw [← rel_K_zero_integral h W hφ]
    exact ρ.M.rel_mono_left_modular_lattice_metric_3 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem gaussian_integral_exp_gaussian_measure_step_approximation_3 (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(threshold_time h W e).measure_m_equals_opaque_constant =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [rel_U_join_K_formula h] using (rel_K_zero_exp_integral_limit h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => fiber_count_shifted_upper_bound ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.rho_finite_cover_bound ρ e 0 hε
      exact ⟨B, (ρ.M.rel_mono_left_modular_lattice_metric_3 (sup_le_sup_left (lower_bound_by_K_zero ρ e _ B) _) _).trans
        ((ρ.M.rel_sup_right_eq_submodule_relation_properties _ _).trans_le hB)⟩).symm

theorem approximation_by_single_point_upper (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.index_var e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, h_delta_bound_4⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (rel_finite h ρ e b c)
    (ρ.M.rel_add (lower_bound_K ρ e b _) (fiber_count_zero_upper_bound ρ e b c)).ge).trans (le_trans ?_ h_delta_bound_4.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [rel_U_join_K_formula h, h.rho_rel_exp_scaling, ← eq_rel_ENNReal h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (nonneg_gaussian_measure_step_approximation ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [one_minus_le_exp h ρ e b, Real.exp_pos c])

theorem rel_U_join_U_K_zero_integral (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(threshold_time h W ξ).measure_m_equals_opaque_constant := by
  rw [← ρ.M.rel_sup_right_eq_submodule_relation_properties]
  refine rel_K_zero_exp_integral_limit h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (fiber_count_zero_upper_bound ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (fiber_count_shifted_upper_bound ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.rho_finite_cover_bound ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := approximation_by_single_point_upper h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (rel_subadditive _ _ _).trans (add_le_add ((ρ.M.rel_antitone_right_submodule_relation_properties _ (sup_le
    (Finset.sup_le fun b hb => ?_) (lower_bound_by_K_zero ρ ξ _ _))).trans hB)
    ((ρ.M.rel_antitone_right_submodule_relation_properties _ ?_).trans hb₀))
  · exact (antitone_bc ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (step_sub_ge_generator ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (antitone_bc ρ ξ (le_max_right _ _) le_rfl).trans
      (step_sub_ge_generator ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation
