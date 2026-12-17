module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.pushforward_entropy_formulas
open Finset Real
open scoped Classical
variable {Ω α β γ : Type}

theorem pushforward_expectation [DecidableEq γ] (μ : finitely_supported_weighted_measure Ω) (U : Ω → γ) (F : γ → ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * F (U ω) = ∑ u ∈ μ.supp.image U, μ.measure_of_event (fun ω => U ω = u) * F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := μ.supp.image U) (fun ω h => mem_image_of_mem U h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [measure_of_event, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun ω h => ?_
  · ext; simp
  · simp only [Finset.mem_filter] at h; rw [h.2]

theorem marginal_sums_to_one [DecidableEq γ] (μ : finitely_supported_weighted_measure Ω) (U : Ω → γ) :
    ∑ u ∈ μ.supp.image U, μ.measure_of_event (fun ω => U ω = u) = ∑ ω ∈ μ.supp, μ.w ω := by
  simpa using (pushforward_expectation μ U (fun _ => (1 : ℝ))).symm

theorem measure_nonneg_entropy_measure_bound (μ : finitely_supported_weighted_measure Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hw ω

theorem single_point_weight_le_conditional (μ : finitely_supported_weighted_measure Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (h : ω ∈ μ.supp) (hE : E ω) :
    μ.w ω ≤ μ.measure_of_event E :=
  Finset.single_le_sum (f := μ.w) (fun ω _ => hw ω) (mem_filter.2 ⟨h, hE⟩)

theorem entropy_formula_pushforward_entropy_formulas (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) :
    μ.entropy_of_map X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.measure_of_event fun ω' => X ω' = X ω) := by
  rw [pushforward_expectation μ X (fun x => -Real.log (μ.measure_of_event fun ω' => X ω' = x)), entropy_of_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [negMulLog]; ring

theorem conditional_entropy_formula_pushforward_entropy_formulas (μ : finitely_supported_weighted_measure Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = ∑ ω ∈ μ.supp, μ.w ω *
      -Real.log (μ.measure_of_event (fun ω' => X ω' = X ω ∧ Y ω' = Y ω) / μ.measure_of_event (fun ω' => Y ω' = Y ω)) := by
  rw [conditional_entropy_entropy_mutual_information_fundamentals, entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω h => ?_
  rcases (hw ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 := single_point_weight_le_conditional μ hw h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩
  have h2 := single_point_weight_le_conditional μ hw h (E := fun ω' => Y ω' = Y ω) rfl
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [Prod.mk.injEq]
  ring

theorem entropy_lower_bound_via_log (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β) (Q : α → β → ℝ)
    (h_log_height_nonneg_2 : ∀ a b, 0 ≤ Q a b) (h_q_plus_one_bound : ∀ b, ∑ a ∈ μ.supp.image X, Q a b ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) (Y ω)) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) (Y ω)) := by
  set lie_adjoint_and_bilinear_forms : α → β → ℝ := fun a b => μ.measure_of_event (fun ω' => X ω' = a ∧ Y ω' = b) with hP2
  set valuation_subring_matrix_transfer : β → ℝ := fun b => μ.measure_of_event (fun ω' => Y ω' = b) with hP1
  have key : ∀ ω ∈ μ.supp, μ.w ω * -Real.log (lie_adjoint_and_bilinear_forms (X ω) (Y ω) / valuation_subring_matrix_transfer (Y ω)) -
      μ.w ω * -Real.log (Q (X ω) (Y ω)) ≤
      μ.w ω * (Q (X ω) (Y ω) * valuation_subring_matrix_transfer (Y ω) / lie_adjoint_and_bilinear_forms (X ω) (Y ω)) - μ.w ω := by
    intro ω h
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    have h1 : 0 < lie_adjoint_and_bilinear_forms (X ω) (Y ω) := lt_of_lt_of_le h0 (single_point_weight_le_conditional μ hμ.1 h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩)
    have h2 : 0 < valuation_subring_matrix_transfer (Y ω) := lt_of_lt_of_le h0 (single_point_weight_le_conditional μ hμ.1 h (E := fun ω' => Y ω' = Y ω) rfl)
    have hq := hpos ω h h0
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < Q (X ω) (Y ω) * valuation_subring_matrix_transfer (Y ω) / lie_adjoint_and_bilinear_forms (X ω) (Y ω) by positivity)
    rw [Real.log_div (by positivity) h1.ne', Real.log_mul hq.ne' h2.ne'] at hl
    rw [Real.log_div h1.ne' h2.ne']
    nlinarith
  rw [conditional_entropy_formula_pushforward_entropy_formulas μ hμ.1]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2] at hsum
  have hb : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) (Y ω) * valuation_subring_matrix_transfer (Y ω) / lie_adjoint_and_bilinear_forms (X ω) (Y ω)) ≤ 1 := by
    rw [pushforward_expectation μ (fun ω => (X ω, Y ω)) (fun p => Q p.1 p.2 * valuation_subring_matrix_transfer p.2 / lie_adjoint_and_bilinear_forms p.1 p.2)]
    refine le_trans (Finset.sum_le_sum fun p _ => (?_ : _ ≤ Q p.1 p.2 * valuation_subring_matrix_transfer p.2)) ?_
    · have he : μ.measure_of_event (fun ω => (X ω, Y ω) = p) = lie_adjoint_and_bilinear_forms p.1 p.2 := by
        simp only [hP2, Prod.ext_iff]
      rw [he]
      rcases eq_or_ne (lie_adjoint_and_bilinear_forms p.1 p.2) 0 with h0 | h0
      · simp only [h0, zero_mul]
        exact mul_nonneg (h_log_height_nonneg_2 _ _) (measure_nonneg_entropy_measure_bound μ hμ.1 _)
      · rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
    calc _ ≤ ∑ p ∈ (μ.supp.image X) ×ˢ (μ.supp.image Y), Q p.1 p.2 * valuation_subring_matrix_transfer p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg (h_log_height_nonneg_2 _ _) (measure_nonneg_entropy_measure_bound μ hμ.1 _)
          intro p hp
          obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨mem_image_of_mem X hω, mem_image_of_mem Y hω⟩
      _ = ∑ b ∈ μ.supp.image Y, (∑ a ∈ μ.supp.image X, Q a b) * valuation_subring_matrix_transfer b := by
          rw [Finset.sum_product_right]
          simp only [Finset.sum_mul]
      _ ≤ ∑ b ∈ μ.supp.image Y, valuation_subring_matrix_transfer b := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := h_q_plus_one_bound b
          have := measure_nonneg_entropy_measure_bound μ hμ.1 (fun ω' => Y ω' = b)
          nlinarith
      _ = 1 := by rw [marginal_sums_to_one, hμ.2]
  linarith
