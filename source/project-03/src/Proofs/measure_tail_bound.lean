module
public import Proofs.fiberwise_entropy_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_basic_tail_bound
open Finset Real entropy_sumset_definitions
open scoped Classical

private lemma measure_mono_entropy_measure_bound {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma measure_nonneg_entropy_measure_bound {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem conditional_independence_tail_bound (f_is_additive : entropy_axioms) (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : finitely_supported_weighted_measure Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.is_probability_measure_entropy_mutual_information_fundamentals →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.measure_of_event (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.measure_of_event (fun ω => A (c ω) (Z ω)) * μ.measure_of_event (fun ω => B (V ω))) →
    μ.y_determines_x W (fun ω => (c ω, Z ω + V ω)) →
    μ.measure_of_event (fun ω => V ω < 0) ≤ θ → μ.measure_of_event (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.measure_of_event (fun ω => c ω = l) *
        entropy_like_function (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l)) +
        μ.measure_of_event (fun ω => 0 < V ω)) + η := by
  obtain ⟨θ, hθ, h_log_bound, hW⟩ := entropy_decomposition_bounds.greedy_marginal_existence ε hε epsilon_minus_one_mem
  refine ⟨θ, hθ, h_log_bound, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind det_bound_divisibility hneg hpos η hη
  set w := μ.measure_of_event (fun ω => 0 < V ω) with h_w_def
  have hw0 : 0 ≤ w := measure_nonneg_entropy_measure_bound μ hμ _
  have hM : ∀ l, 0 ≤ μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l) ∧
      μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) (measure_nonneg_entropy_measure_bound μ hμ _), div_le_one_of_le₀ ?_ (measure_nonneg_entropy_measure_bound μ hμ _)⟩
    exact measure_mono_entropy_measure_bound μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (entropy_like_function (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q height_of_finite_family_nonneg height_eq_one_when_in_ring zero_character_bounded_denominator integral_valued_implies_bounded_denominator hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, height_of_finite_family_nonneg, height_eq_one_when_in_ring, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator]
  have hdet' : μ.y_determines_x W Y := by
    intro ω hω ω' h_omega_ge_half h
    have := det_bound_divisibility ω hω ω' h_omega_ge_half h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have mixed_sub : μ.conditional_entropy_entropy_mutual_information_fundamentals x W ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals x Y := (f_is_additive μ x Y W hμ).2.2.2.1 hdet'
  have second_order_expansion_identity_derivation_extension := fiberwise_entropy_bound.entropy_bound_by_fiberwise_log_sum μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.measure_of_event fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.measure_of_event fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) (hnl y).1) (mul_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  have half_r_s_eq : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have h_log_sum_bound_4 : ∑ l ∈ μ.supp.image c, μ.measure_of_event (fun ω => c ω = l) = 1 := by
    have := conditional_entropy_decomposition.measure_partition_by_map μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold finitely_supported_weighted_measure.measure_of_event
    simpa using hμ.2
  have affine_transform : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.measure_of_event fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.measure_of_event (fun ω => c ω = l) * (3 * ε / 256 * (entropy_like_function
        (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.measure_of_event (fun ω => c ω = l) with hm
    set A := μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) with set_a_def
    set P := A / m with h_p_def_2
    have hm0 : 0 ≤ m := measure_nonneg_entropy_measure_bound μ hμ _
    have h_key_result : A ≤ m := measure_mono_entropy_measure_bound μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_key_result) (measure_nonneg_entropy_measure_bound μ hμ _)
      · rw [h_p_def_2]; field_simp
    have pair_second_component : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [pair_second_component, hQF]
    have e1 : (μ.measure_of_event fun ω => x ω ∧ Y ω = (True, l)) ≤ A := measure_mono_entropy_measure_bound μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (half_r_s_eq _).mp h.1⟩
    have e2 : (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [h_w_def, ← this]
      refine measure_mono_entropy_measure_bound μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (half_r_s_eq _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((half_r_s_eq _).mpr h')
      omega
    have eval_rename_sum_inr_eq_aeval_map : (μ.measure_of_event fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.measure_of_event (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := measure_mono_entropy_measure_bound μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (half_r_s_eq _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((half_r_s_eq _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.measure_of_event (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (measure_nonneg_entropy_measure_bound μ hμ _)
    have bounded_rational_projection_from_linear_map : (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := measure_mono_entropy_measure_bound μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have shift_two_3 := hnl (False, l)
    rw [pair_second_component] at n1
    rw [hQF] at shift_two_3
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have parametric_hypotheses_imply_cardinality_bound := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map shift_two_3.1
    have pair_four_eq_and := mul_le_mul_of_nonneg_right bounded_rational_projection_from_linear_map shift_two_3.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← set_a_def, ← hm, ← h_p_def_2] at hb
    have hP0 : 0 ≤ P := div_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := shift_two_3.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 parametric_hypotheses_imply_cardinality_bound
    nlinarith
  calc μ.conditional_entropy_entropy_mutual_information_fundamentals x W ≤ _ := mixed_sub.trans second_order_expansion_identity_derivation_extension
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.measure_of_event (fun ω => c ω = l) * (3 * ε / 256 * (entropy_like_function
        (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum affine_transform
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_log_sum_bound_4, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_basic_tail_bound
