module
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module

private lemma finset_sum_real_to_ereal_gaussian_theta_transformations_2 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_mul_neg_distrib {n : ℝ} (hn : 0 ≤ n) (a : ℝ) (x : EReal) :
    (n : EReal) * -(x + (a : EReal)) = -((n : EReal) * x + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot, EReal.coe_mul_bot_of_pos hn, EReal.bot_add, EReal.neg_bot,
      EReal.coe_mul_top_of_pos hn]
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn,
      EReal.coe_mul_top_of_pos hn, EReal.top_add_coe, EReal.neg_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring

variable {g : ℕ}

private lemma ereal_log_sum_equals_real_log_sum {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : transcendence_basis_data_gaussian_theta_transformations K E g) (hm : m.analytic_extension_into_cone) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.embedding_weight_integral s).toReal : ℝ) : EReal) := by
  rw [finset_sum_real_to_ereal_gaussian_theta_transformations_2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

public theorem height_scaling_conjunction_main_result : height_scaling_by_field_degree_conjunction := by
  intro h_extra_37 h_intro_var h_coeff_2 g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hypothesis_name hcoeff gauss_theta_result
  have hfin : m'.total_height_sum = ((finrank K L : ℝ) : EReal) * m.total_height_sum :=
    h_intro_var K L m.global_height_at_place m'.global_height_at_place fun w w' hw =>
      h_extra_37 g K L E E' φ hφ hE m m' hm hm' hypothesis_name hcoeff w w' hw
  have embedding_log_sum_eq : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.embedding_weight_integral s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.embedding_weight_integral s).toReal := by
    simp_rw [gauss_theta_result]
    exact h_coeff_2 K L fun t => 1 / 2 * Real.log (m.embedding_weight_integral t).toReal
  unfold transcendence_basis_data_gaussian_theta_transformations.adjusted_height
  rw [ereal_log_sum_equals_real_log_sum m hm, ereal_log_sum_equals_real_log_sum m' hm', embedding_log_sum_eq, hfin,
    ereal_mul_neg_distrib (Nat.cast_nonneg _)]

end bounded_height_framework_2.gaussian_theta_transformations
