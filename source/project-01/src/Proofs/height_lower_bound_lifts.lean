module
public import Proofs.abelian_height_morphism

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module

private lemma real_sum_to_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_neg_mul_inequality {n : ℝ} (hn : 0 ≤ n) (a : ℝ) {x y : EReal}
    (h : y ≤ (n : EReal) * x) :
    (n : EReal) * -(x + (a : EReal)) ≤ -(y + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [EReal.coe_zero, zero_mul] at h ⊢
    simpa using EReal.neg_le_neg_iff.2 h
  induction x using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hn, le_bot_iff] at h
    rw [h, EReal.bot_add, EReal.neg_bot]
    exact le_top
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn]
    exact bot_le
  | coe x =>
    induction y using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.neg_bot]; exact le_top
    | top =>
      rw [← EReal.coe_mul] at h
      exact absurd h (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      nlinarith

variable {g : ℕ}

private lemma ereal_log_sum_coeq {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : transcendence_basis_data_gaussian_theta_transformations K E g) (hm : m.analytic_extension_into_cone) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.embedding_weight_integral s).toReal : ℝ) : EReal) := by
  rw [real_sum_to_ereal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

private lemma positivity_transfer_algebra {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : transcendence_basis_data_gaussian_theta_transformations K E g)
    (m' : transcendence_basis_data_gaussian_theta_transformations L E' g) (hm : m.analytic_extension_into_cone)
    (gauss_theta_result : ∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L))) :
    m'.analytic_extension_into_cone := fun s => by
  rw [gauss_theta_result]
  exact hm _

private lemma conductor_degree_inequality {K L E E' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']
    (hsum : embedding_sum_scaling_gaussian_theta_transformations) (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g)
    (hm : m.analytic_extension_into_cone)
    (gauss_theta_result : ∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L)))
    (hF : m'.total_height_sum ≤ ((finrank K L : ℝ) : EReal) * m.total_height_sum) :
    ((finrank K L : ℝ) : EReal) * m.adjusted_height ≤ m'.adjusted_height := by
  have hm' := positivity_transfer_algebra m m' hm gauss_theta_result
  unfold transcendence_basis_data_gaussian_theta_transformations.adjusted_height
  rw [ereal_log_sum_coeq m hm, ereal_log_sum_coeq m' hm']
  have hA : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.embedding_weight_integral s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.embedding_weight_integral s).toReal := by
    simp_rw [gauss_theta_result]
    exact hsum K L fun t => 1 / 2 * Real.log (m.embedding_weight_integral t).toReal
  rw [hA]
  exact ereal_neg_mul_inequality (Nat.cast_nonneg _) _ hF

public theorem height_lower_bound_main_result_gaussian_theta_transformations : implication_chain_height_lower := by
  intro height_bounds_all hsum hfin g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m hm
  obtain ⟨m', hypothesis_name, hcoeff, gauss_theta_result⟩ := height_bounds_all g K L E E' φ hφ m
  have hm' := positivity_transfer_algebra m m' hm gauss_theta_result
  exact ⟨m', hm', conductor_degree_inequality hsum m m' hm gauss_theta_result
    (hfin g K L E E' φ hφ hE m m' hm hm' hypothesis_name hcoeff)⟩

end bounded_height_framework_2.gaussian_theta_transformations
