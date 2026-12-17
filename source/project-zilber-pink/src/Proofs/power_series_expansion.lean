import Mathlib
import Proofs.analytic_germ_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

open Filter Topology Polynomial

noncomputable section

theorem expansion_respects_coeq (f : main_hypotheses_bundle_automorphic_transfer_framework_2) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : germ_at_zero) = (f : germ_at_zero)) :
    of_Over_pair f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [representative_coeq, h])

theorem expansion_add_exponential_theta_surjectivity_bounds (f g : main_hypotheses_bundle_automorphic_transfer_framework_2) : of_Over_pair (f + g) =ᶠ[𝓝 0] of_Over_pair f + of_Over_pair g :=
  expansion_respects_coeq _ _ (by rw [Germ.coe_add, representative_coeq, representative_coeq]; rfl)

theorem expansion_mul_exponential_theta_surjectivity_bounds (f g : main_hypotheses_bundle_automorphic_transfer_framework_2) : of_Over_pair (f * g) =ᶠ[𝓝 0] of_Over_pair f * of_Over_pair g :=
  expansion_respects_coeq _ _ (by rw [Germ.coe_mul, representative_coeq, representative_coeq]; rfl)

theorem expansion_pow (f : main_hypotheses_bundle_automorphic_transfer_framework_2) (k : ℕ) : of_Over_pair (f ^ k) =ᶠ[𝓝 0] of_Over_pair f ^ k :=
  expansion_respects_coeq _ _ (by rw [Germ.coe_pow, representative_coeq]; exact (SubmonoidClass.coe_pow f k).symm)

theorem expansion_const (c : ℂ) : of_Over_pair (main_hypotheses_bundle_automorphic_transfer_framework_2.const c) =ᶠ[𝓝 0] fun _ => c := expansion_respects_coeq _ _ rfl

theorem expansion_zero : of_Over_pair (0 : main_hypotheses_bundle_automorphic_transfer_framework_2) =ᶠ[𝓝 0] 0 := expansion_respects_coeq _ _ rfl

theorem expansion_finset_sum_exponential_theta_surjectivity_bounds {ι : Type*} (s : Finset ι) (f : ι → main_hypotheses_bundle_automorphic_transfer_framework_2) :
    of_Over_pair (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, of_Over_pair (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expansion_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (expansion_add_exponential_theta_surjectivity_bounds _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def total_coeff_degree (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem coeff_degree_le_total_coeff_degree (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ total_coeff_degree G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def adjoin_matrix (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem homogenized_eval_eq_b_pow_D_eval_div (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    adjoin_matrix p D a b = b ^ D * p.eval (a / b) := by
  rw [adjoin_matrix, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def power_series_homogenized_eval (p : Polynomial ℂ) (D : ℕ) (A B : main_hypotheses_bundle_automorphic_transfer_framework_2) : main_hypotheses_bundle_automorphic_transfer_framework_2 :=
  ∑ l ∈ Finset.range (D + 1), main_hypotheses_bundle_automorphic_transfer_framework_2.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem expansion_power_series_homogenized_eval (p : Polynomial ℂ) (D : ℕ) (A B : main_hypotheses_bundle_automorphic_transfer_framework_2) :
    of_Over_pair (power_series_homogenized_eval p D A B) =ᶠ[𝓝 0] fun t => adjoin_matrix p D (of_Over_pair A t) (of_Over_pair B t) := by
  have log_height_bound_2 : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), of_Over_pair (main_hypotheses_bundle_automorphic_transfer_framework_2.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * of_Over_pair A t ^ l * of_Over_pair B t ^ (D - l) := by
    intro l _
    filter_upwards [expansion_mul_exponential_theta_surjectivity_bounds (main_hypotheses_bundle_automorphic_transfer_framework_2.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      expansion_mul_exponential_theta_surjectivity_bounds (main_hypotheses_bundle_automorphic_transfer_framework_2.const (p.coeff l)) (A ^ l), expansion_const (p.coeff l), expansion_pow A l,
      expansion_pow B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [expansion_finset_sum_exponential_theta_surjectivity_bounds (Finset.range (D + 1))
      (fun l => main_hypotheses_bundle_automorphic_transfer_framework_2.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 log_height_bound_2] with t h1 h2
  rw [power_series_homogenized_eval, h1, Finset.sum_apply, adjoin_matrix]
  exact Finset.sum_congr rfl h2

def transported_element (G : Polynomial (Polynomial ℂ)) (A B : main_hypotheses_bundle_automorphic_transfer_framework_2) : Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2 :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (power_series_homogenized_eval (G.coeff j) (total_coeff_degree G) A B) * X ^ j

theorem lift_coeff_formula_exponential_theta_surjectivity_bounds (G : Polynomial (Polynomial ℂ)) (A B : main_hypotheses_bundle_automorphic_transfer_framework_2) (j : ℕ) :
    (transported_element G A B).coeff j = if j ≤ G.natDegree then power_series_homogenized_eval (G.coeff j) (total_coeff_degree G) A B else 0 := by
  simp only [transported_element, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem lift_natDegree_bound (G : Polynomial (Polynomial ℂ)) (A B : main_hypotheses_bundle_automorphic_transfer_framework_2) :
    (transported_element G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [lift_coeff_formula_exponential_theta_surjectivity_bounds, if_neg (not_le.mpr hN)]

def number_field_height_bounds_2 (A B : main_hypotheses_bundle_automorphic_transfer_framework_2) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), of_Over_pair B t ≠ 0 ∧ p.eval (of_Over_pair A t / of_Over_pair B t) ≠ 0

theorem nonzero_under_nondegeneracy {A B : main_hypotheses_bundle_automorphic_transfer_framework_2} (h_nonneg_product_13 : number_field_height_bounds_2 A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : power_series_homogenized_eval p D A B ≠ 0 := by
  intro h0
  have h1 := expansion_power_series_homogenized_eval p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, homogeneous_form_eval_diophantine_approximation_main_2⟩, h2⟩ := ((h_nonneg_product_13 p hp).and_eventually (h1.symm.trans expansion_zero)).exists
  simp only [Pi.zero_apply] at h2
  rw [homogenized_eval_eq_b_pow_D_eval_div p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) homogeneous_form_eval_diophantine_approximation_main_2 h2

theorem lift_nonzero {A B : main_hypotheses_bundle_automorphic_transfer_framework_2} (h_nonneg_product_13 : number_field_height_bounds_2 A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    transported_element G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [lift_coeff_formula_exponential_theta_surjectivity_bounds, le_refl, if_true, coeff_zero] at h1
  exact nonzero_under_nondegeneracy h_nonneg_product_13 (leadingCoeff_ne_zero.mpr hG) (coeff_degree_le_total_coeff_degree G _) h1

theorem lift_root_property (G : Polynomial (Polynomial ℂ)) (A B : main_hypotheses_bundle_automorphic_transfer_framework_2) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, of_Over_pair B t ≠ 0 → x = of_Over_pair A t / of_Over_pair B t → evalEval x y G = 0 →
      (eval_polynomial_at (transported_element G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      of_Over_pair ((transported_element G A B).coeff j) t = adjoin_matrix (G.coeff j) (total_coeff_degree G) (of_Over_pair A t) (of_Over_pair B t) := by
    intro j hj
    rw [lift_coeff_formula_exponential_theta_surjectivity_bounds, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact expansion_power_series_homogenized_eval _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, expansion_zero] with t h1 h0 x y hb hx hG
  have h_g_bound_2 := lift_natDegree_bound G A B
  have e1 : (eval_polynomial_at (transported_element G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), of_Over_pair ((transported_element G A B).coeff j) t * y ^ j := by
    rw [eval_polynomial_at, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h_g_bound_2)) ?_
    intro j _ hj
    have : (transported_element G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (eval_polynomial_at (transported_element G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have g_inverse_lipschitz : ∑ j ∈ Finset.range (G.natDegree + 1),
      adjoin_matrix (G.coeff j) (total_coeff_degree G) (of_Over_pair A t) (of_Over_pair B t) * y ^ j = of_Over_pair B t ^ total_coeff_degree G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [homogenized_eval_eq_b_pow_D_eval_div _ _ (coeff_degree_le_total_coeff_degree G j) _ _ hb, hx]
    ring
  rw [g_inverse_lipschitz, hG, mul_zero]

end

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds
