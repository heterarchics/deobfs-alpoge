import Proofs.log_height_polynomial
import Proofs.logheight_bound_diophantine
import Proofs.lift_growth_bounds_2

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup.weighted_family NumberField Height Module diophantine_approximation_height_bounds
open Fintype (card)

namespace mv_poly_derivations_coefficient_bounds

theorem h_vanishes_on_U (shift_span_pair_third : finite_place_evaluation) {G G' : ℕ → ℕ} (hL : Lift G G') (hQ : height_bound_from_witness G)
    (hT : auxiliary_vector_height_bound G) {g : ℕ} {ι κ μ ν F : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [Field F] [NumberField F] (D : matrix_step_function_data_structure ι κ μ ν F) (hcard : card ι + card κ + card μ + card ν ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ bounded_height_number_field_structure g (D.p j k))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i) ∧ bounded_height_number_field_structure g (D.f i).1 ∧
      bounded_height_number_field_structure g (D.f i).2)
    (total_coeff_degree : finrank ℚ F ≤ g) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) :
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → bounded_height_number_field_structure g r → aeval D.y r = 0 →
        one_point_from_gamma D.y v r = 0) ∧
      ((∃ a b, v a * D.y b ≠ D.y a * v b) ∨ logHeight D.y ≤ G' g) ∧
      (∀ i, aeval D.y (D.f i).2 ≠ 0 → one_point_from_gamma D.y v (D.f i).1 * aeval D.y (D.f i).2 ≠
          aeval D.y (D.f i).1 * one_point_from_gamma D.y v (D.f i).2 ∨
        ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G' g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (log_height_one w D.y v (b w) (fun j => D.p j (k w j)) D.e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
              chart_data_matrix_quadratic_forms.cone_height w) + Real.log |(discr F : ℝ)| + logHeight D.y / (g + 1) + G' g := by
  obtain ⟨wronskian_valuation_bounds, inv_g_succ_le_one, h_growth_bound_20, closure_under_add, mul_closed⟩ := height_one_set hL g
  set g' := (g + 1) ^ 5 * G g with hg'
  have hι : card ι ≤ g := by omega
  have hg1 : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨D.b₀⟩) hι
  have hgg' : g ≤ g' := (Nat.le_succ g).trans inv_g_succ_le_one
  have hom := D.num_den_homogeneous (fun j k => (hp j k).1) fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hpb : ∀ i, bounded_height_number_field_structure g (D.f i).1 ∧ bounded_height_number_field_structure g (D.f i).2 := fun i => ⟨(hf i).2.2.1, (hf i).2.2.2⟩
  have hrel : ∀ l, bounded_height_number_field_structure g' (D.rel l) := fun l => poly_degree_monotone_algebraic_independence_bounding inv_g_succ_le_one (D.relation_divisibility_increment hg1 hp hpb l)
  have h_case : card D.T ≤ g' := (D.card_fintype_le_r hcard).trans h_growth_bound_20
  obtain ⟨V, hV1, hV2, hV3⟩ := hT g' D.T F D.x h_case (total_coeff_degree.trans hgg') D.eval_ratio_nonzero
  have h_g_le_g_prime : (G g' : ℝ) ≤ G' g := by exact_mod_cast (Nat.le_succ _).trans closure_under_add
  refine ⟨D.v V, fun r m hr hb h0 => D.valuation_vanishing_homogeneous V hV1 hr (poly_degree_monotone_algebraic_independence_bounding hgg' hb) h0, ?_, ?_, ?_⟩
  · by_cases kernel_nonzero : ∃ a, D.v_aux V a ≠ 0
    · obtain ⟨a, ha⟩ := kernel_nonzero
      left
      refine ⟨a, D.b₀, ?_⟩
      have cons_le_sum_pairs : D.v V D.b₀ = 0 := by
        show D.y D.b₀ * D.v_aux V D.b₀ = 0
        rw [D.v_of_base_element_zero hom V hV1 hrel, mul_zero]
      rw [cons_le_sum_pairs, mul_zero]
      exact mul_ne_zero (mul_ne_zero D.hb₀ ha) D.hb₀
    · right
      push_neg at kernel_nonzero
      have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast total_coeff_degree
      have hypotheses_imply_all_satisfying : ∀ a, logHeight₁ (D.t a) ≤ g * G g' := fun a => by
        by_cases hya : D.y a = 0
        · rw [D.t_pointwise, hya, zero_div, logHeight₁_zero]
          positivity
        · have h := hV2 (D.ratio_def a hya)
          rw [← D.derivative_nonzero_index_eq_substitution V a hya, kernel_nonzero a] at h
          rcases h with h | h
          · exact absurd rfl h
          · rw [D.eval_T_from_nonzero_eq_t] at h
            have h_approx_bound_16 : 0 ≤ ht (D.t a) := by
              unfold ht
              exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
            rw [logHeight1_eq_finrank_mul_ht]
            calc (finrank ℚ F : ℝ) * ht (D.t a) ≤ g * ht (D.t a) := mul_le_mul_of_nonneg_right hd' h_approx_bound_16
              _ ≤ g * G g' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      have hsum : ∑ a, logHeight₁ (D.t a) ≤ card ι * (g * G g') := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hypotheses_imply_all_satisfying a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact h
      have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
      have hfin : ((g * g * G g' : ℕ) : ℝ) ≤ G' g := by exact_mod_cast mul_closed
      push_cast at hfin
      rw [← D.scaled_t_equals_y, logHeight_smul_eq_logHeight _ D.hb₀]
      refine (log_height_sum_bound_auxiliary_vanishing_and_main_results _).trans (hsum.trans ?_)
      calc (card ι : ℝ) * (g * G g') ≤ g * (g * G g') := mul_le_mul_of_nonneg_right hι' (by positivity)
        _ = g * g * G g' := by ring
        _ ≤ G' g := hfin
  · intro i norm_inv_two_i_complex_le_one
    by_cases hi1 : aeval D.y (D.f i).1 = 0
    · right
      rw [hi1, zero_div]
      unfold ht
      rw [logHeight₁_zero, zero_div]
      positivity
    · rcases hV2 ⟨.inr (.inr i), hi1, norm_inv_two_i_complex_le_one⟩ with h | h
      · left
        have htan := D.matrix_extension hom V hV1 hrel ⟨.inr (.inr i), hi1, norm_inv_two_i_complex_le_one⟩
        intro heq
        apply h
        rw [htan]
        change (one_point_from_gamma D.y (D.v V) (D.f i).1 * aeval D.y (D.f i).2 -
          aeval D.y (D.f i).1 * one_point_from_gamma D.y (D.v V) (D.f i).2) / aeval D.y (D.f i).2 ^ 2 = 0
        rw [heq, sub_self, zero_div]
      · right
        change ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G g' at h
        exact h.trans h_g_le_g_prime
  · intro b k hb hk size
    by_cases kernel_nonzero : ∃ a, D.v_aux V a ≠ 0
    · obtain ⟨hS, a', b', hle⟩ := D.log_sum_bounds_three_variables shift_span_pair_third hom (fun j k => (hp j k).1) V hV1 hrel hD kernel_nonzero b k hb hk
      refine ⟨hS, ?_⟩
      change ∑ w : InfinitePlace F, (w.mult : ℝ) * D.integer_mv_polynomial_norm V b k w.1 +
        ∑ᶠ w : FinitePlace F, D.integer_mv_polynomial_norm V b k w.1 ≤ _
      have implies_chain_step := hV3 a' b'
      have g_plus_one_le : (G g' : ℝ) + 1 ≤ G' g := by exact_mod_cast closure_under_add
      have hH := D.logheight_sum_bound hom hQ hg1 hp hpb hι total_coeff_degree
      have hN : (card D.T : ℝ) ≤ ((g : ℝ) + 1) ^ 3 := by exact_mod_cast D.card_fintype_le_r hcard
      have h_alg_indep_apply : 0 ≤ logHeight D.y := logHeight_nonneg _
      have h_thousand_le : (1 : ℝ) ≤ G g := by exact_mod_cast wronskian_valuation_bounds
      have hA : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have h_poly_coeff_nonneg : ((g : ℝ) + 1) ≠ 0 := by positivity
      have hgA : (g : ℝ) ≤ (g : ℝ) + 1 := by linarith
      have h_degree_eq_7 : ((g' : ℕ) : ℝ) = ((g : ℝ) + 1) ^ 5 * G g := by
        rw [hg', Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have h_exists_bound : ∑ l, logHeight₁ (D.x l) ≤ ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        refine hH.trans ?_
        have h1 : (card D.T : ℝ) * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) := by gcongr
        linarith [h1, h2, show ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) by ring]
      have he : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_iff h_poly_coeff_nonneg]
        ring
      have padic_val_bound : 1 / ((g : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hA
      have v_le_bound_expr : (∑ l, logHeight₁ (D.x l)) / ((g' : ℝ) + 1) ≤ logHeight D.y / ((g : ℝ) + 1) + 1 := by
        rw [div_le_iff₀ (by positivity), h_degree_eq_7]
        have h3 : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) ≤
            (logHeight D.y / ((g : ℝ) + 1) + 1) * (((g : ℝ) + 1) ^ 5 * G g + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      linarith
    · push_neg at kernel_nonzero
      have frame_derivative_formula : D.v V = 0 := funext fun a => by
        show D.y D.b₀ * D.v_aux V a = 0
        rw [kernel_nonzero a, mul_zero]
      have log_height_upper_bound_height_bounds_and_monotonicity : ∀ w : AbsoluteValue F ℝ, size w = 0 := fun w => by
        show Real.log (log_height_one w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e) = 0
        rw [frame_derivative_formula]
        simp [log_height_one, one_point_from_gamma]
      refine ⟨Set.finite_empty.subset fun w hw => (hw (log_height_upper_bound_height_bounds_and_monotonicity w.1)).elim, ?_⟩
      simp only [log_height_upper_bound_height_bounds_and_monotonicity, mul_zero, Finset.sum_const_zero, finsum_zero, zero_add]
      have h1 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
          chart_data_matrix_quadratic_forms.cone_height w := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
      have h2 : 0 ≤ Real.log |(discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
      have h3 : 0 ≤ logHeight D.y / ((g : ℝ) + 1) := div_nonneg (logHeight_nonneg _) (by positivity)
      have h4 : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith

end mv_poly_derivations_coefficient_bounds

open mv_poly_derivations_coefficient_bounds in
theorem main_theorem_53 : log_bound_finite_support_2 := by
  intro shift_span_pair_third G G' hL hQ hT g ι κ μ ν _ _ _ _ p e f n hcard hp hf F _ _ y total_coeff_degree hy hD
  obtain ⟨b₀, hb₀⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy
  exact h_vanishes_on_U shift_span_pair_third hL hQ hT ⟨p, e, f, n, y, b₀, hb₀⟩ hcard hp hf total_coeff_degree hD

end bounded_height_framework.height_conjecture_bundle
