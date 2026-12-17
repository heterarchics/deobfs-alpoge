module
public import Proofs.growth_function_iterates
public import Proofs.mv_polynomial_l1_norm
public import Proofs.log_height_sum_bound_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (property_monotone_degree_transcendence_basis_existence_3_3 field_val_agrees_with_phi valuation_val_mul valuation_val_aeval)

namespace aeval_evaluation_and_growth_bounds

theorem option_eval2_eq_aeval {σ F : Type} [Field F] (w : σ → F) (y : F) (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_nonzero_for_alg_independent {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hc
  have h₀ : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 := hy (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h₀.trans (map_zero _).symm)

theorem growing_fn_iterate_99_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') {g M n : ℕ} (hn : n ≤ a) (hM : M + 1 ≤ a) :
    (M + 1) * G^[4] g * (n + 1) ≤ G' g := by
  have hG := hS.1
  have a1 : 4 * ((M + 1) * G^[4] g + (M + 1) + G^[4] g + 1) ≤ G^[5] g :=
    hG.iterate_bound_sum_product (by omega) (Nat.le_add_left _ _)
  have h_digit_weighted : (M + 1) * G^[4] g ≤ G^[5] g := by omega
  have h5 : n + 1 ≤ a + G^[5] g := by have := hG.iterate_g_sum_bound 5 g; omega
  have a2 : 4 * ((M + 1) * G^[4] g * (n + 1) + (M + 1) * G^[4] g + (n + 1) + 1) ≤ G^[6] g :=
    hG.iterate_bound_sum_product (h_digit_weighted.trans (Nat.le_add_left _ _)) h5
  have a2' : (M + 1) * G^[4] g * (n + 1) ≤ G^[6] g := by omega
  exact a2'.trans (hS.le (by norm_num) le_rfl)

end aeval_evaluation_and_growth_bounds

open aeval_evaluation_and_growth_bounds in
theorem weighted_sum_change_implies_potential_properties : transcendence_degree_height_bounds.aeval_evaluation_and_growth_bounds := by
  intro a G G' hS g P T f hT hP hf hind F _ _ z hz
  classical
  have hG := hS.1
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with h_def_4
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := hG.height_closed_under_ring_ops ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => hS.le hi le_rfl
  have hgi : ∀ i, g ≤ G^[i] g := fun i => hG.iterate_growth_lower_bound_field_lifting_and_implicit_function i g
  have h_g_dominates : g ≤ G g := by simpa using hgi 1
  have hmem : ∀ i, i ≤ 99 → ∀ x, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz _ (property_monotone_degree_transcendence_basis_existence_3_3 (hle i hi) hx)
  have sigma_zero_result : bounded_dependence_with_constant (G g) (P.x ∘ T) (f 0)⁻¹ := (am g (f 0) (f 0) (hf 0) (hf 0)).2.2.2.1
  have hr : ∀ l, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (r l) := fun l => by
    have := (am (G g) (f l.succ) (f 0)⁻¹ (property_monotone_degree_transcendence_basis_existence_3_3 h_g_dominates (hf l.succ)) sigma_zero_result).2.1
    simpa [h_def_4, div_eq_mul_inv] using this
  have hbasis : IsTranscendenceBasis ℚ r :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hT.1.cardinalMk_eq_trdeg.symm.le
  have halg : ∀ x : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) x := fun x => by
    haveI := hbasis.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.1
    exact (by omega : P.n ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_z_nonzero : z.val 0 = 0 := by rw [field_val_agrees_with_phi z z.A.zero_mem]; exact map_zero z.φ
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  set w : Fin P.n → F := z.val ∘ r with h_w_def_2
  have hypothesis_name : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    intro b
    have hxb : bounded_dependence_with_constant (G^[3] g) r (P.x b) :=
      law.base (G^[2] g) (Fin P.n) r (P.x b) hind hr (property_monotone_degree_transcendence_basis_existence_3_3 (hgi 2) (hP.2.2.1 b)) (halg _)
    obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_nonneg_7⟩ := hxb
    set R := optionEquivLeft ℤ (Fin P.n) H with r_def
    have hRb : bounded_univariate_poly_of_mv (G^[3] g) R := gheight_optionEquivLeft h_second_component_11
    have r_nonneg : R ≠ 0 := fun h => h_alg_indep_apply ((optionEquivLeft ℤ (Fin P.n)).injective (h.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      exact r_nonneg (Polynomial.ext fun k => by simp [cubic_diophantine_bound_for_helper_fn k])
    have hq : bounded_rational_expression (G^[3] g) r (aeval r (R.coeff k)) := by
      have house_one_le_one_house_function_and_theta_polynomials : main_estimates_and_descent (G^[3] g) (1 : MvPolynomial (Fin P.n) ℤ) := by
        have := vgt_constant (σ := Fin P.n) (g := G^[3] g) (m := 1) (by simpa using Nat.one_le_two_pow)
        simpa using this
      exact ⟨R.coeff k, 1, hRb.2 k, house_one_le_one_house_function_and_theta_polynomials, by simp, by simp⟩
    have hermitian_matrix_eq : bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (aeval r (R.coeff k)) :=
      law.quot (G^[3] g) (Fin P.n) r _ hcard (fun l => property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_monotone_field_jacobian_criterion_main (by norm_num) le_rfl)
        (hr l)) hq
    have hc0 := aeval_nonzero_for_alg_independent hind hk
    have hcz := hG.valuation_nonzero_on_units_height_bound_algebraic_independence_2 hT.1.1 (hle 5 (by norm_num)) hz hermitian_matrix_eq hc0
    have r_le_a_prime : ∀ l, r l ∈ z.A := fun l => hmem 2 (by norm_num) _ (hr l)
    obtain ⟨-, h_s_c_ne_zero⟩ := valuation_val_aeval z r r_le_a_prime (R.coeff k)
    have h_deg : ∃ k, aeval w (R.coeff k) ≠ 0 := by
      refine ⟨k, ?_⟩
      intro h0
      have : z.val (aeval r (R.coeff k)) = 0 := by rw [h_s_c_ne_zero]; exact h0
      rw [this, zero_mul] at hcz
      exact zero_ne_one hcz
    have h_elim_in_set : ∀ o : Option (Fin P.n), o.elim (P.x b) r ∈ z.A := by
      rintro (_ | l)
      · exact hmem 0 (by norm_num) _ (hP.2.2.1 b)
      · exact r_le_a_prime l
    have h_sum_elim_eq : (fun o : Option (Fin P.n) => z.val (o.elim (P.x b) r)) = fun o => o.elim (z.val (P.x b)) w := by
      funext o
      cases o <;> rfl
    have bounded_integral_power_and_root : R.eval₂ (aeval w).toRingHom (z.val (P.x b)) = 0 := by
      rw [option_eval2_eq_aeval, ← h_sum_elim_eq]
      obtain ⟨-, boolean_component_weight⟩ := valuation_val_aeval z (fun o : Option (Fin P.n) => o.elim (P.x b) r) h_elim_in_set H
      rw [← boolean_component_weight, h_nonneg_7, h_z_nonzero]
    have h := hG.root (G^[3] g) F (Fin P.n) w (z.val (P.x b)) R hRb h_deg bounded_integral_power_and_root
    have h_implication_3 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
    simp only [diophantine_approximation_height_bounds.ht, ← Finset.sum_div] at h
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ (z.val (P.x b)) ≤ G (G^[3] g) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
        rw [show G (G^[3] g) = G^[4] g from rfl]
        field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (z.val ∘ f) := fun l => by
    by_cases h0 : f 0 = 0
    · have : w l = 0 := by simp [h_w_def_2, h_def_4, h0, h_z_nonzero]
      rw [this, logHeight₁_zero]
      exact logHeight_nonneg _
    · have rational_in_zmultiples_implies_zero := hG.valuation_nonzero_on_units_height_bound_algebraic_independence_2 hT.1.1 (hle 1 (by norm_num)) hz (hf 0) h0
      have hfA : ∀ i, f i ∈ z.A := fun i => hmem 0 (by norm_num) _ (hf i)
      have h_inv_f_in_a : (f 0)⁻¹ ∈ z.A := hmem 1 (by norm_num) _ sigma_zero_result
      have hq : w l = z.val (f l.succ) / z.val (f 0) := by
        simp only [h_w_def_2, h_def_4, Function.comp_apply, div_eq_mul_inv]
        rw [valuation_val_mul z (hfA l.succ) h_inv_f_in_a, eq_inv_of_mul_eq_one_right rational_in_zmultiples_implies_zero]
      rw [hq, logHeight₁_div_eq_logHeight]
      have he : ![z.val (f l.succ), z.val (f 0)] = (z.val ∘ f) ∘ ![l.succ, 0] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ P.n * logHeight (z.val ∘ f) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin P.n, logHeight (z.val ∘ f) := Finset.sum_le_sum fun l _ => hw l
      _ = P.n * logHeight (z.val ∘ f) := by simp
  set partial_sum_of_derivative_norms := logHeight (z.val ∘ f)
  set d : ℝ := (finrank ℚ F : ℝ)
  have h_def_3 : 0 ≤ partial_sum_of_derivative_norms := logHeight_nonneg _
  have h_implication_3 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
  have house_one_le_one_house_function_and_theta_polynomials : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (d + P.n * partial_sum_of_derivative_norms) := fun b =>
    (hypothesis_name b).trans (mul_le_mul_of_nonneg_left (by linarith) h_implication_3)
  have h_sum_bound_8 : logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * partial_sum_of_derivative_norms)) := by
    calc logHeight (z.val ∘ P.x) ≤ ∑ b, logHeight₁ (z.val (P.x b)) := bounded_height_framework.V.main_estimates_and_descent.log_height_le_sum_log_height_one_height_bounds_valuations _
      _ ≤ ∑ _b : Fin (P.M + 1), G^[4] g * (d + P.n * partial_sum_of_derivative_norms) := Finset.sum_le_sum fun b _ => house_one_le_one_house_function_and_theta_polynomials b
      _ = (P.M + 1) * (G^[4] g * (d + P.n * partial_sum_of_derivative_norms)) := by simp
  have hc_le_n := growing_fn_iterate_99_bound hS hT.2.1 hT.2.2 (g := g)
  have hC : ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) ≤ G' g := by exact_mod_cast hc_le_n
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have omega1_relation : (0 : ℝ) ≤ P.M + 1 := by positivity
  have d_le_h : 0 ≤ d + partial_sum_of_derivative_norms := by linarith
  calc logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * partial_sum_of_derivative_norms)) := h_sum_bound_8
    _ ≤ ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) * (d + partial_sum_of_derivative_norms) := by
      have : d + P.n * partial_sum_of_derivative_norms ≤ (P.n + 1) * (d + partial_sum_of_derivative_norms) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg omega1_relation h_implication_3)
      nlinarith
    _ ≤ G' g * (d + partial_sum_of_derivative_norms) := mul_le_mul_of_nonneg_right hC d_le_h

end bounded_height_framework.transcendence_degree_height_bounds
