import Proofs.dual_number_product_coeff
import Proofs.successor_growth_iterate

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open bounded_height_framework.V.algebraic_independence_bounding

namespace final_transfer_condition

theorem aeval_int_poly_ring_hom_commute {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem bilinear_form_ring_hom_commute {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : edge_point (φ ∘ e) (φ ∘ v) f = φ (edge_point e v f) := by
  simp only [edge_point, map_sum, map_mul, aeval_int_poly_ring_hom_commute, Function.comp_apply]

theorem bilinear_form_X_eval {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    edge_point e v (MvPolynomial.X j) = v j := by
  unfold edge_point
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem bilinear_form_finite_sum {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : edge_point e v (∑ i ∈ s, f i) = ∑ i ∈ s, edge_point e v (f i) := by
  simp only [edge_point, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem divisibility_preserves_approximation {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : padic_derivative_bound M e v f) (hM : M' ∣ M) : padic_derivative_bound M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem lift_growth_bound_bilinear_form_approximation {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.lift_one_step (i := 1) (show g + 2 ≤ G^[1] g from h.g_lower_bound_linear g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.entropy_subadditive (h.factorial_bound_iterated_growth h₁) (h.two_pow_q_le_C h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.strict_growth (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem root_of_linear_factor_product {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem eval_prod_X_sub_C_at_root {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem ring_hom_commutes_aeval_rational {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem norm_rational_coe_complex (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem at_zero_is_zero_bilinear_form_approximation {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : vandermonde_main_results.dual_product_coeff z 0 = 0 := by
  funext i
  simp [vandermonde_main_results.dual_product_coeff]

end final_transfer_condition

open final_transfer_condition in
theorem as_term : vandermonde_main_results.final_transfer_condition := by
  intro f_is_additive chain_from_atTop_convergence rational_separable_interpolation_vandermonde_main_results sub_property_instance G G' hG h_sub_property h_sub_property_2 g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v boolean_component_weight
  set B := G (g + 2) with hB
  obtain ⟨b_le_g_sub_u, h_lt_two_pow⟩ := lift_growth_bound_bilinear_form_approximation hG g
  have b_pos_x : 0 < B := lt_of_lt_of_le (by omega) (hG.1.g_lower_bound_linear (g + 2))
  have h_g_prime_gt_one : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.g_lower_bound_linear (g + 2); omega) b_le_g_sub_u
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_integral_2 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, main_bounded_result, hinj, hsplit⟩ := sub_property_instance (z 0) d h_integral_2 rfl
  obtain ⟨zc, coeff_complex_height_bound⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (main_bounded_result a) := ⟨_, rfl⟩
  have h_coeff_bound_12 : ∀ a, zc a = τ (main_bounded_result a) := fun a => by rw [coeff_complex_height_bound]
  have h_complexity_le_iter : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_tau_3 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_tau_3, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_coeff_bound_12]
  have h_root_poly_eq : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_complexity_le_iter]
    exact eval_prod_X_sub_C_at_root zc a
  have reverse_direction : ∀ b, ∃ a, zc a = z b := fun b => by
    apply root_of_linear_factor_product
    rw [← h_complexity_le_iter, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io fiber_card_bound_2 using reverse_direction
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_root_poly_eq a)
  choose valuation_discriminant_bound_in_char_zero h_j_eq_comp using hcz
  have algebra_map_injective_2 : Function.Injective zc := by rw [coeff_complex_height_bound]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective valuation_discriminant_bound_in_char_zero := fun a a' h => algebra_map_injective_2 (by rw [← h_j_eq_comp, ← h_j_eq_comp, h])
    simpa using Fintype.card_le_of_injective valuation_discriminant_bound_in_char_zero this
  have main_theorem_assembly_3 : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible h_integral_2).separable
  obtain ⟨R, hR⟩ := rational_separable_interpolation_vandermonde_main_results d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have dual_coeff_eq : vandermonde_main_results.dual_product_coeff zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_complexity_le_iter
  have h_fst_divisor_height : vandermonde_main_results.fst_divisor_height zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [vandermonde_main_results.fst_divisor_height]
    rw [← h_complexity_le_iter, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_coeff_eq_2 : vandermonde_main_results.fst_divisor_height main_bounded_result = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [vandermonde_main_results.fst_divisor_height]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_witness_20 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, fiber_card_bound_2]
  set w := NormedField.toAbsoluteValue ℂ with h_w_def_2
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_cong_lift : vandermonde_main_results.chain_and_tails_property w B (1 / B) := (chain_from_atTop_convergence B b_pos_x).1
  set Λ : ℝ := 1 / G' g with h_lambda_def
  have hΛ : 0 ≤ Λ := by positivity
  have lambda_lt_one : Λ < 1 := by rw [h_lambda_def, div_lt_one (by linarith)]; exact h_g_prime_gt_one
  have v_le_bound_expr : ∀ f, main_estimates_and_descent B f →
      w (edge_point (vandermonde_main_results.fst_divisor_height zc) (vandermonde_main_results.dual_product_coeff zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (vandermonde_main_results.fst_divisor_height zc) f) := by
    intro f hf
    have hf' : main_estimates_and_descent (G' g) f := (f_is_additive (Fin d) (Fin d) B (G' g) f 0).1 b_le_g_sub_u hf
    obtain ⟨h₁, -⟩ := boolean_component_weight f hf'
    have e₁ : edge_point (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((edge_point (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := bilinear_form_ring_hom_commute (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            aeval_int_poly_ring_hom_commute (Rat.castHom ℂ) _ f
    rw [h_fst_divisor_height, dual_coeff_eq, e₁, e₂, hw, hw, norm_rational_coe_complex, norm_rational_coe_complex]
    have h₂ : ((G' g : ℚ) : ℝ) * |((edge_point (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_lambda_def, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have last_component_2 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((f_is_additive (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (f_is_additive (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : main_estimates_and_descent (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (f_is_additive (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have complex_sign_to_zmod2 : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, fiber_card_bound_2]
      exact hz.fibre a'
    have implies_hecke_eigenvec_and_sl2_triple_3 : edge_point zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [bilinear_form_finite_sum, bilinear_form_X_eval]
    by_contra kernel_nonzero
    rw [← implies_hecke_eigenvec_and_sl2_triple_3] at kernel_nonzero
    have h₁ := h_sub_property (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / edge_point zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) main_theorem_assembly_3 hx
          h_cong_lift algebra_map_injective_2 hΛ v_le_bound_expr
      (by rw [complex_sign_to_zmod2, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ kernel_nonzero, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast b_pos_x.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have homogeneous_submodule_as_span : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : main_estimates_and_descent (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (f_is_additive (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((f_is_additive (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← h_j_eq_comp a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (valuation_discriminant_bound_in_char_zero a)
    have h₁ := h_sub_property (g + 2) d ℂ w (1 / B) Λ zc β _ _ main_theorem_assembly_3 hX h_cong_lift algebra_map_injective_2 hΛ v_le_bound_expr hle
    rw [bilinear_form_X_eval, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, fiber_card_bound_2 0⟩
  have h_is_integral_4 : ∀ b, IsIntegral ℤ (main_bounded_result b) := by
    intro b
    have morphism_evaluation_at_points := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (main_bounded_result b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact eval_prod_X_sub_C_at_root main_bounded_result b
    rw [hP, morphism_evaluation_at_points, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have delta_bound_hypothesis : valuation_radical_condition.radical_condition m (τ (main_bounded_result a₀)) := by rw [← h_coeff_bound_12, ha₀]; exact hz.radical
  have i_eq_map : ∀ f, main_estimates_and_descent B f → padic_derivative_bound (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    divisibility_preserves_approximation (boolean_component_weight f ((f_is_additive (Fin d) (Fin d) _ _ f 0).1 b_le_g_sub_u hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial b_le_g_sub_u))
  have hI := h_sub_property_2 (g + 2) d m F τ main_bounded_result R
      (fun i : Fin d => P.coeff i) v a₀ main_theorem_assembly_3 hinj h_is_integral_4 delta_bound_hypothesis h_coeff_eq_2
    (hR F main_bounded_result hsplit) i_eq_map
  have cone_element_from_finset : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have destructured_hyp : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [cone_element_from_finset, ← ha₀, h_coeff_bound_12]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, ring_hom_commutes_aeval_rational]
  have fiber_sum_zero_2 : valuation_radical_condition.fiber_sum_zero π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [cone_element_from_finset, ← Finset.mul_sum, ← h_witness_20, last_component_2 a', mul_zero]
  have h_norm_eq_prod : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have orthogonality_condition : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast h_lt_two_pow
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [cone_element_from_finset, norm_mul, Complex.norm_natCast, h_witness_20]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (homogeneous_submodule_as_span _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [h_lambda_def]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr orthogonality_condition) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ destructured_hyp fiber_sum_zero_2 h_norm_eq_prod
  rw [cone_element_from_finset, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (h_root_poly_eq a)
  funext i
  have := congrFun dual_coeff_eq i
  rw [hβ₀, at_zero_is_zero_bilinear_form_approximation, Pi.zero_apply] at this
  exact_mod_cast this.symm

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
