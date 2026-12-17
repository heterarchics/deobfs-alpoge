import Proofs.separation_variable_elimination
import Proofs.bilinear_form_approximation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results

namespace polynomial_evaluation_identities

theorem aeval_linear_combination_polynomial_evaluation_identities {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem eval_mul_constant_scales_evaluation {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    edge_point e v (MvPolynomial.C k * f) = (k : A) * edge_point e v f := by
  unfold edge_point
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem eval_linear_combination_of_variables {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    edge_point y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.bilinear_form_finite_sum]
  simp only [eval_mul_constant_scales_evaluation, minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.bilinear_form_X_eval]

theorem sum_fibering_by_index_map {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem kronecker_delta_sum_polynomial_evaluation_identities {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end polynomial_evaluation_identities

open polynomial_evaluation_identities in
theorem alias_sum_fibering_by_index_map : polynomial_evaluation_identities := by
  intro chain_from_atTop_convergence rational_separable_interpolation_vandermonde_main_results sub_property_instance h_sub_property_2 B c d n m Φ π z ξ hnB hc det_bound_divisibility hz hd v boolean_component_weight
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have b_pos_x : 0 < B := by omega
  have abs_norm_pos_2 : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero abs_norm_pos_2.ne' (pow_ne_zero _ b_pos_x.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_integral_2 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, main_bounded_result, hinj, hsplit⟩ := sub_property_instance (z 0) d h_integral_2 hd
  obtain ⟨zc, coeff_complex_height_bound⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (main_bounded_result a) := ⟨_, rfl⟩
  have h_coeff_bound_12 : ∀ a, zc a = τ (main_bounded_result a) := fun a => by rw [coeff_complex_height_bound]
  have h_complexity_le_iter : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_tau_3 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_tau_3, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_coeff_bound_12]
  have h_root_poly_eq : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_complexity_le_iter]
    exact minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.eval_prod_X_sub_C_at_root zc a
  have reverse_direction : ∀ b, ∃ a, zc a = z b := fun b => by
    apply minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.root_of_linear_factor_product
    rw [← h_complexity_le_iter, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io fiber_card_bound_2 using reverse_direction
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_root_poly_eq a)
  choose valuation_discriminant_bound_in_char_zero h_j_eq_comp using hcz
  have algebra_map_injective_2 : Function.Injective zc := by rw [coeff_complex_height_bound]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective valuation_discriminant_bound_in_char_zero := fun a a' h => algebra_map_injective_2 (by rw [← h_j_eq_comp, ← h_j_eq_comp, h])
    simpa using Fintype.card_le_of_injective valuation_discriminant_bound_in_char_zero this
  have d_le_b : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible h_integral_2).separable
  obtain ⟨R, hR⟩ := rational_separable_interpolation_vandermonde_main_results d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have dual_coeff_eq : dual_product_coeff zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_complexity_le_iter
  have h_fst_divisor_height : fst_divisor_height zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [fst_divisor_height]
    rw [← h_complexity_le_iter, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_coeff_eq_2 : fst_divisor_height main_bounded_result = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [fst_divisor_height]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_witness_20 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, fiber_card_bound_2]
  set w := NormedField.toAbsoluteValue ℂ with h_w_def_2
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_cong_lift : chain_and_tails_property w B (1 / B) := (chain_from_atTop_convergence B b_pos_x).1
  set Λ : ℝ := 1 / c with h_lambda_def
  have hΛ : 0 ≤ Λ := by positivity
  have lambda_lt_one : Λ < 1 := by rw [h_lambda_def, div_lt_one (by linarith)]; exact hcR
  have v_le_bound_expr : ∀ i, w (edge_point (fst_divisor_height zc) (dual_product_coeff zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (fst_divisor_height zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := boolean_component_weight i
    have e₁ : edge_point (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((edge_point (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.bilinear_form_ring_hom_commute (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.aeval_int_poly_ring_hom_commute (Rat.castHom ℂ) _ (ξ i)
    rw [h_fst_divisor_height, dual_coeff_eq, e₁, e₂, hw, hw, minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.norm_rational_coe_complex,
        minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.norm_rational_coe_complex]
    have h₂ : ((c : ℚ) : ℝ) * |((edge_point (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_lambda_def, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have last_component_2 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with h_lam_exists
    have is_homogeneous_2 : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [h_lam_exists, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have complex_sign_to_zmod2 : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [aeval_linear_combination_polynomial_evaluation_identities, h_lam_exists, ← sum_fibering_by_index_map S io zc]
      simp only [fiber_card_bound_2]
      exact hz.fibre a'
    have implies_hecke_eigenvec_and_sl2_triple_3 : edge_point zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [eval_linear_combination_of_variables, h_lam_exists, ← sum_fibering_by_index_map S io β]
    by_contra kernel_nonzero
    rw [← implies_hecke_eigenvec_and_sl2_triple_3] at kernel_nonzero
    have h₁ := det_bound_divisibility.2 lam is_homogeneous_2 ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / edge_point zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) h_cong_lift algebra_map_injective_2 hΛ v_le_bound_expr
      (by rw [complex_sign_to_zmod2, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ kernel_nonzero, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast b_pos_x.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have homogeneous_submodule_as_span : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have is_homogeneous_2 : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [aeval_linear_combination_polynomial_evaluation_identities, kronecker_delta_sum_polynomial_evaluation_identities, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← h_j_eq_comp a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (valuation_discriminant_bound_in_char_zero a)
    have h₁ := det_bound_divisibility.2 (fun b => if b = a then (1 : ℤ) else 0) is_homogeneous_2 ℂ w
        (1 / B) Λ zc β _ h_cong_lift algebra_map_injective_2 hΛ v_le_bound_expr hle
    rw [eval_linear_combination_of_variables, kronecker_delta_sum_polynomial_evaluation_identities, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, fiber_card_bound_2 0⟩
  have h_is_integral_4 : ∀ b, IsIntegral ℤ (main_bounded_result b) := by
    intro b
    have morphism_evaluation_at_points := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (main_bounded_result b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.eval_prod_X_sub_C_at_root main_bounded_result b
    rw [hP, morphism_evaluation_at_points, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have delta_bound_hypothesis : valuation_radical_condition.radical_condition m (τ (main_bounded_result a₀)) := by rw [← h_coeff_bound_12, ha₀]; exact hz.radical
  have h_det_eq_3 : variable_covering_condition B 1 ξ := ⟨det_bound_divisibility.1, fun lam hl => det_bound_divisibility.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := h_sub_property_2 B d m F Φ τ main_bounded_result R
      (fun i : Fin d => P.coeff i) v a₀ ξ d_le_b h_det_eq_3 hinj h_is_integral_4 delta_bound_hypothesis h_coeff_eq_2
    (hR F main_bounded_result hsplit) fun i => (boolean_component_weight i).2
  have cone_element_from_finset : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have destructured_hyp : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [cone_element_from_finset, ← ha₀, h_coeff_bound_12]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.ring_hom_commutes_aeval_rational]
  have fiber_sum_zero_2 : valuation_radical_condition.fiber_sum_zero π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [cone_element_from_finset, ← Finset.mul_sum, ← h_witness_20, last_component_2 a', mul_zero]
  have h_norm_eq_prod : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have orthogonality_condition : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [cone_element_from_finset, norm_mul, Complex.norm_natCast, h_witness_20]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (homogeneous_submodule_as_span _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [h_lambda_def]; ring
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
  rw [hβ₀, minimal_poly_height_bounds.vandermonde_main_results.final_transfer_condition.at_zero_is_zero_bilinear_form_approximation, Pi.zero_apply] at this
  exact_mod_cast this.symm

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
