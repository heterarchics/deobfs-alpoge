import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.valuation_height_main_2
import Proofs.mv_univariate_encoding
import Proofs.eval_adjoin_injectivity
import Proofs.mv_poly_norm_degree
import Proofs.polynomial_norm_estimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.norm_valuation_estimates

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

theorem power_bound_d43 (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((height_bound_definition d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      coefficient_bound_power z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have modular_difference_expression_derivative : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h_deriv_ext_alg_closed : 1 ≤ d := by omega
  have hk : height_bound_definition d ≤ d ^ 14 := by
    unfold height_bound_definition sq_2
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have card_plus_two_le_km : height_bound_definition d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold height_bound_definition sq_2
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have h_is_integral_23 : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have eval_sum_result : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have h_delta_le_gamma : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have h_nu_in_lattice : auxiliary_nat_expression_field_extension_existence_3 z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold auxiliary_nat_expression_field_extension_existence_3
    have h1 : (height_bound_definition d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left card_plus_two_le_km z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : height_bound_definition d + 1 ≤ d ^ 14 := by
      unfold height_bound_definition sq_2
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_delta_le_gamma 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have reduction_coordinate_height_dichotomy : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right h_deriv_ext_alg_closed (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : coefficient_bound_power z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold coefficient_bound_power
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * height_bound_definition d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right h_deriv_ext_alg_closed (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul h_nu_in_lattice (Nat.add_le_add h1 h_nu_in_lattice)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := pow_two_pow_le modular_difference_expression_derivative 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (pow_two_pow_le (h_delta_le_gamma.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have norm_inv_two_complex_le_one : height_bound_definition d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := pow_two_pow_le modular_difference_expression_derivative 14
    have : height_bound_definition d + 1 ≤ 2 ^ (d * 14) := by
      have h_pow_le_3 : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : height_bound_definition d < d ^ 14 := by
        unfold height_bound_definition sq_2
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact pow_two_mono_norm_valuation_estimates this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((height_bound_definition d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        coefficient_bound_power z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul norm_inv_two_complex_le_one (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right h_deriv_ext_alg_closed (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right h_deriv_ext_alg_closed (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right h_deriv_ext_alg_closed (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem degree_fourteen_polynomial_inequality (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + height_bound_definition d ≤ d ^ 43 := by
  have hk : height_bound_definition d ≤ d ^ 14 := by
    unfold height_bound_definition sq_2
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem aeval_bind_one_equals_discriminant_evaluation {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] (lam : Fin 10 → ten_var_poly) (η : Fin 10 → slash_automatic_continuation_factor) :
    aeval η (bind₁ lam discriminant_poly_second_half_variable) = difference_of_lam_evaluations lam η := by
  rw [aeval_bind₁]
  simp [discriminant_poly_second_half_variable, second_half_variable, first_half_variable, difference_of_lam_evaluations, evaluate_lam_second_half, evaluate_lam_first_half]

theorem valuation_quotient_nonneg {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] (v : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (a b : slash_automatic_continuation_factor)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨index_degree, diophantine_approximation_property_holds_integral_extension_auto⟩ := elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.val_equals_phi v hb
  have kernel_nonzero : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.val_equals_phi v kernel_nonzero
  have ha : v a = ((m + index_degree : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, diophantine_approximation_property_holds_integral_extension_auto]; rfl
  rw [hm] at h
  rw [diophantine_approximation_property_holds_integral_extension_auto, ha] at hab
  have h1 : index_degree ≤ m + index_degree := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem ring_hom_kernel_irreducible_factor {M slash_automatic_continuation_factor : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field slash_automatic_continuation_factor] (E : M →+* slash_automatic_continuation_factor) (x : M) (hx : x ≠ 0) (h_poly_comb_prop : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx h_poly_comb_prop
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, h_alg_map_nonzero⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, h_alg_map_nonzero⟩

theorem field_power_simplification {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] (a u v : slash_automatic_continuation_factor) (ratio_le_sum_cross : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end elliptic_torsion_conjecture.X.norm_valuation_estimates

namespace elliptic_torsion_conjecture.X

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E elliptic_torsion_conjecture.X.norm_valuation_estimates

theorem matrix_log_ratio_bound_valuation_height_main : elliptic_torsion_conjecture.X.valuation_shifted_count := by
  intro F _ _ y q z δ ξ lam mu m hδ hS slash_automatic_continuation_factor _ _ η hG w hw theta_nonvanishing_bound h_val_bound_9 h_intro_147 c hc ht ratio_le_sum_cross complex_sign_to_zmod2
  classical
  obtain ⟨hz, hLP, -, hs_component, -⟩ := hS
  obtain ⟨-, hAI, -, card_lower_bound, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mv_coeff_sum (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, h_product_bound_5, h_val_lt_one_9, v_none_eq_x⟩ := bind_composite_bound δ c hδ hc lam hl
  obtain ⟨b, b_ne_zero_x, hb, A, -, hrel⟩ := elliptic_torsion_conjecture.E.polynomial_decomposition_existence_instance z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (discriminant_poly_second_half_variable ^ delta_pow_28 δ)) (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) hs_component hud h_val_lt_one_9 h_product_bound_5 v_none_eq_x
  have h_sum_identity_2 : ∑ i : Fin (height_bound_definition δ + 1), aeval η (b i) * (difference_of_lam_evaluations lam η ^ delta_pow_28 δ) ^ (height_bound_definition δ - i.val) *
      (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, aeval_bind_one_equals_discriminant_evaluation] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [card_lower_bound j (Finset.mem_filter.1 hj).2, mul_zero]
  have h_lin_indep_5 : ∀ i, ∃ b' : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [fin_lt_prefix_10, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using h_lin_indep_5
  set psi_alpha := difference_of_lam_evaluations lam η ^ delta_pow_28 δ with h_u_le_pow13
  set second_projection_is_family := aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)) with h_mul_self_sqrt
  have h_eval_eq_4 : ∀ i, (mvPolynomial_eval_eta z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomial_eval_eta, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ := fun n =>
    if h : n ≤ height_bound_definition δ then b' ⟨height_bound_definition δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ) :=
    ∑ n ∈ Finset.range (height_bound_definition δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have h_coeff_eq_7 : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have h_b_prime_eq_b_prime : ∀ i : Fin (height_bound_definition δ + 1), B' (height_bound_definition δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have h_embed_exists : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := b_ne_zero_x
    intro h
    have h1 := h_coeff_eq_7 (height_bound_definition δ - i.val)
    rw [h, Polynomial.coeff_zero, h_b_prime_eq_b_prime] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have h_sum_bound_23 : second_projection_is_family ^ height_bound_definition δ * (χ.map (mvPolynomial_eval_eta z η).toRingHom).eval (psi_alpha / second_projection_is_family) =
      ∑ n ∈ Finset.range (height_bound_definition δ + 1), (mvPolynomial_eval_eta z η).toRingHom (B' n) * psi_alpha ^ n * second_projection_is_family ^ (height_bound_definition δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact field_power_simplification _ psi_alpha second_projection_is_family ratio_le_sum_cross n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h_sum_eq_2 : ∑ n ∈ Finset.range (height_bound_definition δ + 1),
      (mvPolynomial_eval_eta z η).toRingHom (B' n) * psi_alpha ^ n * second_projection_is_family ^ (height_bound_definition δ - n) =
      ∑ i : Fin (height_bound_definition δ + 1), aeval η (b i) * psi_alpha ^ (height_bound_definition δ - i.val) * second_projection_is_family ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show height_bound_definition δ + 1 - 1 - i.val = height_bound_definition δ - i.val by omega, h_b_prime_eq_b_prime, h_eval_eq_4,
      show height_bound_definition δ - (height_bound_definition δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (mvPolynomial_eval_eta z η).toRingHom).eval (psi_alpha / second_projection_is_family) = 0 := by
    have h := h_sum_bound_23.trans (h_sum_eq_2.trans h_sum_identity_2)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ ratio_le_sum_cross)
  obtain ⟨P, hPirr, h_factor_property, h_kernel_4⟩ := ring_hom_kernel_irreducible_factor
    ((Polynomial.evalRingHom (psi_alpha / second_projection_is_family)).comp (Polynomial.mapRingHom (mvPolynomial_eval_eta z η).toRingHom)) χ h_embed_exists
    (by simpa using hχφ)
  have log_height_comp : (P.map (mvPolynomial_eval_eta z η).toRingHom).eval (psi_alpha / second_projection_is_family) = 0 := by simpa using h_kernel_4
  have lift_injective_2 := alg_indep_implies_eval_injective z η hAI
  have total_coeff_degree_inst : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at log_height_comp
    have h2 : P.coeff 0 = 0 := lift_injective_2 (by rw [map_zero (mvPolynomial_eval_eta z η)]; exact log_height_comp)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let galois_group_representation : MvPolynomial (relation_element_coefficient_valuation_bounds z) ℤ →+* ten_var_poly := (rename (Subtype.val : relation_element_coefficient_valuation_bounds z → Fin 10)).toRingHom
  have h_galois_injective : Function.Injective galois_group_representation := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, galois_group_representation p = rename Subtype.val p := fun p => rfl
  set eigenvector_equation := P.map galois_group_representation with h_eigenvector_eq_2
  have h_coeff_eq_3 : ∀ n, eigenvector_equation.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [h_eigenvector_eq_2, Polynomial.coeff_map]; rfl
  have h_nat_degree_eq_2 : eigenvector_equation.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective h_galois_injective P
  set f := (finSuccEquiv ℤ 10).symm eigenvector_equation with hf_def
  set galois_char_map := (finSuccEquiv ℤ 10).symm (χ.map galois_group_representation) with h_mapped_equiv
  have hff : finSuccEquiv ℤ 10 f = eigenvector_equation := AlgEquiv.apply_symm_apply _ _
  have equiv_map_galois : finSuccEquiv ℤ 10 galois_char_map = χ.map galois_group_representation := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ galois_char_map := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd galois_group_representation h_factor_property)
  have h_ne_zero_2 : galois_char_map ≠ 0 := by
    intro h
    apply h_embed_exists
    apply Polynomial.map_injective galois_group_representation h_galois_injective
    rw [Polynomial.map_zero, ← equiv_map_galois, h, map_zero]
  have coeff_map_formula : ∀ n, (χ.map galois_group_representation).coeff n =
      if h : n ≤ height_bound_definition δ then b ⟨height_bound_definition δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, h_coeff_eq_7]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero galois_group_representation
  have h_total_degree_bound_8 : galois_char_map.totalDegree ≤ δ ^ 43 := by
    apply total_degree_bound_from_coefficients galois_char_map
    intro i hi
    rw [equiv_map_galois, coeff_map_formula] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨height_bound_definition δ - i, by omega⟩).2.1
      have := degree_fourteen_polynomial_inequality δ hδ
      omega
    · exact absurd rfl hi
  have gram_det_to_integrality := elliptic_torsion_conjecture.G.divisor_coefficient_bound_height_bounds_and_derivations_2 (δ ^ 43) f galois_char_map h_ne_zero_2 hdvd h_total_degree_bound_8
  have l1_norm_height_bound : ∀ n, mv_coeff_sum ((χ.map galois_group_representation).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * coefficient_bound_power z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [coeff_map_formula]
    split_ifs with h
    · refine (poly_height_coeff_bound _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact multivariate_polynomial_support_card_bound _ _ (hb _).2.1
    · simp [mv_coeff_sum]
  have h_nat_degree_bound_4 : (χ.map galois_group_representation).natDegree ≤ height_bound_definition δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_map_formula, dif_neg (by omega)]
  have l1_norm_bound : mv_coeff_sum galois_char_map ≤ (height_bound_definition δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * coefficient_bound_power z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [norm_sum_over_range galois_char_map, equiv_map_galois]
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map galois_group_representation).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * coefficient_bound_power z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => l1_norm_height_bound n
      _ = ((χ.map galois_group_representation).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * coefficient_bound_power z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => h_ne_zero_2 (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have total_degree_bound : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => h_ne_zero_2 (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain rational_in_zmultiples_implies_zero hg0
    rw [← hg] at this
    omega
  obtain ⟨n_ne_zero, h_n_pos_2⟩ := exists_rename_eq_of_vars_subset_range theta_nonvanishing_bound (Subtype.val : relation_element_coefficient_valuation_bounds z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := h_val_bound_9.1.1 hj
      simp only [fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor),
      elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) v π → 0 < v (mvPolynomial_eval_eta z η n_ne_zero) → 0 ≤ v (psi_alpha / second_projection_is_family) := by
    intro v π hvp hpos
    have e : mvPolynomial_eval_eta z η n_ne_zero = aeval η theta_nonvanishing_bound := by rw [← h_n_pos_2, mvPolynomial_eval_eta, aeval_rename]; rfl
    rw [e] at hpos
    exact valuation_quotient_nonneg v psi_alpha second_projection_is_family ratio_le_sum_cross (complex_sign_to_zmod2 v π hvp hpos)
  have hcop := valuation_bound_on_root_norm_valuation_estimates z η w hw hAI hfin P hPirr total_coeff_degree_inst (psi_alpha / second_projection_is_family) log_height_comp n_ne_zero hN'
  refine ⟨eigenvector_equation, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [h_coeff_eq_3] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [fin_lt_prefix_10, j.2]
  · intro n hn
    by_cases hc0 : eigenvector_equation.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : eigenvector_equation.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← norm_sum_over_range f]
    refine gram_det_to_integrality.trans ((Nat.mul_le_mul_left _ l1_norm_bound).trans (power_bound_d43 δ z hδ hz))
  · unfold homogeneous_eval_valuation_height_main
    rw [h_nat_degree_eq_2]
    have h1 : second_projection_is_family ^ P.natDegree * (P.map (mvPolynomial_eval_eta z η).toRingHom).eval (psi_alpha / second_projection_is_family) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (eigenvector_equation.coeff n) * psi_alpha ^ n * second_projection_is_family ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [field_power_simplification _ psi_alpha second_projection_is_family ratio_le_sum_cross n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), h_coeff_eq_3]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomial_eval_eta, aeval_rename]
      rfl
    rw [← h1, log_height_comp, mul_zero]
  · rw [← h_n_pos_2, h_eigenvector_eq_2, Polynomial.leadingCoeff_map_of_injective h_galois_injective]
    exact hcop

end elliptic_torsion_conjecture.X
