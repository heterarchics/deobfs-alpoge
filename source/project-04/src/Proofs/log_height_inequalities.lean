import Mathlib
import Proofs.cubic_poly_log_height
import Proofs.content_degree_bounds
import Proofs.place_height_bounds
import Proofs.height_field_extension_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.log_height_main_inequality

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A elliptic_torsion_conjecture.G MvPolynomial NumberField

noncomputable section

lemma log_le_pos_log (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma neg_log_height_le_log_norm {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := log_le_pos_log (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma comp_option_elim {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    extend_with_one (coefficient_vector_from_roots l1 r) = coefficient_vector_from_roots l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [extend_with_one, coefficient_vector_from_roots]
  | some j => rfl

lemma log_height_aeval_bound_log_height_main_inequality {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (coefficient_vector_from_roots l1 r) G) ≤
      G.totalDegree * Height.logHeight (coefficient_vector_from_roots l1 r) + Module.finrank ℚ K1 * Real.log (mv_polynomial_l1_norm_height_bounds_and_derivations G) := by
  have h := elliptic_torsion_conjecture.G.height_bound_polynomial_evaluation_height_bounds_and_derivations_2 K1 (Fin 9) G (coefficient_vector_from_roots l1 r)
  have h2 : Height.logHeight (extend_with_one (coefficient_vector_from_roots l1 r)) ≤ Height.logHeight (coefficient_vector_from_roots l1 r) := by
    rw [comp_option_elim]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma ratio_pos_x {l : ℂ} (Λ : lattice_relation_data l) : 1 ≤ Λ.N := by
  unfold lattice_relation_data.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.omega1_relation, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.omega1_relation, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have eval_constant_function : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have m_zero_one_eq_zero : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.omega1_relation, eval_constant_function, m_zero_one_eq_zero]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma abs_log_height_nonneg {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ elliptic_torsion_conjecture.abs_log_height x := by
  have h := elliptic_torsion_conjecture.G.log_height_one_eq_degree_times K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma arithmetic_inequality_main (L d h s_eq_lam lL T : ℝ) (moller_column_decomposition : 1 ≤ d) (h_is_unit_diff : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (h_mem_cast : 26 * s_eq_lam ≤ h) (lambda_nonneg_2 : 0 ≤ s_eq_lam) (h_lift_mem_span : lL ≤ L) (h_ll_nonneg : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * s_eq_lam + 119 * T * lL) < L ^ 2 * T / 4 := by
  have moller_character_formula : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have eval_rename_sum_inr_eq_aeval_map : d * s_eq_lam ≤ L / 26000 := by nlinarith
  have bounded_rational_projection_with_lifting_main_implication_chains : d * lL ≤ d * L := mul_le_mul_of_nonneg_left h_lift_mem_span moller_character_formula.le
  have main_implication_chain_main_implication_chains_2 : d * L ≤ L * L / 26000 := by nlinarith
  have nonzero_weight_existence_main_implication_chains_2 : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have h_weight_2 : d * (T * s_eq_lam + 119 * T * lL) = T * (d * s_eq_lam) + 119 * T * (d * lL) := by ring
  have opaque_ten_hypothesis_implication_chain : T * (d * s_eq_lam) ≤ T * (L / 26000) := by nlinarith
  have bilinear_vanishing_main_implication : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have h_tl_upper_bound : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma auxiliary_function_triple_bound (ℓ : ℕ) (h_lower_bound_l : 46000 ≤ ℓ) :
    4 * power_fourteen ℓ ≤ scaled_degree_bound_weierstrass_period_bounds ℓ ∧ scaled_degree_bound_weierstrass_period_bounds ℓ ≤ ℓ ^ 30 ∧ 1 ≤ scaled_degree_bound_weierstrass_period_bounds ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold scaled_degree_bound_weierstrass_period_bounds power_fourteen
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma matrix_coefficient_sum_bound {l : ℂ} (Λ : lattice_relation_data l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (embed_residue_class Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (embed_residue_class Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [embed_residue_class, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have box_power := Nat.mul_le_mul_left a (hM 0 1)
  have box_scalar_multiple := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have log_abs_ideal_bound : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ log_abs_ideal_bound
  nlinarith

lemma key_inequality_bound_log_height_main_inequality (ℓ N T k S : ℕ) (h_lower_bound_l : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * power_fourteen ℓ ≤ T) (t_le_l30 : T ≤ ℓ ^ 30) (analytic_approx : 1 ≤ T) :
    power_fourteen ℓ ^ 4 * 2 ^ T * (8 * S * (4 * power_fourteen ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have h_one_le_l : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * power_fourteen ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * power_fourteen ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have main_theorem_chain_2_main_implication_chains : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul t_le_l30 t_le_l30
    have main_theorem_chain_3_main_implication_chains : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) main_theorem_chain_2_main_implication_chains
    have hypotheses_implication_chain : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * power_fourteen ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : power_fourteen ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold power_fourteen
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h_one_le_l (by omega)
  have two_pow_le_ack_three : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc power_fourteen ℓ ^ 4 * 2 ^ T * (8 * S * (4 * power_fourteen ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 two_pow_le_ack_three) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma log_six_n_lower_bound (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem main_theorem_log_height_main_inequality (h2g : matrix_entry_bound_weierstrass_function_properties) : small_derived_quantity_is_zero := by
  intro l Λ ℓ K1 _ _ ι l1 r H F total_coeff_degree hc a ha k hk h_j_bound_5
  obtain ⟨lam, hl, hγ⟩ := valuation_of_conductor_formula H F a k
  set G := bind₁ lam ((⇑(sum_derivation (embed_residue_class Λ a)))^[k] (rename variable_inclusion_map_log_height_main_inequality F)) with hG
  by_contra kernel_nonzero
  have hL := neg_log_height_le_log_norm ι (aeval (coefficient_vector_from_roots l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖norm_tuple Λ F a k‖ := norm_pos_iff.mpr kernel_nonzero
  have bound_monotone_exponent : Real.log ‖norm_tuple Λ F a k‖ ≤ -(sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / 4) := by
    have := Real.log_le_log hpos h_j_bound_5
    rwa [Real.log_exp] at this
  have hN := ratio_pos_x Λ
  obtain ⟨hD, t_le_l30, analytic_approx⟩ := auxiliary_function_triple_bound ℓ H.h_lower_bound_l
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := matrix_coefficient_sum_bound Λ ℓ a (scaled_degree_bound_weierstrass_period_bounds ℓ) hM ha analytic_approx hN (by have := H.h_lower_bound_l; omega)
  obtain ⟨h_degree_norm_bound, degree_norm_bound⟩ := main_degree_norm_estimate (power_fourteen ℓ) (scaled_degree_bound_weierstrass_period_bounds ℓ) k F total_coeff_degree hc (embed_residue_class Λ a) lam hl
  have hB := key_inequality_bound_log_height_main_inequality ℓ Λ.N (scaled_degree_bound_weierstrass_period_bounds ℓ) k _ H.h_lower_bound_l hN hk.le hS hD t_le_l30 analytic_approx
  have hnorm : mv_polynomial_l1_norm_height_bounds_and_derivations G ≤ Λ.N ^ scaled_degree_bound_weierstrass_period_bounds ℓ * ℓ ^ (119 * scaled_degree_bound_weierstrass_period_bounds ℓ) := degree_norm_bound.trans hB
  have h_approx_bound_12 := log_height_aeval_bound_log_height_main_inequality l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have h_one_le_l : (1 : ℝ) ≤ ℓ := by have := H.h_lower_bound_l; exact_mod_cast (show 1 ≤ ℓ by omega)
  have h_lambda_nonneg_2 : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have h_ll_nonneg : 0 ≤ Real.log ℓ := Real.log_nonneg h_one_le_l
  have nonvanishing_log_representation : Real.log (mv_polynomial_l1_norm_height_bounds_and_derivations G) ≤ scaled_degree_bound_weierstrass_period_bounds ℓ * Real.log Λ.N + 119 * scaled_degree_bound_weierstrass_period_bounds ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (mv_polynomial_l1_norm_height_bounds_and_derivations G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (mv_polynomial_l1_norm_height_bounds_and_derivations G : ℝ) ≤ (Λ.N : ℝ) ^ scaled_degree_bound_weierstrass_period_bounds ℓ * (ℓ : ℝ) ^ (119 * scaled_degree_bound_weierstrass_period_bounds ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have moller_column_decomposition : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_log_height_eq_2 : Height.logHeight (coefficient_vector_from_roots l1 r) ≤ d * height_log_bound_weierstrass_period_bounds l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have log_height_nonneg_3 := Height.logHeight_nonneg (coefficient_vector_from_roots l1 r)
  have log_bound_2 : 26 * Real.log (6 * Λ.N) ≤ height_log_bound_weierstrass_period_bounds l1 Λ.N := by
    unfold height_log_bound_weierstrass_period_bounds; have := abs_log_height_nonneg l1; linarith
  have h_log_bound_20 := log_six_n_lower_bound Λ.N hN
  have h_mem_cast : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have h_lift_mem_span : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have degree_bound_4 : (G.totalDegree : ℝ) ≤ 3 * scaled_degree_bound_weierstrass_period_bounds ℓ := by
    have : G.totalDegree ≤ 3 * scaled_degree_bound_weierstrass_period_bounds ℓ := h_degree_norm_bound.trans (by omega)
    exact_mod_cast this
  have valuation_subring_integral_2 : (0 : ℝ) < scaled_degree_bound_weierstrass_period_bounds ℓ := by exact_mod_cast analytic_approx
  have key := arithmetic_inequality_main (ℓ : ℝ) d (height_log_bound_weierstrass_period_bounds l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (scaled_degree_bound_weierstrass_period_bounds ℓ) moller_column_decomposition H.hd
    (by linarith) (by linarith) h_lambda_nonneg_2 h_lift_mem_span h_ll_nonneg valuation_subring_integral_2 (by exact_mod_cast H.h_lower_bound_l)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (coefficient_vector_from_roots l1 r) ≤ 3 * scaled_degree_bound_weierstrass_period_bounds ℓ * (d * height_log_bound_weierstrass_period_bounds l1 Λ.N) :=
    mul_le_mul degree_bound_4 h_log_height_eq_2 log_height_nonneg_3 (by positivity)
  have c2 : d * Real.log (mv_polynomial_l1_norm_height_bounds_and_derivations G) ≤ d * (scaled_degree_bound_weierstrass_period_bounds ℓ * Real.log Λ.N + 119 * scaled_degree_bound_weierstrass_period_bounds ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left nonvanishing_log_representation (by linarith)
  have e : sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / 4 = (ℓ : ℝ) ^ 2 * scaled_degree_bound_weierstrass_period_bounds ℓ / 4 := by simp [sq_2]
  linarith

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.log_height_main_inequality
