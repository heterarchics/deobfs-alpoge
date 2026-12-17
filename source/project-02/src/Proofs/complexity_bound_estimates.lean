import Proofs.transcendence_degree_bounds_2
import Proofs.height_growth_lift
import Proofs.degree_bound_growth_iterate

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework

namespace complexity_error_bound_estimates

theorem functor_object_lower_bound {h : ℕ} (x : ℕ) (hh : 0 < h) : 1 ≤ sub_fin_succ h x := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact Nat.one_le_two_pow

theorem real_log_le_nat_log2_plus_one (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have h1 : (N : ℝ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 := Real.log_lt_log (by exact_mod_cast hN) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h4 : ((Nat.log 2 N : ℝ) + 1) * Real.log 2 ≤ Nat.log 2 N + 1 :=
    mul_le_of_le_one_right (by positivity) h3.le
  linarith

theorem poly_bound_by_product {g B S C l : ℕ} (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) :
    g * B + g + (4 * g + 2) * (l + 1) + 1 ≤ S * (C + l + 3) * B := by
  have h1 : (4 * g + 2) * (l + 3) * B ≤ S * (C + l + 3) * B :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hS (by omega))
  have h2 : (4 * g + 2) * (l + 1) ≤ (4 * g + 2) * (l + 1) * B := Nat.le_mul_of_pos_right _ hB
  have h3 : g ≤ g * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem B_plus_C_le_E {B S C l E : ℕ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hE : S * (C + l + 3) * B ≤ E) : B + C ≤ E := by
  have h1 : (C + l + 3) * B ≤ S * (C + l + 3) * B := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hS
  have h2 : C ≤ C * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem S_le_E {B S C l E : ℕ} (hB : 1 ≤ B) (hE : S * (C + l + 3) * B ≤ E) : S ≤ E := by
  have h1 : S ≤ S * (C + l + 3) := Nat.le_mul_of_pos_right _ (by omega)
  exact h1.trans ((Nat.le_mul_of_pos_right _ hB).trans hE)

theorem mB_le_E {m g B S C l E : ℕ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) (hE : S * (C + l + 3) * B ≤ E) :
    m * B ≤ E := by
  have := poly_bound_by_product (C := C) (l := l) hB hS
  exact (Nat.mul_le_mul_right B hm).trans
    ((Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))).trans (this.trans hE))

theorem real_complexity_bound_with_log {m g B S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * B ≤ E) (hd : 1 ≤ d) (hL : 0 ≤ L) (nonneg_l : 0 ≤ ℓ) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (B * (d * (1 + Real.log d) ^ B + L) + d) / d + (4 * g + 2) * ℓ + 1 ≤
      E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h_sup_le_sup : B ≤ E := (Nat.le_mul_of_pos_left B (Nat.mul_pos (by omega) (by omega))).trans hE
  have finrank_pos_3 : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc h_sup_le_sup
  have h_r_bound_le_qy : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX h_r_bound_le_qy
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : (m : ℝ) * (B * (d * Y + L) + d) / d = m * B * Y + m * B * (L / d) + m := by
    field_simp
  rw [e1]
  have construction_bound : ((g * B + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by exact_mod_cast (poly_bound_by_product hB hS).trans hE
  have h_abs_m_bound : ((m * B : ℕ) : ℝ) ≤ E := by exact_mod_cast mB_le_E hm hB hS hE
  push_cast at construction_bound h_abs_m_bound
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have h_theta_3 : 0 ≤ L / d := div_nonneg hL finrank_pos_3.le
  have a1 : (m : ℝ) * B * Y ≤ g * B * X := by gcongr
  have a2 : (m : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right h_abs_m_bound h_theta_3
  have hK : (0 : ℝ) ≤ g + (4 * g + 2) * (l + 1) + 1 := by positivity
  have a3 : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ (g + (4 * g + 2) * (l + 1) + 1) * X := by
    have : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
    exact (by linarith : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ g + (4 * g + 2) * (l + 1) + 1).trans
      (le_mul_of_one_le_right hK hX1)
  have a_le_t_minus_invR_times_J_with_Q : ((g : ℝ) * B + g + (4 * g + 2) * (l + 1) + 1) * X ≤ E * X :=
    mul_le_mul_of_nonneg_right construction_bound (by linarith)
  nlinarith

theorem real_complexity_bound_S {B S C l E d : ℕ} {L ℓ : ℝ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hC : 1 ≤ C) (hE : S * (C + l + 3) * B ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) :
    (S : ℝ) * ((B * (d * (1 + Real.log d) ^ B + L) + d) / d + ℓ + 1) ≤ E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : S * B ≤ E := le_trans (by nlinarith [Nat.mul_le_mul_left (S * B) (show 1 ≤ C + l + 3 by omega)]) hE
  have h2 : S * (B + l + 3) ≤ E := by
    have : B + l + 3 ≤ (C + l + 3) * B := by nlinarith
    exact le_trans (by nlinarith [Nat.mul_le_mul_left S this]) hE
  have h_sup_le_sup : B ≤ E := le_trans (Nat.le_mul_of_pos_left B hS) h1
  have finrank_pos_3 : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc h_sup_le_sup
  have h_r_bound_le_qy : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX h_r_bound_le_qy
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : ((B : ℝ) * (d * Y + L) + d) / d = B * Y + B * (L / d) + 1 := by
    field_simp
  rw [e1]
  have h_coeff_eq_15 : (S : ℝ) * B ≤ E := by exact_mod_cast h1
  have h2' : (S : ℝ) * (B + l + 3) ≤ E := by exact_mod_cast h2
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have h_theta_3 : 0 ≤ L / d := div_nonneg hL finrank_pos_3.le
  have a1 : (S : ℝ) * B * Y ≤ S * B * X := by gcongr
  have a2 : (S : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right h_coeff_eq_15 h_theta_3
  have a3 : (S : ℝ) * (ℓ + 2) ≤ S * (l + 3) * X :=
    (mul_le_mul_of_nonneg_left (by linarith) hS0).trans (le_mul_of_one_le_right (by positivity) hX1)
  have a_le_t_minus_invR_times_J_with_Q : (S : ℝ) * (B + l + 3) * X ≤ E * X := mul_le_mul_of_nonneg_right h2' (by linarith)
  nlinarith

theorem real_linear_bound_mLT {m g T S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hT : 1 ≤ T) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * T ≤ E) (hd : 1 ≤ d) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (L + T) / d + (4 * g + 2) * ℓ + 1 ≤ m * (L / d) + E := by
  have e1 : (m : ℝ) * (L + T) / d = m * (L / d) + m * T / d := by ring
  rw [e1]
  have h1 : (m : ℝ) * T / d ≤ m * T := div_le_self (by positivity) (by exact_mod_cast hd)
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have h2 : (m : ℝ) * T ≤ g * T := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg T)
  have construction_bound : ((g * T + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by
    exact_mod_cast (poly_bound_by_product (C := C) hT hS).trans hE
  push_cast at construction_bound
  have h3 : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith

theorem opaque_fn_monotone_in_B {B B' d : ℕ} {L : ℝ} (h : B ≤ B') (hd : 1 ≤ d) (hL : 0 ≤ L) :
    error_bound_formula B d L ≤ error_bound_formula B' d L := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have finrank_pos_3 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold error_bound_formula
  have : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ B' := pow_le_pow_right₀ hc h
  have h0 : (0 : ℝ) ≤ L / d + (1 + Real.log d) ^ B := by positivity
  exact mul_le_mul (by exact_mod_cast h) (by linarith) h0 (Nat.cast_nonneg _)

variable {B S C N E E' : ℕ → ℕ}

theorem dominance_via_pointwise_bounds (hB : ∀ g, 1 ≤ B g) (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : approximation_teichmuller (fun g _ => B g + C g) fun g m d L =>
      m * (B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    approximation_teichmuller (fun g _ => E g) fun g _ d L => error_bound_formula (E g) d L := by
  intro g P T m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T m k r f p q hF hD hP hq F y hy).imp (bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor.eval_vanishes_monotone
    (B_plus_C_le_E (hB g) (by have := hS g; omega) (hE g))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact real_complexity_bound_with_log (by have := hF.2.1; omega) (hB g) (hS g) (hE g) Module.finrank_pos (derivation_vanishing_height_bounds.log_discriminant_nonneg_lift_growth_bounds F)
    (Real.log_natCast_nonneg _) (real_log_le_nat_log2_plus_one _)

theorem main_bound_via_parametric {Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop} (hB : ∀ g, 1 ≤ B g) (hC : ∀ g, 1 ≤ C g)
    (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : height_bound_with_linear_coefficient Q S (fun g _ => B g + C g) fun g d L =>
      S g * ((B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + Real.log (N g) + 1)) :
    height_bound_with_linear_coefficient Q E (fun g _ => E g) fun g d L => error_bound_formula (E g) d L := by
  intro g P T m f hF hQ hI F _ _ y hy
  have hS₁ : 1 ≤ S g := by have := hS g; omega
  refine (h g P T m f hF hQ hI F y hy).imp (bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor.eval_vanishes_monotone (B_plus_C_le_E (hB g) hS₁ (hE g)))
    fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (S_le_E (hB g) (hE g))) (derivation_vanishing_height_bounds.pair_quadratic_form_nonneg P y)
  · exact real_complexity_bound_S (hB g) hS₁ (hC g) (hE g) Module.finrank_pos (derivation_vanishing_height_bounds.log_discriminant_nonneg_lift_growth_bounds F)
      (real_log_le_nat_log2_plus_one _)

theorem monotone_error_bound_transfer (hE : ∀ g, E g ≤ E' g) (h : main_error_bound_statement_transcendence_degree_height_bounds (fun g _ => E g) fun g d L => error_bound_formula (E g) d L) :
    main_error_bound_statement_transcendence_degree_height_bounds (fun g _ => E' g) fun g d L => error_bound_formula (E' g) d L := by
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy F x hx hxb).imp (bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor.eval_vanishes_monotone (hE g))
    fun hH => hH.trans (opaque_fn_monotone_in_B (hE g) Module.finrank_pos (derivation_vanishing_height_bounds.log_discriminant_nonneg_lift_growth_bounds F))

theorem invariant_2 {T : ℕ → ℕ → ℕ} (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : approximation_teichmuller (fun g d => T g d + C g) fun g m d L => m * (L + T g d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    height_bound_valuation_framework.height_bound_mL_over_d_variant E := by
  intro g P T' m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T' m k r f p q hF hD hP hq F y hy).imp (bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor.eval_vanishes_monotone
    (B_plus_C_le_E (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact real_linear_bound_mLT (by have := hF.2.1; omega) (hT g _) (hS g) (hE g _) Module.finrank_pos (real_log_le_nat_log2_plus_one _)

end complexity_error_bound_estimates

open complexity_error_bound_estimates in
theorem main_complexity_result_transcendence_degree_height_bounds : transcendence_degree_height_bounds.complexity_error_bound_estimates := by
  intro hT
  have hB : ∀ g, 1 ≤ triple_bound_transcendence_degree_height_bounds g := fun g => by unfold triple_bound_transcendence_degree_height_bounds; exact functor_object_lower_bound _ (by norm_num)
  have hC : ∀ L, 1 ≤ size L := fun L => by unfold size; exact Nat.one_le_two_pow
  unfold error_bound_with_degree_bound_transcendence_degree_height_bounds_2 error_bound_variant error_bound_with_alternate_degree
  dsimp only
  exact ⟨dominance_via_pointwise_bounds (S := fun g => size (depth g)) (C := fun g => size (fiber_card g + 1)) (N := fun g => positive_bound g) hB
      (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    main_bound_via_parametric (S := fun g => size (depth g)) (C := fun g => size (fiber_card g + 1)) (N := fun g => positive_bound g) hB
      (fun _ => hC _) (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    monotone_error_bound_transfer (E := fun g => functor_natural_number_computation ((g + 2) ^ 2)) fun g => (hT g 0).2.2.2⟩

end bounded_height_framework.transcendence_degree_height_bounds
