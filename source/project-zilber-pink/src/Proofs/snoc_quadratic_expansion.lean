import Proofs.symmetric_matrix_coefficient_param
import Proofs.moderate_growth_theta
import Proofs.fourier_decomposition
import Proofs.hermite_theta_moment

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C.heat_kernel_expansion
open matrix_quadratic_form_bounds Matrix Complex matrix_quadratic_form_bounds.torus_fourier_theta_series approximation_growth_bounds.P
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework)
open approximation_growth_bounds.P.M (matrix_map_subtype psi_alpha theta_linear_map theta_linear_map_apply theta_series_expansion_moderate_growth_and_theta_summability real_quadratic_operator)
open Fin (last)
variable {g : ℕ}

def snoc_extend {α : Type} (n : Fin g → α) (k : α) : Fin (g + 1) → α := Fin.snoc (α := fun _ => α) n k
theorem snoc_at_last {α : Type} (n : Fin g → α) (k : α) : snoc_extend n k (last g) = k := Fin.snoc_last ..
theorem snoc_at_castSucc {α : Type} (n : Fin g → α) (k : α) (i : Fin g) : snoc_extend n k i.castSucc = n i := Fin.snoc_castSucc ..

theorem sym_quadratic_form_expansion (complement_mul_mu : strong_lift_property) (τ : upper_triangle_function g) (z : congruent_mod_n g) (w : ℂ) (u : congruent_mod_n (g + 1)) : u ⬝ᵥ sym (p_lifts_to_ring τ z w) *ᵥ u =
    (fun i => u i.castSucc) ⬝ᵥ sym τ *ᵥ (fun i => u i.castSucc) + 2 * u (last g) * ((fun i => u i.castSucc) ⬝ᵥ z) +
      u (last g) ^ 2 * w := by
  obtain ⟨e1, e2⟩ := (complement_mul_mu g τ z w 0).1
  have matrix_right_inverse : ∑ i, u i.castSucc * (z i * u (last g)) = u (last g) * ∑ i, u i.castSucc * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have matrix_left_inverse : ∑ i, z i * u i.castSucc = ∑ i, u i.castSucc * z i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, e1, e2, mul_add, Finset.sum_add_distrib]
  rw [matrix_right_inverse, matrix_left_inverse]; ring

theorem shift_phase_invariance (Λ : ℕ) (a : Fin g → ℝ) {b b' : Fin g → ℝ} {w : congruent_mod_n g}
    (h : ∀ j, 2 * Real.pi * I * b' j = 2 * Real.pi * I * b j + w j) (F : congruent_mod_n g → ℂ) (v : upper_triangle_function g) :
    submatrix_2 Λ a b' F v = submatrix_2 Λ a b (fun u => F u * int_weight_to_lie w u) v := by
  rw [theta_series_expansion_moderate_growth_and_theta_summability, theta_series_expansion_moderate_growth_and_theta_summability]
  refine tsum_congr fun n => ?_
  generalize matrix_map_subtype (psi_alpha Λ a n) = u
  rw [mul_assoc (F u) (int_weight_to_lie w u), int_weight_to_lie, ex, ex, ← exp_add]
  congr 3
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination u j * h j

def pair_element (Λ : ℕ) (k : ℤ) (n : Fin (g + 1) → ℤ) : ℕ := ((Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2)).toNat
def analytic_path_structure (Λ : ℕ) (A B : Fin (g + 1) → ℝ) (G : congruent_mod_n (g + 1) → ℂ) (k : ℤ) (p : upper_triangle_function (g + 1) × ℂ) : ℂ :=
  ∑' n, G (matrix_map_subtype (psi_alpha Λ A n)) * ex (matrix_map_subtype (psi_alpha Λ A n) ⬝ᵥ matrix_map_subtype B) * exp (theta_linear_map (matrix_map_subtype (psi_alpha Λ A n)) p.1) * p.2 ^ pair_element Λ k n

section
variable (complement_mul_mu : strong_lift_property) {Λ : ℕ} {A : Fin (g + 1) → ℝ} (hA : A (last g) = 0)
include hA
theorem last_component_scaled (n : Fin (g + 1) → ℤ) : matrix_map_subtype (psi_alpha Λ A n) (last g) = Λ * n (last g) := by simp [matrix_map_subtype, psi_alpha, hA]
include complement_mul_mu
theorem term {k : ℤ} {n : Fin (g + 1) → ℤ} (h : n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : upper_triangle_function g) (z : congruent_mod_n g) (w : ℂ) (l : ℝ) :
    exp (theta_linear_map (matrix_map_subtype (psi_alpha Λ A n)) (p_lifts_to_ring τ z w)) * (Real.exp (-(Real.pi * l)) : ℂ) ^ pair_element Λ k n =
      Real.exp (Real.pi * l * (Λ * k) ^ 2) * exp (theta_linear_map (matrix_map_subtype (psi_alpha Λ A n)) (p_lifts_to_ring τ z (w + l * I))) := by
  have e : ((pair_element Λ k n : ℕ) : ℤ) = (Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2) :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.elim (fun e => by rw [e]) le_of_lt)))
  have e' : ((pair_element Λ k n : ℕ) : ℂ) = (Λ : ℂ) ^ 2 * (n (last g) ^ 2 - k ^ 2) := by exact_mod_cast e
  rw [ofReal_exp, ofReal_exp, ← exp_nat_mul, ← exp_add, ← exp_add, theta_linear_map_apply, theta_linear_map_apply, sym_quadratic_form_expansion complement_mul_mu, sym_quadratic_form_expansion complement_mul_mu, last_component_scaled hA, e']
  congr 1
  generalize (fun i : Fin g => matrix_map_subtype (psi_alpha Λ A n) i.castSucc) = u
  push_cast
  linear_combination (-(Real.pi * l * Λ ^ 2 * n (last g) ^ 2) : ℂ) * I_sq
variable (B : Fin (g + 1) → ℝ) {G : congruent_mod_n (g + 1) → ℂ} {k : ℤ}
  (hG : ∀ n, G (matrix_map_subtype (psi_alpha Λ A n)) ≠ 0 → n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : upper_triangle_function g) (z : congruent_mod_n g) (w : ℂ)
include hG
theorem theta_series_shift_formula (l : ℝ) : analytic_path_structure Λ A B G k (p_lifts_to_ring τ z w, Real.exp (-(Real.pi * l))) =
    Real.exp (Real.pi * l * (Λ * k) ^ 2) * submatrix_2 Λ A B G (p_lifts_to_ring τ z (w + l * I)) := by
  rw [analytic_path_structure, theta_series_expansion_moderate_growth_and_theta_summability, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h : G (matrix_map_subtype (psi_alpha Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [mul_assoc, term complement_mul_mu hA (hG n h), mul_left_comm]
theorem theta_series_contDiff (qs : cont_diff_power_series) (hΛ : 0 < Λ) (t : maximal_ideal_lift_condition G) {l : ℝ} (boolean_component_weight : p_lifts_to_ring τ z (w + l * I) ∈ transcendence_flatness_framework (g + 1)) :
    ContDiffAt ℂ 1 (analytic_path_structure Λ A B G k) (p_lifts_to_ring τ z w, 0) := by
  obtain ⟨r, hr, s⟩ := real_quadratic_operator A B hΛ t boolean_component_weight
  refine qs _ _ _ _ _ _ r _ hr (Real.exp_pos (-(Real.pi * l)))
    ((s.mul_left (Real.exp (Real.pi * l * (Λ * k) ^ 2))).congr fun n => ?_)
  by_cases h : G (matrix_map_subtype (psi_alpha Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero, norm_zero]
  · have e := congrArg norm (term complement_mul_mu (Λ := Λ) hA (hG n h) τ z w l)
    rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e
    rw [Real.exp_add, Real.exp_add]
    linear_combination (-(‖G (matrix_map_subtype (psi_alpha Λ A n)) * ex (matrix_map_subtype (psi_alpha Λ A n) ⬝ᵥ matrix_map_subtype B)‖ * Real.exp (r * ‖theta_linear_map (matrix_map_subtype (psi_alpha Λ A n))‖))) * e
theorem theta_series_reduction (hΛ : 0 < Λ) (hB : B (last g) = 0) {a b : Fin g → ℝ} (ha : ∀ i, A i.castSucc = a i)
    (hb : ∀ i, B i.castSucc = b i) {F : congruent_mod_n g → ℂ} (hF : ∀ u : congruent_mod_n (g + 1), u (last g) = Λ * k → G u = F fun i => u i.castSucc) :
    analytic_path_structure Λ A B G k (p_lifts_to_ring τ z w, 0) =
      ex ((Λ * k) ^ 2 * w / 2) * submatrix_2 Λ a b (fun u => F u * int_weight_to_lie ((2 * Real.pi * I * (Λ * k)) • z) u) τ := by
  have inj : Function.Injective fun n : Fin g → ℤ => snoc_extend n k := fun n n' h => funext fun i => by
    simpa only [snoc_at_castSucc] using congrFun h i.castSucc
  rw [analytic_path_structure, theta_series_expansion_moderate_growth_and_theta_summability, ← tsum_mul_left]
  refine (inj.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h2 := right_ne_zero_of_mul hn
    refine (hG n h1).elim (fun e => ⟨fun i => n i.castSucc, funext fun i => ?_⟩) fun e => (h2 (zero_pow ?_)).elim
    · induction i using Fin.lastCases <;> simp only [snoc_at_last, snoc_at_castSucc, e]
    · exact fun e' => (mul_pos (by positivity) (sub_pos.2 e)).not_ge (Int.toNat_eq_zero.1 e')
  · have e1 : matrix_map_subtype (psi_alpha Λ A (snoc_extend n k)) (last g) = Λ * k := by rw [last_component_scaled hA, snoc_at_last]
    have e2 : (fun i : Fin g => matrix_map_subtype (psi_alpha Λ A (snoc_extend n k)) i.castSucc) = matrix_map_subtype (psi_alpha Λ a n) := funext fun i => by
      simp only [matrix_map_subtype, psi_alpha, ha, snoc_at_castSucc]
    have g_inverse_lipschitz : matrix_map_subtype (psi_alpha Λ A (snoc_extend n k)) ⬝ᵥ matrix_map_subtype B = matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ matrix_map_subtype b := by
      rw [← e2]
      simp only [dotProduct, Fin.sum_univ_castSucc, matrix_map_subtype, hB,          hb, ofReal_zero, mul_zero, add_zero]
    have eventually_property_c_at_top : pair_element Λ k (snoc_extend n k) = 0 := by rw [pair_element, snoc_at_last, sub_self, mul_zero, Int.toNat_zero]
    beta_reduce
    rw [eventually_property_c_at_top, pow_zero, mul_one, hF _ e1, g_inverse_lipschitz, theta_linear_map_apply, sym_quadratic_form_expansion    complement_mul_mu, e1, e2, theta_linear_map_apply, int_weight_to_lie, dotProduct_smul, smul_eq_mul]
    generalize matrix_map_subtype (psi_alpha Λ a n) = u
    have bounded_height_and_index_main_implication : exp (Real.pi * I * (u ⬝ᵥ sym τ *ᵥ u + 2 * (Λ           * k) * (u ⬝ᵥ z) + (Λ * k) ^ 2 * w)) = ex ((Λ * k) ^ 2 * w / 2) *
        exp (2 * Real.pi * I * (Λ * k) * (u ⬝ᵥ z)) * exp (Real.pi         * I * (u ⬝ᵥ sym τ *ᵥ u)) := by
      rw [ex, ← exp_add, ← exp_add]; congr 1; ring
    rw [bounded_height_and_index_main_implication]; ring
end

theorem lifted_option_is_smooth (weighted_step_sum : analytic_framework_hypotheses) (i : Option (Fin g)) : maximal_ideal_lift_condition (basis_product i) := by
  cases i
  exacts [const_satisfies_growth weighted_step_sum 1, coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum _]
theorem map_castSucc (i : Option (Fin g)) (u : congruent_mod_n (g + 1)) : basis_product (i.map Fin.castSucc) u = basis_product i fun i => u i.castSucc := by
  cases i <;> rfl
theorem val_power_bound {M K : ℕ} (h : 2 * K < M) {m : ℤ} (d : (M : ℤ) ∣ m - K) : m = K ∨ (K : ℤ) ^ 2 < m ^ 2 := by
  refine (eq_or_ne (m - K) 0).imp sub_eq_zero.1 fun e => sq_lt_sq.2 ?_
  have := Int.le_of_dvd (abs_pos.2 e) ((dvd_abs _ _).2 d)
  have := abs_sub m K
  rw [Nat.abs_cast] at *
  omega

theorem main_result_theta_series_shift_reduction (qs : cont_diff_power_series) (complement_mul_mu : strong_lift_property) (weighted_step_sum : analytic_framework_hypotheses) (twisted_eval_hom : p_henselian_separation_property) : heat_kernel_expansion := by
  intro g M K hM hK a
  have M0 : 0 < M := by omega
  have good_point_struct : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have M2 : 0 < M / 2 := by have := Nat.le_of_dvd M0 hM.2; omega
  have hg : auxiliary_structure_hypotheses_transcendence_flatness_framework g M := ⟨(approximation_growth_bounds.mono_right_2 3 (by omega)).trans hM.1, hM.2⟩
  let D : Fin M → separating_model_data (g + 1) M := fun β => Sum.elim (snoc_extend (fun j => a.1 (.inl j)) β) (snoc_extend (fun j => a.1 (.inr j)) ⟨0, M0⟩)
  let A : Fin (g + 1) → ℝ := fun j => -(((snoc_extend (fun j => a.1 (.inr j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let B : Fin (g + 1) → ℝ := fun j => (((snoc_extend (fun j => a.1 (.inl j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let W : Fin M → congruent_mod_n (g + 1) := fun β => Pi.single (last g) (2 * Real.pi * I * ((β : ℕ) / M))
  let y : Fin M → ℂ := fun β => ex (-(K * ((β : ℕ) / M))) / M
  let F : congruent_mod_n (g + 1) → ℂ := fun u => basis_product (a.2.1.map Fin.castSucc) u * basis_product (a.2.2.map Fin.castSucc) u * int_weight_to_lie 0 u
  let G : congruent_mod_n (g + 1) → ℂ := fun u => ∑ β, y β * (F u * int_weight_to_lie (W β) u)
  have q_parameter : ∀ β, maximal_ideal_lift_condition fun u => F u * int_weight_to_lie (W β) u := fun β =>
    moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum (lifted_option_is_smooth weighted_step_sum _) (lifted_option_is_smooth weighted_step_sum _)) (character_is_polynomial weighted_step_sum _)) (character_is_polynomial weighted_step_sum _)
  have identity_germ : maximal_ideal_lift_condition G := poly_fun_finset_sum_is_polynomial weighted_step_sum _ fun β => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (q_parameter β)
  have hA : A (last g) = 0 := by simp only [A, snoc_at_last, Nat.cast_zero, neg_zero, zero_div]
  have hB : B (last g) = 0 := by simp only [B, snoc_at_last, Nat.cast_zero, zero_div]
  have hT : ∀ β, ∃ p, ∀ v, tau_condition M (D β) F v = ex p * submatrix_2 1 A B (fun u => F u * int_weight_to_lie (W β) u) v := fun β =>
    ⟨_, fun v => congrArg _ (shift_phase_invariance 1 A (fun j => by
      induction j using Fin.lastCases
      · simp [D, B, W, snoc_at_last]
      · simp [D, B, W, snoc_at_castSucc]) F v)⟩
  choose p hp using hT
  let a₀ : Fin g → ℝ := fun j => -((a.1 (.inr j) : ℕ) : ℝ) / M
  let b₀ : Fin g → ℝ := fun j => ((a.1 (.inl j) : ℕ) : ℝ) / M
  have ha : ∀ i, A i.castSucc = a₀ i := fun i => by simp only [A, a₀, snoc_at_castSucc]
  have hb : ∀ i, B i.castSucc = b₀ i := fun i => by simp only [B, b₀, snoc_at_castSucc]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ F v, tau_condition M a.1 F v = κ * submatrix_2 1 a₀ b₀ F v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, -, hc⟩ := pushforward_weight_existence (κ := monic_weighted_homogeneous_structure (g + 1) M) (fun β => (D β, a.2.1.map Fin.castSucc, a.2.2.map Fin.castSucc))
    fun β => κ * y β * ex (-p β)
  have ch : ∀ (u : congruent_mod_n (g + 1)) (m : ℤ), u (last g) = (1 : ℕ) * m →
      G u = F u * ((∑ β : Fin M, ex ((m - K : ℤ) * ((β : ℕ) / M))) / M) := fun u m h => by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, W, int_weight_to_lie, ex, dotProduct_single, h]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add]
    congr 3
    push_cast; ring
  have hG : ∀ n, G (matrix_map_subtype (psi_alpha 1 A n)) ≠ 0 → n (last g) = K ∨ (K : ℤ) ^ 2 < n (last g) ^ 2 := fun n h =>
    val_power_bound hK (by_contra fun d => h (by rw [ch _ _ (last_component_scaled hA n), sum_ex_div_is_zero M0 d, zero_div, mul_zero]))
  have hF : ∀ u : congruent_mod_n (g + 1), u (last g) = (1 : ℕ) * (K : ℤ) →
      G u = (fun u => basis_product a.2.1 u * basis_product a.2.2 u) fun i => u i.castSucc := fun u h => by
    rw [ch u K h]
    simp [F, map_castSucc, int_weight_to_lie, complex_exponential_at_zero_equals_one, M0.ne']
  have h0 : ∀ {g} (v : upper_triangle_function g), spec_condition_a M v = submatrix_2 (M / 2) 0 0 1 v := fun v => by
    rw [approximation_growth_bounds.P.spec_condition_a, section_retraction_structure]; congr 1 <;> funext j <;> simp
  have h_min_spec : ∀ n, (1 : congruent_mod_n (g + 1) → ℂ) (matrix_map_subtype (psi_alpha (M / 2) 0 n)) ≠ 0 → n (last g) = 0 ∨ (0 : ℤ) ^ 2 < n (last g) ^ 2 :=
    fun n _ => (eq_or_ne _ 0).imp_right fun e => by rw [zero_pow two_ne_zero]; positivity
  refine ⟨fun q => κ * analytic_path_structure 1 A B G K (q.1, q.2) / analytic_path_structure (M / 2) 0 0 1 0 (q.1, q.2), c, fun τ z w => ⟨?_, fun l hl => ?_⟩⟩
  · rintro hτ ⟨l, hl⟩
    have d0 : analytic_path_structure (M / 2) 0 0 1 0 (p_lifts_to_ring τ z w, 0) = spec_condition_a M τ := by
      rw [theta_series_reduction complement_mul_mu rfl 0 h_min_spec τ z w M2 rfl (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (F := 1) fun _ _ => rfl, h0]
      simp only [Int.cast_zero, mul_zero, zero_smul, zero_pow two_ne_zero, zero_mul, zero_div, complex_exponential_at_zero_equals_one, one_mul, int_weight_to_lie,
        dotProduct_zero, exp_zero, mul_one]
    have cd : ContDiffAt ℂ 1 (fun q => κ * analytic_path_structure 1 A B G K q / analytic_path_structure (M / 2) 0 0 1 0 q) (p_lifts_to_ring τ z w, 0) :=
      (contDiffAt_const.mul (theta_series_contDiff complement_mul_mu hA B hG τ z w qs one_pos identity_germ hl)).div
        (theta_series_contDiff complement_mul_mu rfl 0 h_min_spec τ z w qs M2 (const_one_is_polynomial weighted_step_sum) hl) (d0 ▸ nonvanishing_of_opaque_evaluation twisted_eval_hom hg hτ 0)
    refine ⟨ContDiffAt.comp (f := fun q : upper_triangle_function (g + 1) × ℝ => (q.1, (q.2 : ℂ))) (p_lifts_to_ring τ z w, 0) (cd.restrict_scalars ℝ)
      (contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    simp only [ofReal_zero]
    rw [d0, theta_series_reduction complement_mul_mu hA B hG τ z w one_pos hB ha hb (F := fun u => basis_product a.2.1 u * basis_product a.2.2 u) hF, monomial_to_poly, hκ]
    simp only [Nat.cast_one, one_mul, Int.cast_natCast]
    ring
  · beta_reduce
    rw [theta_series_shift_formula complement_mul_mu hA B hG, theta_series_shift_formula complement_mul_mu rfl 0 h_min_spec, ← h0, hc,
      mu_axioms.height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum ((weighted_step_sum (g + 1)).2.2.2.2.2.2.1 1 A B one_pos) hl Finset.univ y q_parameter]
    simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, Real.exp_zero, ofReal_one, Nat.cast_one, one_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e : ex (-p β) * ex (p β) = 1 := by rw [← exp_addition_formula, neg_add_cancel, complex_exponential_at_zero_equals_one]
    rw [monomial_to_poly, show tau_condition M _ _ _ = _ from hp β _]
    linear_combination (-(Real.exp (Real.pi * l * K ^ 2) * κ * y β *
      submatrix_2 1 A B (fun u => F u * int_weight_to_lie (W β) u) (p_lifts_to_ring τ z (w + l * I)) / spec_condition_a M (p_lifts_to_ring τ z (w + l * I))) : ℂ) * e

end good_triples_height.C.heat_kernel_expansion
