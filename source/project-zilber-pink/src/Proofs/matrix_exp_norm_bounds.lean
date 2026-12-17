import Proofs.analytic_slice_derivatives
import Proofs.bounded_predicate_tower

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.abs_val_le_pow
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n R : ℕ} {z : V a} {j : Fin a} {ξ : ℂ} {M T : algebraic_structure_data_centralizer_adjoin_approximation n}

def shift_le_out {l k : Type} (c : ℝ) (M : Matrix l k ℂ) : Prop := ∀ i j, ‖M i j‖ ≤ c
theorem shift_le_out.mono {l k : Type} {c c' : ℝ} {M : Matrix l k ℂ} (h : shift_le_out c M) (u : c ≤ c') : shift_le_out c' M := fun i j => (h i j).trans u
theorem shift_le_out.mul {l k : Type} {t : ℕ} {c c' : ℝ} {M : Matrix l (Fin t) ℂ} {M' : Matrix (Fin t) k ℂ} (h : shift_le_out c M) (h' : shift_le_out c' M') (u : t ≤ R)
    (p : 0 ≤ c) (p' : 0 ≤ c') : shift_le_out (R * (c * c')) (M * M') := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => c * c') fun s _ => (norm_mul_le _ _).trans (mul_le_mul (h i s) (h' s j) (norm_nonneg _) p)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 u) (mul_nonneg p p')
theorem norm_bound_identity : shift_le_out 1 (1 : algebraic_structure_data_centralizer_adjoin_approximation n) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem analytic_on_matrix_multiplication {l k : Type} {t : ℕ} {P : V a → Matrix l (Fin t) ℂ} {Q : V a → Matrix (Fin t) k ℂ} (p : ∀ i j, AnalyticAt ℂ (P · i j) z)
    (q : ∀ i j, AnalyticAt ℂ (Q · i j) z) (i : l) (j : k) : AnalyticAt ℂ (fun w => (P w * Q w) i j) z := by
  simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum _ fun s _ => (p i s).mul (q s j)
theorem coefficient_analytic (j : Fin a) : AnalyticAt ℂ (fun w : V a => w j) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z
def root_system_parameters (M : algebraic_structure_data_centralizer_adjoin_approximation n) (ξ : ℂ) : algebraic_structure_data_centralizer_adjoin_approximation n := 1 + ξ • M + (ξ * (ξ - 1) * 2⁻¹) • (M * M)
theorem exp_addition_formula (h : M ^ 3 = 0) (ξ η : ℂ) : root_system_parameters M (ξ + η) = root_system_parameters M ξ * root_system_parameters M η := by
  have h3 : M * (M * M) = 0 := by rw [← h, pow_three]
  simp only [root_system_parameters, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, h3, mul_zero, smul_zero, add_zero]
  module
theorem truncated_exp_commutes (h : Commute T M) (ξ : ℂ) : Commute T (root_system_parameters M ξ) :=
  ((Commute.one_right _).add_right (h.smul_right _)).add_right ((h.mul_right h).smul_right _)
theorem ex_norm_bounded (b : growth_param_conditions R) (u : n ≤ R) (h : shift_le_out (2 * R) M) {t : ℝ} (p : 0 ≤ t) (x : ‖ξ‖ ≤ 6 + t) : shift_le_out (R ^ 4 * Real.exp (2 * t)) (root_system_parameters M ξ) := fun i k => by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have s := Real.add_one_le_exp t
  have e : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  generalize Real.exp t = σ at s e
  have x1 : ‖ξ‖ ≤ 7 * σ := by linarith
  have c0_prime_bound : ‖ξ - 1‖ ≤ 7 * σ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have s1 : 1 ≤ σ := by linarith
  have minimum_exponential_sum_implies_zero_derivative : (R : ℝ) ≤ R ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have one_le_y_x : ‖ξ‖ * ‖M i k‖ ≤ 7 * (σ * σ) * (2 * R ^ 3) := mul_le_mul (by nlinarith) ((h i k).trans (by linarith)) (norm_nonneg _) (by positivity)
  have y2 : ‖ξ‖ * ‖ξ - 1‖ * 2⁻¹ * ‖(M * M) i k‖ ≤ 7 * σ * (7 * σ) * 2⁻¹ * (R * (2 * R * (2 * R))) := by
    gcongr; exact h.mul h u (by positivity) (by positivity) i k
  have y0_in_domain_X : 1 ≤ σ * σ * R ^ 3 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  simp only [root_system_parameters, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, norm_inv, Complex.norm_ofNat]
  nlinarith [norm_bound_identity i k]
theorem scaled_length (b : growth_param_conditions R) (u : n ≤ R) {N : Fin a → algebraic_structure_data_centralizer_adjoin_approximation n} (h : ∀ j, N j ^ 3 = 0 ∧ (∀ l, Commute (N j) (N l)) ∧ shift_le_out (2 * R) (N j)) (S : Finset (Fin a)) :
    ∃ Θ : V a → algebraic_structure_data_centralizer_adjoin_approximation n, (∀ z w, Θ (z + w) = Θ z * Θ w) ∧ (∀ j ξ, Θ (Pi.single j ξ) = if j ∈ S then root_system_parameters (N j) ξ else 1) ∧ (∀ j z, Commute (N j) (Θ z)) ∧
      (∀ z i k, AnalyticAt ℂ (Θ · i k) z) ∧ Θ 0 = 1 ∧
        ∀ z (t : Fin a → ℝ), (∀ j, 0 ≤ t j ∧ ‖z j‖ ≤ 6 + t j) → shift_le_out ((R ^ 5) ^ S.card * Real.exp (2 * ∑ j ∈ S, t j)) (Θ z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp, by simp, fun _ _ _ => analyticAt_const, rfl, fun _ _ _ => by simpa using norm_bound_identity⟩
  | insert l S c v =>
    obtain ⟨Θ, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := v
    refine ⟨fun z => root_system_parameters (N l) (z l) * Θ z, fun z w => ?_, fun j ξ => ?_, fun j z => (truncated_exp_commutes ((h j).2.1 l) _).mul_right (h3 j z),
      fun z => analytic_on_matrix_multiplication (fun i k => ?_) (h4 z), by simp [root_system_parameters, h5], fun z t x => ?_⟩
    · simp only [Pi.add_apply, exp_addition_formula (h l).1, h1]
      exact (truncated_exp_commutes (h3 l z).symm _).symm.mul_mul_mul_comm _ _
    · by_cases e : j = l
      · subst e; simp [h2, c]
      · simp [h2, e, Ne.symm e, show root_system_parameters (N l) 0 = 1 by simp [root_system_parameters]]
    · exact (analyticAt_const.add ((coefficient_analytic l).mul analyticAt_const)).add
        ((((coefficient_analytic l).mul ((coefficient_analytic l).sub analyticAt_const)).mul analyticAt_const).mul analyticAt_const)
    · refine ((ex_norm_bounded b u (h l).2.2 (x l).1 (x l).2).mul (reduction_coordinate_height_dichotomy z t x) u (by positivity) (by positivity)).mono (le_of_eq ?_)
      rw [card_insert_of_notMem c, sum_insert c, mul_add, Real.exp_add]; ring
theorem truncated_composition_in_kernel {X : Type} {H : V a → X} (p : ∀ z ∈ U a, ∀ j, H (z + Pi.single j 1) = H z) (c : z ∈ U a) :
    ∃ w ∈ U a, (∀ j, (w j).im = (z j).im) ∧ (∀ j, |(w j).re| ≤ 1) ∧ H w = H z := by
  have u : ∀ k : V a, (∀ j, (k j).im = 0) → ∀ z ∈ U a, z + k ∈ U a := fun k x z y j => by simpa [x] using y j
  let Λ : AddSubgroup (V a) :=
    { carrier := {k | (∀ j, (k j).im = 0) ∧ ∀ z ∈ U a, H (z + k) = H z}
      zero_mem' := by simp
      add_mem' := fun x y => ⟨by simp [x.1, y.1], fun z c => by rw [← add_assoc, y.2 _ (u _ x.1 z c), x.2 z c]⟩
      neg_mem' := fun {k} x => ⟨by simp [x.1], fun z c => by rw [← x.2 _ (u (-k) (by simp [x.1]) z c), neg_add_cancel_right]⟩ }
  have k : ∑ j, (-round (z j).re) • (Pi.single j 1 : V a) ∈ Λ := Λ.sum_mem fun j _ => Λ.zsmul_mem
    ⟨fun l => by rw [Pi.single_apply]; split_ifs <;> rfl, fun z c => p z c j⟩ _
  refine ⟨_, u _ k.1 z c, fun j => by rw [Pi.add_apply, add_im, k.1, add_zero], fun j => ?_, k.2 z c⟩
  simpa [Finset.sum_apply, Pi.single_apply, ← sub_eq_add_neg] using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
theorem update_add_decomposition (η : ℂ) : update z j (ξ + η) = update z j ξ + Pi.single j η := funext fun l => by
  by_cases c : l = j
  exacts [by subst c; simp, by simp [c]]
theorem iterated_fwd_diff_formula {W : V a → algebraic_structure_data_centralizer_adjoin_approximation n} (p : ∀ z ∈ U a, W (z + Pi.single j 1) = T * W z) (c : z ∈ U a) (i k : Fin n) (r : ℕ) (x : -(3 / 4) < ξ.im) :
    (fwdDiff 1)^[r] (fiber_set_bounded_dependence_structure (W · i k) z j) ξ = ((T - 1) ^ r * W (update z j ξ)) i k := by
  induction r generalizing ξ with
  | zero => simp [fiber_set_bounded_dependence_structure]
  | succ r h =>
    rw [iterate_succ_apply', fwdDiff, h x, h (by simpa using x), update_add_decomposition, p _ (update_preserves_domain c j x), pow_succ, mul_assoc, sub_mul, mul_sub, one_mul, Matrix.sub_apply]
theorem nine_times_poly_le_pow_two {Y : ℕ} (h : 10 ≤ Y) : 9 * (Y ^ 2 + 1) ≤ 2 ^ Y := by
  induction Y, h using Nat.le_induction with
  | base => norm_num
  | succ Y h u => rw [pow_succ 2]; nlinarith
open tower_exp_and_integral_bounds in
theorem rational_num_bound (b : growth_param_conditions R) (h : a ≤ R) : ∃ X L : ℕ, R ≤ X ∧ iterated_power_tower_bounded_height_finiteness 3 (3 + 2 * R + 9) ≤ X ∧ (R ^ 5) ^ a ≤ X ∧ 3 ^ (8 * R ^ 2) ≤ X ∧
    X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L ∧ a * L * R + a * (R * R) + a * ((3 * (2 * R + 2) + 1 + 3) * R) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  have t : ∀ {x y}, x ≤ y → 2 ^ x ≤ nat_poly_bound_growth_bound_predicates y := fun l => two_pow_q_leq_C (by omega) (by omega)
  have s := sq_le_pow_three R
  have minimum_exponential_sum_implies_zero_derivative : R ^ 3 ≤ nat_poly_bound_growth_bound_predicates R := two_pow_q_leq_C (by omega) (by omega)
  have etale_lifting_2 : R ^ 5 ≤ nat_poly_bound_growth_bound_predicates R := two_pow_q_leq_C (by omega) (by omega)
  have c0_prime_bound : nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates R) ≤ nat_poly_bound_growth_bound_predicates^[4] R := subring_monotonicity (k := 2) (by decide) R
  have x1 : nat_poly_bound_growth_bound_predicates R ≤ nat_poly_bound_growth_bound_predicates^[4] R := subring_monotonicity (k := 1) (by decide) R
  have x0 := power_ge_self R
  have bound_512C_sq_le_C0 : nat_poly_bound_growth_bound_predicates^[4] (nat_poly_bound_growth_bound_predicates^[4] R) ≤ A 1 R := iterated_map_bound_bounded_k (k := 8) b
  have k : iterated_power_tower_bounded_height_finiteness 3 (3 + 2 * R + 9) ≤ nat_poly_bound_growth_bound_predicates^[4] R := t (t (t (show 3 + 2 * R + 9 ≤ nat_poly_bound_growth_bound_predicates R by nlinarith)))
  generalize nat_poly_bound_growth_bound_predicates^[4] R = X at x1 c0_prime_bound bound_512C_sq_le_C0 k
  have z : X ^ (a + 13) ≤ nat_poly_bound_growth_bound_predicates X := two_pow_q_leq_C (by omega) (by nlinarith)
  refine ⟨X, (nat_poly_bound_growth_bound_predicates X + R) ^ 2, x0.trans x1, k, (two_pow_q_leq_C (by omega) (by omega)).trans c0_prime_bound, (two_pow_q_leq_C (by omega) (by nlinarith)).trans c0_prime_bound, ?_, le_trans ?_ bound_512C_sq_le_C0⟩
  · refine (Nat.mul_le_mul (z.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (nine_times_poly_le_pow_two (by omega)) a)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (nat_poly_bound_growth_bound_predicates X + R) h])
  · have one_le_y_x := power_ge_self X
    have y2 : nat_poly_bound_growth_bound_predicates X + R ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates X) := by nlinarith [sq_le_pow_three (nat_poly_bound_growth_bound_predicates X)]
    have h_zero_set_cover : (nat_poly_bound_growth_bound_predicates X + R) ^ 2 ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates X)) := two_pow_q_leq_C (by omega) (by omega)
    have def_delta_weighted_term : 7 * R ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates X)) := le_trans (by nlinarith) h_zero_set_cover
    show _ ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates X)))
    generalize (nat_poly_bound_growth_bound_predicates X + R) ^ 2 = L at h_zero_set_cover
    generalize nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates X)) = W at h_zero_set_cover def_delta_weighted_term
    calc _ ≤ W * W * W + W * (W * W) + W * (W * W) := by gcongr <;> omega
      _ = 3 * W ^ 3 := by ring
      _ ≤ W * W ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := (pow_succ' W 3).ge.trans (two_pow_q_leq_C (by omega) (by omega))

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.abs_val_le_pow
