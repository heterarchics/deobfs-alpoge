import Proofs.invariant_measure_action
import Proofs.bilinear_form_approximation
import Proofs.seminorm_product_inequality
import Proofs.weighted_adjoint_eigenvalues

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties
open Matrix Complex Metric Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.local_approximation_and_group_action Polynomial
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference)

theorem val_eval_in_subring {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F']
    [NormedSpace ℂ F'] (f : E →L[ℂ] F) (g : E →L[ℂ] F') {K M : ℝ} (h : ∀ a, K * ‖a‖ < 1 → ‖f a‖ ≤ M * ‖g a‖) (a : E) :
    ‖f a‖ ≤ M * ‖g a‖ := by
  obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small (K * ‖a‖) one_pos).and self_mem_nhdsWithin).exists
  have := h ((s : ℂ) • a) (by rw [norm_smul, Complex.norm_of_nonneg s0.le]; linarith)
  rw [map_smul, map_smul, norm_smul, norm_smul, Complex.norm_of_nonneg s0.le, mul_left_comm] at this
  exact le_of_mul_le_mul_left this s0
theorem polynomial_annihilator_norm_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : Module.End ℂ E} (i : ∀ w, T w = 0 → w = 0) {M : ℝ} (good_point_struct : 1 ≤ M)
    (h : ∀ a, ‖T a‖ ≤ M * ‖a‖) (R m : ℕ) : ∀ P : ℤ[X], P ≠ 0 → P.natDegree < m → (∀ i, |P.coeff i| ≤ R) → aeval T P = 0 →
      ∀ w, ‖w‖ ≤ m * (R * M ^ m) * ‖T w‖ := by
  have pb : ∀ (j : ℕ) a, ‖(T ^ j) a‖ ≤ M ^ j * ‖a‖ := fun j a => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', mul_assoc]; exact (h _).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  induction m with
  | zero => exact fun P _ l => absurd l (Nat.not_lt_zero _)
  | succ m ih =>
    intro P p l c e w
    have c' : ∀ i, |P.divX.coeff i| ≤ R := fun i => coeff_divX (p := P) ▸ c _
    by_cases z : P.coeff 0 = 0
    · have k := X_mul_divX_add P
      rw [z, C_0, add_zero] at k
      have p' : P.divX ≠ 0 := fun o => p (by rw [← k, o, mul_zero])
      refine (ih _ p' (by rw [← k, natDegree_X_mul p'] at l; omega) c' (LinearMap.ext fun u => i _ ?_) w).trans ?_
      · rw [← k, map_mul, aeval_X] at e
        exact LinearMap.congr_fun e u
      · gcongr <;> first | omega | linarith
    rw [← divX_mul_X_add P, map_add, map_mul, aeval_X, aeval_C, aeval_eq_sum_range' (natDegree_divX_le.trans_lt l)] at e
    have k := congrArg norm (eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e w))
    rw [norm_neg, Module.End.mul_apply, LinearMap.sum_apply, eq_intCast, Module.End.intCast_apply, norm_zsmul ℂ, norm_intCast] at k
    refine (le_mul_of_one_le_left (norm_nonneg w) (by exact_mod_cast Int.one_le_abs z)).trans (k.trans_le ((norm_sum_le_of_le _
      (n := fun _ => R * M ^ (m + 1) * ‖T w‖) fun j o => ?_).trans_eq (by simp [mul_assoc])))
    rw [LinearMap.smul_apply, norm_zsmul ℂ, norm_intCast, mul_assoc]
    exact mul_le_mul (by exact_mod_cast c' j) ((pb _ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ good_point_struct
      (Finset.mem_range.1 o).le) (norm_nonneg _))) (norm_nonneg _) R.cast_nonneg
theorem aeval_eigenvalue_map {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] {β : E → vec_2 n ℂ} (a : ∀ u v, β (u + v) = β u + β v)
    (s : ∀ (z : ℂ) u, β (z • u) = z • β u) {T : Module.End ℂ E} {A : sq_matrix n ℝ} (h : ∀ w, β (T w) = A.map ofReal *ᵥ β w) (P : ℤ[X]) :
    ∀ w, β (aeval T P w) = (aeval A P).map ofReal *ᵥ β w := by
  induction P using Polynomial.induction_on with
  | C z =>
    intro w
    rw [aeval_C, aeval_C, eq_intCast, eq_intCast, Module.End.intCast_apply, ← Int.cast_smul_eq_zsmul ℂ, s,
      show (z : sq_matrix n ℝ).map ofReal = (z : sq_matrix n ℂ) from map_intCast ofRealHom.mapMatrix z, intCast_mulVec]
  | add p q hp hq => intro w; rw [map_add, map_add, LinearMap.add_apply, a, hp, hq, Matrix.map_add _ ofReal_add, add_mulVec]
  | monomial j z ih =>
    intro w
    rw [pow_succ, ← mul_assoc, map_mul (aeval T), map_mul (aeval A), aeval_X, aeval_X, Module.End.mul_apply, ih, h, mulVec_mulVec]
    exact congrArg (· *ᵥ _) (Matrix.map_mul (f := ofRealHom)).symm
theorem binomial_plus_linear_inequality (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m + t ≤ 1 + 2 ^ m * t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one h0), mul_nonneg (mul_nonneg (sub_nonneg.2
      (one_le_pow₀ (one_le_two (α := ℝ)) (n := m))) h0) (sub_nonneg.2 h1)]
theorem valuation_pair_lex_order {n : ℕ} {J T : sq_matrix n ℝ} (H : ∀ w, T *ᵥ J *ᵥ w = 0 → J *ᵥ w = 0) {ξ : vec_2 n ℂ} (h : T.map ofReal *ᵥ J.map ofReal *ᵥ ξ = 0) :
    J.map ofReal *ᵥ ξ = 0 := by
  have r : ∀ (A : sq_matrix n ℝ) (v : vec_2 n ℂ), re ∘ (A.map ofReal *ᵥ v) = A *ᵥ (re ∘ v) ∧ im ∘ (A.map ofReal *ᵥ v) = A *ᵥ (im ∘ v) :=
    fun A v => ⟨funext fun i => by simp [mulVec, dotProduct], funext fun i => by simp [mulVec, dotProduct]⟩
  exact funext fun i => Complex.ext (congrFun ((r J ξ).1.trans (H _ (by rw [← (r J ξ).1, ← (r T _).1, h]; rfl))) i)
    (congrFun ((r J ξ).2.trans (H _ (by rw [← (r J ξ).2, ← (r T _).2, h]; rfl))) i)

variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (hy : y ∈ D.X)
include hy
theorem exp_ad_minus_one_norm_bound {v : vec_2 D.n ℝ} (p : v ∈ D.pp y) {l : ℝ} (a : N.is_good_transform D (NormedSpace.exp (ad D.L ℝ v)))
    (h : ∀ w, evaluation_norm_bound D (NormedSpace.exp (ad D.L ℝ v) *ᵥ y) w ≤ l * evaluation_norm_bound D y w ∧ evaluation_norm_bound D y w ≤ l * evaluation_norm_bound D (NormedSpace.exp (ad D.L ℝ v) *ᵥ y) w) (w) :
    evaluation_norm_bound D y ((NormedSpace.exp (ad D.L ℝ v) - 1) *ᵥ w) ≤ 2 * (l - 1) * evaluation_norm_bound D y w := by
  obtain ⟨u, rfl⟩ := p
  obtain ⟨c⟩ := L.simultaneous_diagonalization_exists (L.posDef_simultaneous_diagonalization_lie (L.X_mem_domain_of_L hy)) ((L.ad_y_in_range (L.X_mem_domain_of_L hy) u).sym (L.X_mem_domain_of_L hy))
  have i := L.exp_delta_mul_exp_neg_delta (ad D.L ℝ (ad D.L ℝ y *ᵥ u))
  have s := separation_and_homogeneous_bound_structure.val_adjugate (c.sym Real.exp)
  have s' := separation_and_homogeneous_bound_structure.val_adjugate (c.sym (Real.exp ∘ Neg.neg))
  have q := (c.pos (Real.exp ∘ Neg.neg) fun _ _ => Real.exp_pos _).posSemidef.dotProduct_mulVec_nonneg
  rw [← (L.ex_eq_ad_exp c).1] at s
  rw [← (L.ex_eq_ad_exp c).2] at s' q
  rw [mulVecLin_apply] at a h ⊢
  generalize NormedSpace.exp (-ad D.L ℝ (ad D.L ℝ y *ᵥ u)) = g' at *
  generalize NormedSpace.exp (ad D.L ℝ (ad D.L ℝ y *ᵥ u)) = g at *
  have matrix_right_inverse := (h (g *ᵥ w)).2
  have matrix_left_inverse := (h (g *ᵥ g' *ᵥ w)).1
  have e1 : g *ᵥ g' *ᵥ w = w := by rw [mulVec_mulVec, i, one_mulVec]
  have e2 : g' *ᵥ g *ᵥ w = w := by rw [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
  rw [descent_approximation_framework.Std.bilinear_form_invariance_under_scaling a] at matrix_right_inverse matrix_left_inverse
  have unit_shift_lemma := q (g *ᵥ w - w)
  have pair_four_eq_neg_2 := distance_nonneg_local_approximation_and_group_action ⟨y, hy⟩ (w - g' *ᵥ w)
  have K_difference_in_span := s w w
  have bounded_isotropic_set_cardinality := s' w w
  have ackermann_7_realization := s w (g' *ᵥ w)
  rw [show L.neg_j_times_tau D.L y = D.real_quadratic_operator y from rfl] at unit_shift_lemma K_difference_in_span bounded_isotropic_set_cardinality ackermann_7_realization
  simp only [evaluation_norm_bound, star_trivial, ← mulVec_mulVec, mulVec_sub, sub_mulVec, one_mulVec, e1, e2, sub_dotProduct, dotProduct_sub]
    at matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 ackermann_7_realization ⊢
  linarith
variable {N : Seminorm ℝ (vec_2 D.n ℝ)} (hN : ∀ v, N v ^ 2 = evaluation_norm_bound D y v)
include hN
theorem ext_galois_basis (P : Submonoid (sq_matrix D.n ℝ)) : (𝓝 (1 : P)).HasBasis (0 < ·) fun r : ℝ => {u | ∀ v, N ((u.1 - 1) *ᵥ v) ≤ r * N v} := by
  obtain ⟨μ, S, mu_is_nonzero, S0, a⟩ := descent_approximation_framework.Std.iterate_R_ge_two hy
  replace a : ∀ v, √μ * ‖v‖ ≤ N v ∧ N v ≤ √S * ‖v‖ := fun v =>
    ⟨(abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt mu_is_nonzero.le, hN]; exact (a v).1) (apply_nonneg N v)).2,
      (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt S0.le, hN]; exact (a v).2) (by positivity)).2⟩
  replace mu_is_nonzero := Real.sqrt_pos.2 mu_is_nonzero
  replace S0 := Real.sqrt_pos.2 S0
  generalize √μ = μ, √S = S at *
  refine (independent_evaluations_bound P).to_hasBasis (fun r (height_zero_real : 0 < r) => ⟨μ * r / S, by positivity, fun u h i j => le_of_mul_le_mul_left ?_ mu_is_nonzero⟩)
    fun r (height_zero_real : 0 < r) => ⟨r * μ / (S * (D.n + 1)), by positivity, fun u h v => (a _).2.trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (a v).1 height_zero_real.le))⟩
  · have := ((mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) mu_is_nonzero.le).trans (a _).1).trans ((h (Pi.single j 1)).trans
      (mul_le_mul_of_nonneg_left (a _).2 (by positivity)))
    rwa [Pi.norm_single, norm_one, mul_one, div_mul_cancel₀ _ S0.ne', mulVec_single_one] at this
  · refine (le_div_iff₀' S0).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => le_trans (show ‖∑ q, (u.1 - 1) p q * v q‖ ≤ _ from
      norm_sum_le_of_le _ fun q _ => (norm_mul _ _).trans_le (mul_le_mul (h p q) (norm_le_pi_norm v q) (norm_nonneg _)
        (by positivity))) ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq (by field_simp)
end fast_growing_bounds_algebraic.growth_bounds_and_global_properties
