import Proofs.theta_series_analytic
import Proofs.eigenvalue_summability_bounds
import Proofs.symmetrization_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P.M
open matrix_quadratic_form_bounds Matrix Complex Filter Topology matrix_quadratic_form_bounds.good_uniformization_hypotheses.summability_and_eigenvalues matrix_quadratic_form_bounds.good_uniformization_hypotheses.symmetrization_bounds
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework tau_shifted_sum positive_definite_endomorphism analytic_sum_exp_series)
variable {g : ℕ}

abbrev matrix_map_subtype (u : Fin g → ℝ) : congruent_mod_n g := fun i => u i
theorem norm_le_under_embedding (u : Fin g → ℝ) : ‖matrix_map_subtype u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem growth_bound_implies_property_moderate_growth_and_theta_summability {F : congruent_mod_n g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (matrix_map_subtype u)‖ ≤ A * Real.exp (B * ‖u‖)) : maximal_ideal_lift_condition F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem has_exponential_growth_bound_moderate_growth_and_theta_summability {F : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (matrix_map_subtype u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem dot_product_bound_derivation_property_equivalence (w : congruent_mod_n g) (u : Fin g → ℝ) : ‖matrix_map_subtype u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (dot_product_norm_bound_symmetrization_bounds _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact norm_le_under_embedding u)
theorem const_satisfies_growth (z : ℂ) : maximal_ideal_lift_condition fun _ : congruent_mod_n g => z := growth_bound_implies_property_moderate_growth_and_theta_summability (norm_nonneg z) le_rfl fun u => by simp
theorem linear_form_is_polynomial (w : congruent_mod_n g) : maximal_ideal_lift_condition fun u => u ⬝ᵥ w := growth_bound_implies_property_moderate_growth_and_theta_summability (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (dot_product_bound_derivation_property_equivalence w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem exp_of_dominated_function_has_moderate_growth {f : congruent_mod_n g → ℂ} (w : congruent_mod_n g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : maximal_ideal_lift_condition fun u => exp (f u) :=
  growth_bound_implies_property_moderate_growth_and_theta_summability (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (dot_product_bound_derivation_property_equivalence w u)))
theorem moderate_growth_add {F F' : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (h' : maximal_ideal_lift_condition F') : maximal_ideal_lift_condition (F + F') := by
  obtain ⟨C, c, h⟩ := has_exponential_growth_bound_moderate_growth_and_theta_summability h
  obtain ⟨C', c', h'⟩ := has_exponential_growth_bound_moderate_growth_and_theta_summability h'
  refine growth_bound_implies_property_moderate_growth_and_theta_summability (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem moderate_growth_mul {F F' : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (h' : maximal_ideal_lift_condition F') : maximal_ideal_lift_condition (F * F') := by
  obtain ⟨C, c, h⟩ := has_exponential_growth_bound_moderate_growth_and_theta_summability h
  obtain ⟨C', c', h'⟩ := has_exponential_growth_bound_moderate_growth_and_theta_summability h'
  refine growth_bound_implies_property_moderate_growth_and_theta_summability (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem moderate_growth_pow {F : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (k : ℕ) : maximal_ideal_lift_condition fun u => F u ^ k := by
  induction k with
  | zero => simpa using const_satisfies_growth 1
  | succ k ih => simp only [pow_succ]; exact moderate_growth_mul ih h

theorem log2_color_count {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((product_summable_from_summable_summability_and_eigenvalues (fun _ => (Real.exp_pos _).le) (summable_exp_neg_c_abs one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def theta_linear_map (u : congruent_mod_n g) : upper_triangle_function g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [sym_additive, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [sym_smul_x, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem theta_linear_map_apply (u : congruent_mod_n g) (v : upper_triangle_function g) : theta_linear_map u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem theta_linear_map_norm_bound (u : Fin g → ℝ) : ‖theta_linear_map (matrix_map_subtype u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [theta_linear_map_apply, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ matrix_map_subtype u‖ * ‖u‖ := dot_product_bound_derivation_property_equivalence _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (sym_matvec_norm_bound _ _).trans (by gcongr; exact norm_le_under_embedding u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev psi_alpha (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem theta_series_expansion_moderate_growth_and_theta_summability (F : congruent_mod_n g → ℂ) (v : upper_triangle_function g) : submatrix_2 Λ a b F v =
    ∑' n, F (matrix_map_subtype (psi_alpha Λ a n)) * ex (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ matrix_map_subtype b) * exp (theta_linear_map (matrix_map_subtype (psi_alpha Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = matrix_map_subtype (psi_alpha Λ a n) := by funext j; simp [matrix_map_subtype, psi_alpha]
  simp only [this, ex, theta_linear_map_apply, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem real_quadratic_operator {F : congruent_mod_n g → ℂ} (hF : maximal_ideal_lift_condition F) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) : ∃ r > 0, Summable fun n =>
    ‖F (matrix_map_subtype (psi_alpha Λ a n)) * ex (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ matrix_map_subtype b)‖ * Real.exp ((theta_linear_map (matrix_map_subtype (psi_alpha Λ a n)) v).re + r * ‖theta_linear_map (matrix_map_subtype (psi_alpha Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := posdef_matrix_lower_eigenvalue_bound boolean_component_weight.2
  obtain ⟨C, c, hF⟩ := has_exponential_growth_bound_moderate_growth_and_theta_summability hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((log2_color_count hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : psi_alpha Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (matrix_map_subtype u ⬝ᵥ matrix_map_subtype b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (theta_linear_map (matrix_map_subtype u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [theta_linear_map_apply]; simp [dotProduct, mulVec]
  have g_inverse_lipschitz : m / (2 * (g ^ 2 + 1)) * ‖theta_linear_map (matrix_map_subtype u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (theta_linear_map_norm_bound u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem gaussian_summable_posdef {F : congruent_mod_n g → ℂ} (hF : maximal_ideal_lift_condition F) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) : Summable fun n =>
    ‖F (matrix_map_subtype (psi_alpha Λ a n)) * ex (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ matrix_map_subtype b) * exp (theta_linear_map (matrix_map_subtype (psi_alpha Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := real_quadratic_operator a b hΛ hF boolean_component_weight
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem separating_functional (h0 : analytic_sum_exp_series) : mu_axioms (submatrix_2 Λ a b) where
  add F F' h h' v boolean_component_weight := by
    simp only [theta_series_expansion_moderate_growth_and_theta_summability, Pi.add_apply, add_mul]
    exact (gaussian_summable_posdef a b hΛ h boolean_component_weight).of_norm.tsum_add (gaussian_summable_posdef a b hΛ h' boolean_component_weight).of_norm
  smul z F v := by simp only [theta_series_expansion_moderate_growth_and_theta_summability, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  analytic F h v boolean_component_weight := by
    obtain ⟨r, hr, s⟩ := real_quadratic_operator a b hΛ h boolean_component_weight
    rw [funext (theta_series_expansion_moderate_growth_and_theta_summability Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  frame_derivation_id F h v boolean_component_weight Δ := by
    obtain ⟨r, hr, s⟩ := real_quadratic_operator a b hΛ h boolean_component_weight
    rw [funext (theta_series_expansion_moderate_growth_and_theta_summability Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, theta_series_expansion_moderate_growth_and_theta_summability, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [theta_linear_map_apply _ Δ]; ring
  gen w k v boolean_component_weight x := by
    let c := fun n => (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ w) ^ k * ex (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ matrix_map_subtype b) * exp (theta_linear_map (matrix_map_subtype (psi_alpha Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ w)
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := h0 ℂ _ c ℓ x 1 one_pos ((gaussian_summable_posdef a b hΛ (moderate_growth_mul (moderate_growth_mul (moderate_growth_pow (linear_form_is_polynomial w) k) (exp_of_dominated_function_has_moderate_growth (x • w) fun _ => le_rfl))
      (exp_of_dominated_function_has_moderate_growth (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) boolean_component_weight).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => submatrix_2 Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [theta_series_expansion_moderate_growth_and_theta_summability]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine matrix_right_inverse.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [theta_series_expansion_moderate_growth_and_theta_summability, deriv, ← (matrix_left_inverse 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem scalar_mul_preserves_additivity {μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (f : mu_axioms μ) (z : ℂ) : mu_axioms fun F v => z * μ F v where
  add F F' h h' v boolean_component_weight := by rw [f.add F F' h h' v boolean_component_weight, mul_add]
  smul y F v := by rw [f.smul]; ring
  analytic F h v boolean_component_weight := analyticAt_const.fun_mul (f.analytic F h v boolean_component_weight)
  frame_derivation_id F h v boolean_component_weight Δ := by
    rw [fderiv_const_mul (f.analytic F h v boolean_component_weight).differentiableAt, ContinuousLinearMap.smul_apply, f.frame_derivation_id F h v boolean_component_weight, smul_eq_mul]; ring
  gen w k v boolean_component_weight x := (f.gen w k v boolean_component_weight x).const_mul z

theorem tsum_expansion (M : ℕ) (c : separating_model_data g M) (F : congruent_mod_n g → ℂ) (v : upper_triangle_function g) : tau_condition M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * positive_definite_endomorphism (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [tau_condition, submatrix_2, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, positive_definite_endomorphism, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem continuous_moderate_growth_and_theta_summability (i j : Fin g) : Continuous fun v : upper_triangle_function g => tail_2 v i j := by
  simp only [tail_2, sym, of_apply]; split_ifs <;> fun_prop
theorem linear_moderate_growth_and_theta_summability (i j : Fin g) (a b : ℝ) (x y : upper_triangle_function g) : tail_2 (a • x + b • y) i j = a * tail_2 x i j + b * tail_2 y i j := by
  simp only [tail_2, sym, of_apply]; split_ifs <;> simp
theorem tau_matrix_decomposition (v : upper_triangle_function g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * tail_2 v i j := by
  simp only [dotProduct, mulVec, map_apply, tail_2, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem implies_moderate_growth_and_theta_summability (h0 : analytic_sum_exp_series) : analytic_framework_hypotheses := by
  intro g
  have n0 : (0 : ℝ) < q_nonneg g := by unfold q_nonneg; positivity
  refine ⟨const_satisfies_growth, fun w => ⟨linear_form_is_polynomial w, exp_of_dominated_function_has_moderate_growth w fun _ => le_rfl⟩, fun F F' h h' => ⟨moderate_growth_add h h', moderate_growth_mul h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => separating_functional a b h h0, fun M c v => ⟨scalar_mul_preserves_additivity (separating_functional _ _ one_pos h0) _, ?_, fun j => tsum_expansion M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨sym_is_symmetric_symmetrization_bounds v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((sym_is_symmetric_symmetrization_bounds v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := continuous_moderate_growth_and_theta_summability (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, tail_2 u i i * m i ^ 2 < q_nonneg g * ∑ i, ∑ j, m i * m j * tail_2 u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← tau_matrix_decomposition]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => q_nonneg g * tail_2 u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |tail_2 u i j|)
        (g := fun u => q_nonneg g * tail_2 u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : upper_triangle_function g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k matrix_right_inverse matrix_left_inverse pair_four_eq_neg_2
    refine ⟨matrix_right_inverse, matrix_left_inverse, fun m hm => ?_, pair_four_eq_neg_2⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← tau_matrix_decomposition, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (tail_2 u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ y ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (one_le_y_x i); rw [linear_moderate_growth_and_theta_summability]; linarith
    · have := k (c0_prime_bound i j) (y2 i j); rw [linear_moderate_growth_and_theta_summability, linear_moderate_growth_and_theta_summability]; linarith [t (tail_2 x i j) (tail_2 y i j)]
    · have := k (n0_times_c0_cubed_bound m hm) (h_zero_set_cover m hm)
      simp only [tau_matrix_decomposition, linear_moderate_growth_and_theta_summability, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (delta_le_v0_times_two_pow_T p) (def_delta_weighted_term p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [tsum_expansion, rational_theta_series, coefficient_true_branch]
    refine tsum_congr fun n => ?_
    simp only [positive_definite_endomorphism, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end approximation_growth_bounds.P.M
