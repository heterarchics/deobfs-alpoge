import Proofs.canonical_commutation_relations
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic
namespace least_value_vanishing
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem seminorm_triangle_ineq_add (D D' : Module.End ℂ S) (u v : S) : inv_fun_decode D D' (u + v) ≤ inv_fun_decode D D' u + inv_fun_decode D D' v := by
  have h1 := norm_add_le u v
  have h2 := norm_add_le (D u) (D v)
  have h3 := norm_add_le (D' u) (D' v)
  simp only [inv_fun_decode, map_add]
  linarith

theorem seminorm_triangle_ineq_sub (D D' : Module.End ℂ S) (u v : S) : inv_fun_decode D D' (u - v) ≤ inv_fun_decode D D' u + inv_fun_decode D D' v := by
  have h1 := norm_sub_le u v
  have h2 := norm_sub_le (D u) (D v)
  have h3 := norm_sub_le (D' u) (D' v)
  simp only [inv_fun_decode, map_sub]
  linarith

theorem seminorm_nonneg_seminorm_triangle_and_kernel (D D' : Module.End ℂ S) (u : S) : 0 ≤ inv_fun_decode D D' u := by
  unfold inv_fun_decode
  positivity

theorem norm_le_seminorm_x (D D' : Module.End ℂ S) (u : S) : ‖u‖ ≤ inv_fun_decode D D' u := by
  have h2 := norm_nonneg (D u)
  have h3 := norm_nonneg (D' u)
  unfold inv_fun_decode
  linarith

theorem seminorm_symmetric_seminorm_triangle_and_kernel (D D' : Module.End ℂ S) (u : S) : inv_fun_decode D' D u = inv_fun_decode D D' u := by
  unfold inv_fun_decode
  ring

theorem term_app {X Y : Module.End ℂ S} (e : X * Y = 0) (u : S) : X (Y u) = 0 := LinearMap.congr_fun e u

theorem epsilon_closure {X Y : Module.End ℂ S} (a : auxiliary_data_transcendence_bounded_freeness X Y) {f : ℕ → S} {w : S} (hf : Tendsto f atTop (𝓝 w)) (h0 : ∀ n, X (f n) = 0) : X w = 0 := by
  have h1 : Tendsto (fun n => ⟪f n, Y (X w)⟫_ℂ) atTop (𝓝 ⟪w, Y (X w)⟫_ℂ) := hf.inner tendsto_const_nhds
  have h2 : (fun n => ⟪f n, Y (X w)⟫_ℂ) = fun _ => 0 := funext fun n => by rw [← a (f n) (X w), h0, inner_zero_left]
  rw [h2] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  rwa [← a w (X w), inner_self_eq_zero] at this

theorem holds_commutation_under_algebra_map (D D' : Module.End ℂ S) (u : ℕ → S) {δ b : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4) (hb : 0 ≤ b) (hu : ∀ k, inv_fun_decode D D' (u k) ≤ δ ^ k * b) (m n : ℕ) :
    inv_fun_decode D D' (∑ j ∈ Finset.range n, u (m + j)) ≤ 2 * (δ ^ m * b) := by
  have : inv_fun_decode D D' (∑ j ∈ Finset.range n, u (m + j)) + 2 * (δ ^ (m + n) * b) ≤ 2 * (δ ^ m * b) := by
    induction n with
    | zero => simp [inv_fun_decode]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have a1 := seminorm_triangle_ineq_add D D' (∑ j ∈ Finset.range n, u (m + j)) (u (m + n))
      have a2 := hu (m + n)
      have a3 : 0 ≤ δ ^ (m + n) * b := by positivity
      have a_le_t_minus_invR_times_J_with_Q : δ ^ (m + (n + 1)) * b = δ * (δ ^ (m + n) * b) := by ring
      have iterated_double_bound_ackermann_five := mul_le_mul_of_nonneg_right h1 a3
      linarith
  have a3 : 0 ≤ δ ^ (m + n) * b := by positivity
  linarith

theorem monoid_inequality_bound (D D' y : Module.End ℂ S) {c δ b b' T T' : ℝ} (hc : 0 ≤ c) (hy : ∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * inv_fun_decode D D' v * inv_fun_decode D D' u)
    (u v : ℕ → S) (t t' : S) (hu : ∀ k, inv_fun_decode D D' (u k) ≤ δ ^ k * b) (ratio_le_sum_cross : ∀ k, inv_fun_decode D D' (v k) ≤ δ ^ k * b') (ht : inv_fun_decode D D' t ≤ T) (ht' : inv_fun_decode D D' t' ≤ T') :
    ‖⟪v 0 + v 1 + v 2 + t', y (u 0 + u 1 + u 2 + t)⟫_ℂ -
      (⟪v 0, y (u 0)⟫_ℂ + ⟪v 0, y (u 1)⟫_ℂ + ⟪v 1, y (u 0)⟫_ℂ + ⟪v 0, y (u 2)⟫_ℂ + ⟪v 1, y (u 1)⟫_ℂ + ⟪v 2, y (u 0)⟫_ℂ)‖ ≤
      c * (δ ^ 0 * b' * T) + c * (δ ^ 1 * b' * (δ ^ 2 * b + T)) + c * (δ ^ 2 * b' * (δ ^ 1 * b + (δ ^ 2 * b + T))) +
        c * (T' * (δ ^ 0 * b + (δ ^ 1 * b + (δ ^ 2 * b + T)))) := by
  have hb : ∀ (p q : S) (a a' : ℝ), inv_fun_decode D D' p ≤ a → inv_fun_decode D D' q ≤ a' → ‖⟪q, y p⟫_ℂ‖ ≤ c * (a' * a) := fun p q a a' h h' =>
    (hy p q).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h' h (seminorm_nonneg_seminorm_triangle_and_kernel _ _ _) ((seminorm_nonneg_seminorm_triangle_and_kernel _ _ _).trans h')) hc)
  have s2 := (seminorm_triangle_ineq_add D D' (u 2) t).trans (add_le_add (hu 2) ht)
  have s1 := (seminorm_triangle_ineq_add D D' (u 1) _).trans (add_le_add (hu 1) s2)
  have s0 := (seminorm_triangle_ineq_add D D' (u 0) _).trans (add_le_add (hu 0) s1)
  have e : ⟪v 0 + v 1 + v 2 + t', y (u 0 + u 1 + u 2 + t)⟫_ℂ -
      (⟪v 0, y (u 0)⟫_ℂ + ⟪v 0, y (u 1)⟫_ℂ + ⟪v 1, y (u 0)⟫_ℂ + ⟪v 0, y (u 2)⟫_ℂ + ⟪v 1, y (u 1)⟫_ℂ + ⟪v 2, y (u 0)⟫_ℂ) =
      ⟪v 0, y t⟫_ℂ + ⟪v 1, y (u 2 + t)⟫_ℂ + ⟪v 2, y (u 1 + (u 2 + t))⟫_ℂ + ⟪t', y (u 0 + (u 1 + (u 2 + t)))⟫_ℂ := by
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  rw [e]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (hb _ _ _ _ ht (ratio_le_sum_cross 0)) (hb _ _ _ _ s2 (ratio_le_sum_cross 1))) (hb _ _ _ _ s1 (ratio_le_sum_cross 2))) (hb _ _ _ _ s0 ht')

variable {h h₁ : cone_polynomial_data S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ}

theorem operators_norm_bounded_by_delta_seminorm (N : perturbation_bound_data h h₁ P P' x x' A A' δ) (u : S) : ‖A u‖ ≤ δ * inv_fun_decode h.D h.D' u ∧ ‖A' u‖ ≤ δ * inv_fun_decode h.D h.D' u := by
  have a1 := N.bound u
  have a2 := N.bound' u
  have a3 := mul_nonneg h.gamma_nonneg_2 (norm_nonneg (A u))
  have a_le_t_minus_invR_times_J_with_Q := mul_nonneg h.gamma_nonneg_2 (norm_nonneg (A' u))
  constructor <;> linarith

theorem seminorm_equivalence_factor_two (N : perturbation_bound_data h h₁ P P' x x' A A' δ) (u : S) : inv_fun_decode h.D h.D' u ≤ 2 * inv_fun_decode h₁.D h₁.D' u := by
  have h1 : ‖h.D u‖ ≤ ‖h₁.D u‖ + ‖A u‖ := by
    have : h.D u = h₁.D u - A u := by rw [N.divided_power_deriv_eq_coeff_mul, LinearMap.add_apply, add_sub_cancel_right]
    rw [this]
    exact norm_sub_le _ _
  have h2 : ‖h.D' u‖ ≤ ‖h₁.D' u‖ + ‖A' u‖ := by
    have : h.D' u = h₁.D' u - A' u := by rw [N.perturbation_eq, LinearMap.add_apply, add_sub_cancel_right]
    rw [this]
    exact norm_sub_le _ _
  obtain ⟨h3, h4⟩ := operators_norm_bounded_by_delta_seminorm N u
  have h5 := mul_le_mul_of_nonneg_right N.small (seminorm_nonneg_seminorm_triangle_and_kernel h.D h.D' u)
  have e : inv_fun_decode h.D h.D' u = ‖u‖ + ‖h.D u‖ + ‖h.D' u‖ := rfl
  have e1 : inv_fun_decode h₁.D h₁.D' u = ‖u‖ + ‖h₁.D u‖ + ‖h₁.D' u‖ := rfl
  linarith

theorem F_b_relation (hS : witt_vector_bounded_forms) (N : perturbation_bound_data h h₁ P P' x x' A A' δ) {β w : S} (hβ : h.H β = β) (hw : eight_fold_decomposition h h₁ A β w) :
    h₁.D w = 0 ∧ ∃ r k : ℕ → S, (∀ n, ∑ j ∈ Finset.range (n + 1), h.term A j β - r n = w + h₁.D (k n)) ∧
      Tendsto (fun n => inv_fun_decode h.D h.D' (r n)) atTop (𝓝 0) := by
  obtain ⟨hs, -⟩ := hS S h h₁ P P' x x' A A' δ N β hβ
  have period_matrix_col0 : h₁.D w = 0 := epsilon_closure h₁.adj hw fun n => term_app h₁.d_h_eq_zero _
  have period_matrix_col1 : h₁.D' w = 0 := epsilon_closure h₁.adj.symm hw fun n => term_app h₁.h_d_prime_h_eq_zero _
  have derivative_valuation_bound_derivative_valuation_height : ∀ n, h₁.D (∑ j ∈ Finset.range (n + 1), h.term A j β) = A (h.term A n β) := by
    intro n
    induction n with
    | zero =>
      have e0 : h.term A 0 β = β := rfl
      have e1 : h.D β = 0 := by
        rw [← hβ]
        exact term_app h.d_h_eq_zero β
      rw [zero_add, Finset.sum_range_one, e0, N.divided_power_deriv_eq_coeff_mul, LinearMap.add_apply, e1, zero_add]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, N.divided_power_deriv_eq_coeff_mul, LinearMap.add_apply, (hs n).1]
      abel
  have hw' : Tendsto (fun n => ‖h₁.H (∑ j ∈ Finset.range (n + 1), h.term A j β) - w‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_add_atTop_iff_nat (f := fun n => h₁.H (∑ j ∈ Finset.range n, h.term A j β)) 1).2 hw)
  generalize hU : (fun n => ∑ j ∈ Finset.range (n + 1), h.term A j β) = U
  have hU' : ∀ n, ∑ j ∈ Finset.range (n + 1), h.term A j β = U n := congrFun hU
  simp only [hU'] at derivative_valuation_bound_derivative_valuation_height hw' ⊢
  have sp : ∀ u, h₁.H u + (h₁.D (h₁.D' (h₁.G u)) + h₁.D' (h₁.D (h₁.G u))) = u := fun u => LinearMap.congr_fun h₁.split u
  refine ⟨period_matrix_col0, fun n => h₁.D' (h₁.D (h₁.G (U n))) + (h₁.H (U n) - w), fun n => h₁.D' (h₁.G (U n)), fun n => ?_, ?_⟩
  · beta_reduce
    rw [sub_eq_iff_eq_add]
    refine (sp (U n)).symm.trans ?_
    abel
  · beta_reduce
    have lt : δ < 1 := N.small.trans_lt (by norm_num)
    have t0 := ((((tendsto_pow_atTop_nhds_zero_of_lt_one N.nonneg lt).mul_const ‖β‖).const_mul δ).const_mul (h₁.γ + 1)).add hw' |>.const_mul 2
    simp only [zero_mul, mul_zero, add_zero] at t0
    refine squeeze_zero (fun n => seminorm_nonneg_seminorm_triangle_and_kernel _ _ _) (fun n => (seminorm_equivalence_factor_two N _).trans ?_) t0
    refine mul_le_mul_of_nonneg_left ((seminorm_triangle_ineq_add _ _ _ _).trans (add_le_add ?_ (le_of_eq ?_))) (by norm_num)
    · have d1 : h₁.D (h₁.D' (h₁.D (h₁.G (U n)))) = A (h.term A n β) := by
        have := congrArg h₁.D (sp (U n))
        rwa [map_add, map_add, term_app h₁.d_h_eq_zero, term_app h₁.sq, zero_add, zero_add, derivative_valuation_bound_derivative_valuation_height] at this
      have g := h₁.distance_p1X_2L (h₁.D' (h₁.D (h₁.G (U n))))
      rw [term_app h₁.h_d_prime_zero, term_app h₁.sq', d1, sub_zero, norm_zero, add_zero] at g
      have a1 : ‖A (h.term A n β)‖ ≤ δ * (δ ^ n * ‖β‖) := (operators_norm_bounded_by_delta_seminorm N _).1.trans (mul_le_mul_of_nonneg_left (hs n).2.2.2 N.nonneg)
      have a2 := mul_le_mul_of_nonneg_left a1 h₁.gamma_nonneg_2
      unfold inv_fun_decode
      rw [term_app h₁.sq', d1, norm_zero]
      linarith
    · unfold inv_fun_decode
      rw [map_sub, map_sub, term_app h₁.d_h_eq_zero, term_app h₁.h_d_prime_h_eq_zero, period_matrix_col0, period_matrix_col1, sub_zero, norm_zero, add_zero, add_zero]

theorem adjoint_identity_neg_DG_Aprime (N : perturbation_bound_data h h₁ P P' x x' A A' δ) (v z : S) : ⟪(-(h.D * h.G * A')) v, z⟫_ℂ = -⟪v, A (h.D' (h.G z))⟫_ℂ := by
  have c : Commute h.D' (h.D * h.D' + h.D' * h.D) := by
    change h.D' * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D'
    rw [mul_add, add_mul, ← mul_assoc h.D' h.D', mul_assoc h.D h.D', h.sq', zero_mul, mul_zero, add_zero, zero_add, mul_assoc]
  have c' : h.D' (h.G z) = h.G (h.D' z) := LinearMap.congr_fun (h.comm _ c).2.eq z
  change ⟪-(h.D (h.G (A' v))), z⟫_ℂ = _
  rw [inner_neg_left, h.adj _ _, h.weight_split_4 _ _, N.shift.weight_split_2.symm _ _, c']
end least_value_vanishing
open least_value_vanishing

theorem main_result_fock_space_operator_algebra_2 (hS : witt_vector_bounded_forms) : inner_product_approximation_bound_fock_space_operator_algebra := by
  intro S _ _ h h₁ P P' x x' A A' δ N β β' w w' hβ hβ' hw hw'
  obtain ⟨hs, -⟩ := hS S h h₁ P P' x x' A A' δ N β hβ
  obtain ⟨hs', -⟩ := hS S h.swap_2 h₁.swap_2 P' P (-x') (-x) A' A δ N.swap_2 β' hβ'
  obtain ⟨period_matrix_col0, r, k, hr, tr⟩ := F_b_relation hS N hβ hw
  obtain ⟨h_col0_eq_one, r', k', hr', r_component⟩ := F_b_relation hS N.swap_2 hβ' hw'
  have u0 : h.term A 0 β = β := rfl
  have v0 : h.swap_2.term A' 0 β' = β' := rfl
  have us : ∀ j, h.term A (j + 1) β = -(h.D' (h.G (A (h.term A j β)))) := fun j => by
    unfold cone_polynomial_data.term
    rw [pow_succ']
    rfl
  have perm_from_sum_and_group : ∀ j, h.swap_2.term A' (j + 1) β' = (-(h.D * h.G * A')) (h.swap_2.term A' j β') := fun j => by
    unfold cone_polynomial_data.term
    rw [pow_succ']
    rfl
  generalize hu : (fun j => h.term A j β) = u
  generalize ratio_le_sum_cross : (fun j => h.swap_2.term A' j β') = v
  have hu' : ∀ j, h.term A j β = u j := congrFun hu
  have hv' : ∀ j, h.swap_2.term A' j β' = v j := congrFun ratio_le_sum_cross
  simp only [hu', hv'] at hs hs' hr hr' u0 v0 us perm_from_sum_and_group
  have bu : ∀ j, inv_fun_decode h.D h.D' (u j) ≤ δ ^ j * ‖β‖ := fun j => (hs j).2.2.2
  have bv : ∀ j, inv_fun_decode h.D h.D' (v j) ≤ δ ^ j * ‖β'‖ := fun j => (seminorm_symmetric_seminorm_triangle_and_kernel h.D' h.D _).trans_le (hs' j).2.2.2
  replace r_component : Tendsto (fun n => inv_fun_decode h.D h.D' (r' n)) atTop (𝓝 0) := r_component.congr fun n => seminorm_symmetric_seminorm_triangle_and_kernel h.D h.D' _
  replace h_col0_eq_one : h₁.D' w' = 0 := h_col0_eq_one
  replace hr' : ∀ n, ∑ j ∈ Finset.range (n + 1), v j - r' n = w' + h₁.D' (k' n) := hr'
  have pair : ∀ y : Module.End ℂ S, Commute y h₁.D → ∀ n,
      ⟪∑ j ∈ Finset.range (n + 1), v j - r' n, y (∑ j ∈ Finset.range (n + 1), u j - r n)⟫_ℂ = ⟪w', y w⟫_ℂ := by
    intro y hy n
    have Y_function_D_at_s : ∀ z, y (h₁.D z) = h₁.D (y z) := fun z => LinearMap.congr_fun hy.eq z
    have z0 : h₁.D (y (w + h₁.D (k n))) = 0 := by rw [← Y_function_D_at_s, map_add h₁.D, period_matrix_col0, term_app h₁.sq, add_zero, map_zero]
    rw [hr, hr', inner_add_left, h₁.adj.symm (k' n) _, z0, inner_zero_right, add_zero, map_add, inner_add_right, Y_function_D_at_s, ← h₁.adj.symm w' _, h_col0_eq_one,
      inner_zero_left, add_zero]
  have tt := tr.prodMk_nhds r_component
  refine ⟨?_, fun y c hy hc => ?_⟩
  · have weight_equiv_negation : ∀ n, ⟪∑ j ∈ Finset.range (n + 1), v j, ∑ j ∈ Finset.range (n + 1), u j⟫_ℂ = ⟪β', β⟫_ℂ := by
      intro n
      have d0 : h.D' (∑ j ∈ Finset.range (n + 1), u j) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => (hs j).2.1
      have h0 : h.H (∑ j ∈ Finset.range (n + 1), u j) = β := by
        rw [Finset.sum_range_succ', map_add, map_sum, Finset.sum_eq_zero fun j _ => (hs j).2.2.1, zero_add, u0, hβ]
      generalize ∑ j ∈ Finset.range (n + 1), u j = U at d0 h0
      have one_le_I1 : ∀ j, ⟪v (j + 1), U⟫_ℂ = 0 := fun j => by
        rw [perm_from_sum_and_group]
        change ⟪-(h.D (h.G (A' (v j)))), U⟫_ℂ = 0
        rw [inner_neg_left, h.adj _ _, d0, inner_zero_right, neg_zero]
      have one_le_two_pow_nat : ⟪β', U⟫_ℂ = ⟪β', β⟫_ℂ := by rw [← h0, ← h.weight_split_5 β' U, hβ']
      rw [Finset.sum_range_succ', inner_add_left, sum_inner, Finset.sum_eq_zero fun j _ => one_le_I1 j, zero_add, v0, one_le_two_pow_nat]
    have hF : Continuous fun p : ℝ × ℝ => p.2 * p.1 + p.2 * (2 * (δ ^ 0 * ‖β‖)) + 2 * (δ ^ 0 * ‖β'‖) * p.1 := by fun_prop
    have t0 := (hF.tendsto (0, 0)).comp tt
    simp only [mul_zero, zero_mul, add_zero] at t0
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine ge_of_tendsto' t0 fun n => ?_
    have p1 : ⟪∑ j ∈ Finset.range (n + 1), v j - r' n, ∑ j ∈ Finset.range (n + 1), u j - r n⟫_ℂ = ⟪w', w⟫_ℂ := pair 1 (Commute.one_left _) n
    have g1 := (norm_le_seminorm_x _ _ _).trans (holds_commutation_under_algebra_map h.D h.D' u N.nonneg N.small (norm_nonneg _) bu 0 (n + 1))
    have g2 := (norm_le_seminorm_x _ _ _).trans (holds_commutation_under_algebra_map h.D h.D' v N.nonneg N.small (norm_nonneg _) bv 0 (n + 1))
    simp only [zero_add] at g1 g2
    have o := weight_equiv_negation n
    generalize ∑ j ∈ Finset.range (n + 1), u j = U at p1 g1 o
    generalize ∑ j ∈ Finset.range (n + 1), v j = V at p1 g2 o
    have e : ⟪w', w⟫_ℂ - ⟪β', β⟫_ℂ = ⟪r' n, r n⟫_ℂ - ⟪r' n, U⟫_ℂ - ⟪V, r n⟫_ℂ := by
      rw [← p1, ← o, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have hb : ∀ (p q : S) (a a' : ℝ), ‖p‖ ≤ a → ‖q‖ ≤ a' → ‖⟪q, p⟫_ℂ‖ ≤ a' * a := fun p q a a' h h' =>
      (norm_inner_le_norm q p).trans (mul_le_mul h' h (norm_nonneg _) ((norm_nonneg _).trans h'))
    rw [e]
    exact norm_sub_le_of_le (norm_sub_le_of_le (hb _ _ _ _ (norm_le_seminorm_x _ _ _) (norm_le_seminorm_x _ _ _)) (hb _ _ _ _ g1 (norm_le_seminorm_x _ _ _))) (hb _ _ _ _ (norm_le_seminorm_x _ _ _) g2)
  · rcases lt_or_ge c 0 with c0 | c0
    · have z : ∀ p : S, p = 0 := fun p => by
        by_contra hp
        have a1 := (norm_pos_iff.2 hp).trans_le (norm_le_seminorm_x h.D h.D' p)
        have a2 := (norm_nonneg _).trans (hc p p)
        have a3 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos c0 a1) a1
        linarith
      rw [z w', z β']
      simp
    have u1 : u 1 = -(h.D' (h.G (A (u 0)))) := us 0
    have primrec_snd_unpair : u 2 = -(h.D' (h.G (A (u 1)))) := us 1
    have v1 : v 1 = (-(h.D * h.G * A')) (v 0) := perm_from_sum_and_group 0
    have v2 : v 2 = (-(h.D * h.G * A')) (v 1) := perm_from_sum_and_group 1
    have J : ⟪β', cons_derivations (h.D' * h.G) A y β⟫_ℂ =
        ⟪v 0, y (u 0)⟫_ℂ + ⟪v 0, y (u 1)⟫_ℂ + ⟪v 1, y (u 0)⟫_ℂ + ⟪v 0, y (u 2)⟫_ℂ + ⟪v 1, y (u 1)⟫_ℂ + ⟪v 2, y (u 0)⟫_ℂ := by
      rw [v2, adjoint_identity_neg_DG_Aprime N, v1, adjoint_identity_neg_DG_Aprime N, adjoint_identity_neg_DG_Aprime N, adjoint_identity_neg_DG_Aprime N, primrec_snd_unpair, u1, u0, v0]
      simp only [cons_derivations, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_neg, inner_add_right, inner_sub_right, inner_neg_right, neg_neg]
      ring
    have hF : Continuous fun p : ℝ × ℝ => c * (δ ^ 0 * ‖β'‖ * (2 * (δ ^ 3 * ‖β‖) + p.1)) + c * (δ ^ 1 * ‖β'‖ * (δ ^ 2 * ‖β‖ + (2 * (δ ^ 3 * ‖β‖) + p.1))) +
        c * (δ ^ 2 * ‖β'‖ * (δ ^ 1 * ‖β‖ + (δ ^ 2 * ‖β‖ + (2 * (δ ^ 3 * ‖β‖) + p.1)))) +
        c * ((2 * (δ ^ 3 * ‖β'‖) + p.2) * (δ ^ 0 * ‖β‖ + (δ ^ 1 * ‖β‖ + (δ ^ 2 * ‖β‖ + (2 * (δ ^ 3 * ‖β‖) + p.1))))) := by fun_prop
    have t0 := ((hF.tendsto (0, 0)).comp tt).comp (tendsto_add_atTop_nat 2)
    refine (ge_of_tendsto' t0 fun n => ?_).trans ?_
    · have sp : ∀ (f : ℕ → S) (q : S), ∑ j ∈ Finset.range (n + 2 + 1), f j - q = f 0 + f 1 + f 2 + (∑ j ∈ Finset.range n, f (3 + j) - q) := fun f q => by
        rw [show n + 2 + 1 = 3 + n by ring, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        abel
      rw [← pair y hy (n + 2), J, sp, sp]
      exact monoid_inequality_bound h.D h.D' y c0 hc u v _ _ bu bv
        ((seminorm_triangle_ineq_sub _ _ _ _).trans (add_le_add (holds_commutation_under_algebra_map h.D h.D' u N.nonneg N.small (norm_nonneg _) bu 3 n) le_rfl))
        ((seminorm_triangle_ineq_sub _ _ _ _).trans (add_le_add (holds_commutation_under_algebra_map h.D h.D' v N.nonneg N.small (norm_nonneg _) bv 3 n) le_rfl))
    · have d0 := N.nonneg
      have d1 : δ ≤ 1 := N.small.trans (by norm_num)
      have d2 : δ ^ 2 ≤ 1 := pow_le_one₀ d0 d1
      have d3 : δ ^ 3 ≤ 1 := pow_le_one₀ d0 d1
      have M : 0 ≤ c * δ ^ 3 * ‖β'‖ * ‖β‖ := by positivity
      have := mul_le_mul_of_nonneg_right (show 6 + 5 * δ + 4 * δ ^ 2 + 4 * δ ^ 3 ≤ 20 by linarith) M
      refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
      simp only [add_zero]
      ring
end derivation_frame_existence.spectral_sl2_analytic
