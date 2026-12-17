import Proofs.canonical_commutation_relations
set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace derivation_frame_existence.spectral_sl2_analytic.scaled_convexity_bound
open LinearMap
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {Q P : Module.End ℂ S}

theorem inv_2 (s : Q.IsSymmetric) (b : Function.Bijective Q) : ∃ B : Module.End ℂ S, Q * B = 1 ∧ B * Q = 1 ∧ B.IsSymmetric := by
  obtain ⟨U, rfl⟩ := (Module.End.isUnit_iff Q).2 b
  have e : ∀ x, U.1 (U⁻¹.1 x) = x := LinearMap.congr_fun U.mul_inv
  exact ⟨U⁻¹.1, U.mul_inv, U.inv_mul, fun x y => by conv_lhs => rw [← e y, ← s, e]⟩
theorem product_of_symmetric_is_symmetric (q : Q.IsSymmetric) : (Q * Q).IsSymmetric := fun x y => (q _ _).trans (q _ _)
theorem to_nat_primrec (q : Q.IsSymmetric) (p : P.IsSymmetric) (i : P * P = P) (u : S) : RCLike.re ⟪(Q * Q + P) u, u⟫_ℂ = ‖Q u‖ ^ 2 + ‖P u‖ ^ 2 := by
  conv_lhs => rw [← i]
  rw [LinearMap.add_apply, inner_add_left, Module.End.mul_apply, Module.End.mul_apply, q, p, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
theorem rational_theta_series (q : Q.IsSymmetric) (p : P.IsSymmetric) (i : P * P = P) {u : S} (h : (Q * Q + P) u = 0) : Q u = 0 ∧ P u = 0 := by
  have := to_nat_primrec q p i u
  rw [h, inner_zero_left, map_zero] at this
  exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖Q u‖, sq_nonneg ‖P u‖])),
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖Q u‖, sq_nonneg ‖P u‖]))⟩
theorem ring {R : Type} [Ring R] {L H B : R} (a : H * H = H) (b : L * H = 0) (c : H * L = 0) (d : (L + H) * B = 1) (e : B * (L + H) = 1) :
    H + L * (B - H) = 1 ∧ (B - H) * L = 1 - H ∧ H * (B - H) = 0 ∧ ∀ X, Commute X L → Commute X H ∧ Commute X (B - H) := by
  have f : H * B = H := by
    have := congrArg (H * ·) d
    simpa only [← mul_assoc, mul_add, a, c, zero_add, mul_one] using this
  have g : B * H = H := by
    have := congrArg (· * H) e
    simpa only [mul_assoc, add_mul, a, b, zero_add, one_mul] using this
  have d' : L * B = 1 - H := by rw [← d, add_mul, f, add_sub_cancel_right]
  have e' : B * L = 1 - H := by rw [← e, mul_add, g, add_sub_cancel_right]
  refine ⟨by rw [mul_sub, b, d', sub_zero, add_sub_cancel], by rw [sub_mul, c, e', sub_zero], by rw [mul_sub, f, a, sub_self], fun X x => ?_⟩
  have h1 : H * X * (1 - H) = 0 := by rw [← d', ← mul_assoc, mul_assoc H, x.eq, ← mul_assoc, c, zero_mul, zero_mul]
  have h2 : (1 - H) * (X * H) = 0 := by rw [← e', mul_assoc, ← mul_assoc L, ← x.eq, mul_assoc, b, mul_zero, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  rw [sub_mul, one_mul, sub_eq_zero, ← mul_assoc] at h2
  have h : Commute X H := h2.trans h1.symm
  refine ⟨h, Commute.sub_right ?_ h⟩
  show X * B = B * X
  rw [← one_mul (X * B), ← e, mul_assoc, ← mul_assoc _ X, ← (x.add_right h).eq, mul_assoc, d, mul_one]
theorem index_type_constructor {C : ℝ} (q : Q.IsSymmetric) (p : P.IsSymmetric) (i : P * P = P) [FiniteDimensional ℂ (range P)] (monoid_inequality_bound : ∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖P u‖))
    (coeff_map_sum : Function.Surjective (Q * Q + P : Module.End ℂ S)) : ∃ (H G : Module.End ℂ S) (γ : ℝ), 0 ≤ γ ∧ H.IsSymmetric ∧ G.IsSymmetric ∧ H + Q * Q * G = 1 ∧ Q * H = 0 ∧ H * G = 0 ∧
      (∀ X, Commute X (Q * Q) → Commute X H ∧ Commute X G) ∧ FiniteDimensional ℂ (range H) ∧ ∀ u, ‖u - H u‖ ≤ γ * ‖Q u‖ := by
  obtain ⟨B, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := inv_2 ((product_of_symmetric_is_symmetric q).add p) ⟨(injective_iff_map_eq_zero _).2 fun u h => norm_le_zero_iff.1 (by simpa [rational_theta_series q p i h] using monoid_inequality_bound u), coeff_map_sum⟩
  have e1 : ∀ u, Q (Q (B u)) + P (B u) = u := LinearMap.congr_fun box_power
  have e2 : ∀ u, B (Q (Q u)) + B (P u) = u := fun u => (map_add B _ _).symm.trans (LinearMap.congr_fun box_scalar_multiple u)
  have qq : ∀ u, Q (Q u) = 0 → Q u = 0 := fun u h => (rational_theta_series q (P := 0) .zero (mul_zero _) (by simpa using h)).1
  have : FiniteDimensional ℂ (ker Q) := Submodule.finiteDimensional_of_le (S₂ := (range P).map B) fun u h => ⟨P u, ⟨u, rfl⟩, by simpa [mem_ker.1 h] using e2 u⟩
  obtain ⟨H, hs, hk, hf, hn⟩ : ∃ H : Module.End ℂ S, H.IsSymmetric ∧ (∀ u, Q (H u) = 0) ∧ (∀ u, Q u = 0 → H u = u) ∧ ∀ u, ‖H u‖ ≤ ‖u‖ :=
    ⟨(ker Q).starProjection, (ker Q).starProjection_isSymmetric, (ker Q).starProjection_apply_mem, fun u h => Submodule.starProjection_eq_self_iff.2 h,
      (ker Q).norm_starProjection_apply_le⟩
  have hh : H * H = H := LinearMap.ext fun u => hf _ (hk u)
  have hq : ∀ u, H (Q u) = 0 := fun u => ext_inner_left ℂ fun v => by rw [← hs, ← q, hk, inner_zero_left, inner_zero_right]
  have pr : ∀ r : range P, P r = r := by
    rintro ⟨_, u, rfl⟩
    exact LinearMap.congr_fun i u
  have m_theorem : ∀ f, H f = 0 → ∃ v, Q (Q v) = f := fun f h => by
    let M : Module.End ℂ (range P) := (1 - P * B).restrict fun r m => sub_mem m ⟨_, rfl⟩
    have m1 : ∀ r, (M r : S) = Q (Q (B r)) := fun r => (eq_sub_of_add_eq (e1 r)).symm
    have ms : M.IsSymmetric := fun r s => by
      show ⟪(r : S) - P (B r), (s : S)⟫_ℂ = ⟪(r : S), (s : S) - P (B s)⟫_ℂ
      rw [inner_sub_left, inner_sub_right, p, ← p r, pr, pr, card_le_two_pow_threshold]
    obtain ⟨r, hr⟩ : (⟨P (B f), _, rfl⟩ : range P) ∈ range M := by
      rw [← (range M).orthogonal_orthogonal, ms.orthogonal_range]
      intro s m
      show ⟪(s : S), P (B f)⟫_ℂ = 0
      rw [← p, pr, ← card_le_two_pow_threshold, ← hf _ (qq _ ((m1 s).symm.trans (congrArg Subtype.val m))), hs, h, inner_zero_right]
    exact ⟨B f + B r, by rw [map_add, map_add, ← m1, hr, e1]⟩
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := inv_2 ((product_of_symmetric_is_symmetric q).add hs) ⟨(injective_iff_map_eq_zero _).2 fun u h => (hf u (rational_theta_series q hs hh h).1).symm.trans (rational_theta_series q hs hh h).2, fun f => by
    obtain ⟨v, ratio_le_sum_cross⟩ := m_theorem (f - H f) (by rw [map_sub, hf _ (hk f), sub_self])
    exact ⟨H f + (v - H v), by simp [hk, ratio_le_sum_cross, hf _ (hk _)]⟩⟩
  obtain ⟨r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := ring (L := Q * Q) hh (LinearMap.ext fun u => by simp [hk]) (LinearMap.ext fun u => hq _) g1 g2
  obtain ⟨c, c0, hc⟩ := (LinearMap.toContinuousLinearMap (((G - H) * Q).domRestrict (((range P).map B).map Q))).bound
  refine ⟨H, G - H, 4 * |C| + 2 * c, by positivity, hs, eta2_over_eta3_cubed.sub hs, r1, LinearMap.ext hk, real_inequality_convexity, zmod4_eval_ring_hom,
    Submodule.finiteDimensional_of_le (S₂ := ker Q) (by rintro _ ⟨u, rfl⟩; exact hk u), fun u => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = B (Q (Q u)) := ⟨_, rfl⟩
  have a1 := to_nat_primrec q p i y
  rw [show (Q * Q + P) y = Q (Q u) from hy ▸ e1 _, q] at a1
  replace a1 := a1.ge.trans (re_inner_le_norm _ _)
  have a2 : ‖Q y‖ ≤ ‖Q u‖ := abs_le_abs (by nlinarith [norm_nonneg (Q u), norm_nonneg (Q y), sq_nonneg ‖P y‖]) (by linarith [norm_nonneg (Q u), norm_nonneg (Q y)]) |>.trans_eq
    (abs_norm _) |>.trans' (le_abs_self _)
  have a3 : ‖P y‖ ≤ ‖Q u‖ := le_of_sq_le_sq (by nlinarith [norm_nonneg (Q u), sq_nonneg ‖Q y‖]) (norm_nonneg _)
  have a_le_t_minus_invR_times_J_with_Q : ‖y‖ ≤ |C| * (2 * ‖Q u‖) := (monoid_inequality_bound y).trans (mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C))
  have iterated_double_bound_ackermann_five : ‖u - y - H (u - y)‖ ≤ c * ‖Q (u - y)‖ := (congrArg norm (LinearMap.congr_fun r2 (u - y)).symm).trans_le
    (hc ⟨Q (u - y), _, ⟨P u, ⟨u, rfl⟩, eq_sub_of_add_eq' (hy ▸ e2 u)⟩, rfl⟩)
  have iterate_ack_four_le_ack_six : ‖Q (u - y)‖ ≤ 2 * ‖Q u‖ := by rw [map_sub]; linarith [norm_sub_le (Q u) (Q y)]
  rw [show u - H u = u - y - H (u - y) + (y - H y) by rw [map_sub]; abel]
  linarith [norm_add_le (u - y - H (u - y)) (y - H y), norm_sub_le y (H y), hn y, mul_le_mul_of_nonneg_left iterate_ack_four_le_ack_six c0.le]
theorem coprime_decomposition_bound_proved {D D' H : Module.End ℂ S} (a : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D' v⟫_ℂ) (a' : ∀ u v, ⟪D' u, v⟫_ℂ = ⟪u, D v⟫_ℂ) (s : D * D = 0) : D' * D' = 0 ∧ (D + D').IsSymmetric ∧
    (H.IsSymmetric → (D + D') * H = 0 → D * H = 0 ∧ D' * H = 0 ∧ H * D = 0 ∧ H * D' = 0) := by
  have s1 : ∀ u, D (D u) = 0 := LinearMap.congr_fun s
  refine ⟨LinearMap.ext fun v => ext_inner_left ℂ fun u => by rw [Module.End.mul_apply, ← a, ← a, s1, inner_zero_left, LinearMap.zero_apply, inner_zero_right],
    fun u v => by rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, a', add_comm], fun h z => ?_⟩
  have term_one_x : ∀ u, D' (H u) = -D (H u) := fun u => eq_neg_of_add_eq_zero_right (LinearMap.congr_fun z u)
  have total_scale : ∀ u, D (H u) = 0 := fun u => (inner_self_eq_zero (𝕜 := ℂ)).1 (neg_eq_zero.1 (by rw [← inner_neg_right, ← term_one_x, ← a, s1, inner_zero_left]))
  have power_p_minus_one_in_closure : ∀ u, D' (H u) = 0 := fun u => by rw [term_one_x, total_scale, neg_zero]
  exact ⟨LinearMap.ext total_scale, LinearMap.ext power_p_minus_one_in_closure, LinearMap.ext fun v => ext_inner_left ℂ fun u => by rw [Module.End.mul_apply, ← h, ← a', power_p_minus_one_in_closure, inner_zero_left, LinearMap.zero_apply, inner_zero_right],
    LinearMap.ext fun v => ext_inner_left ℂ fun u => by rw [Module.End.mul_apply, ← h, ← a, total_scale, inner_zero_left, LinearMap.zero_apply, inner_zero_right]⟩
end derivation_frame_existence.spectral_sl2_analytic.scaled_convexity_bound

theorem derivation_frame_existence.spectral_sl2_analytic.kahler_decomposition_alias : derivation_frame_existence.spectral_sl2_analytic.kahler_decomposition_exists := by
  intro S _ _ D D' π C a s p i _ monoid_inequality_bound coeff_map_sum
  obtain ⟨s', q, -⟩ := derivation_frame_existence.spectral_sl2_analytic.scaled_convexity_bound.coprime_decomposition_bound_proved (H := 0) a a.symm s
  obtain ⟨H, G, γ, g_at_base, hs, log2_color_count, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom, proper_subgroup_existence, distance_p1X_2L⟩ := derivation_frame_existence.spectral_sl2_analytic.scaled_convexity_bound.index_type_constructor q p i monoid_inequality_bound coeff_map_sum
  obtain ⟨term_one_x, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := (derivation_frame_existence.spectral_sl2_analytic.scaled_convexity_bound.coprime_decomposition_bound_proved a a.symm s).2.2 hs r2
  rw [show (D + D') * (D + D') = D * D' + D' * D by rw [add_mul, mul_add, mul_add, s, s', zero_add, add_zero]] at r1 zmod4_eval_ring_hom
  exact ⟨⟨D, D', H, G, γ, g_at_base, a, s, s', hs, log2_color_count, r1, term_one_x, total_scale, power_p_minus_one_in_closure, four_vector_interleave, real_inequality_convexity, zmod4_eval_ring_hom, proper_subgroup_existence, fun u => (distance_p1X_2L u).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) g_at_base)⟩, rfl, rfl⟩
