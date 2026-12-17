import Mathlib
import Proofs.constructible_zero_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Set ContinuousLinearMap

namespace galois_sum_bound

section
variable {X Y : Type} {C : auxiliary_sequence_data X} {D : auxiliary_sequence_data Y} {d e : ℕ} {f g : X → ℂ}

theorem pull (φ : Y → X) (h1 : MapsTo φ D.U C.U) (h2 : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {f : X → ℝ}
    (h : hermitian_complex_structure C d f) : hermitian_complex_structure D d fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen h => exact .gen (h2 _ h)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | mono h _ h' => exact h'.mono h
  | congr h _ h' => exact h'.congr fun y hy => h _ (h1 hy)

theorem adjoin_element_reduction_mod_p (r : X → ℂ) {f : X → ℝ} (h : hermitian_complex_structure C d f) : hermitian_complex_structure (C.adjoin_element_reduction_mod_p r) d f :=
  pull (C := C) (D := C.adjoin_element_reduction_mod_p r) id (fun _ h => h) (fun _ h => .inr (.inr h)) h

theorem ext {f : X → ℝ} (h : hermitian_complex_structure C d f) : hermitian_complex_structure (C.ext ℂ) d fun p => f p.1 :=
  pull (C := C) (D := C.ext ℂ) Prod.fst (fun _ h => h.1) (fun g h => .inl ⟨g, h, rfl⟩) h

theorem restriction_preserves_strong_property (r : X → ℂ) (h : weakly_constructible C d f) : weakly_constructible (C.adjoin_element_reduction_mod_p r) d f := fun l => adjoin_element_reduction_mod_p r (h l)
theorem extension_preserves_strong_property (h : weakly_constructible C d f) : weakly_constructible (C.ext ℂ) d fun p => f p.1 := fun l => ext (h l)
theorem projection_satisfies_strong_property : weakly_constructible (C.ext ℂ) 1 fun p => p.2 := fun l => .gen (.inr ⟨l, rfl⟩)
theorem mono (h : weakly_constructible C d f) (h' : d ≤ e := by norm_num) : weakly_constructible C e f := fun l => (h l).mono h'
theorem const_nat_is_pred (c : ℂ) : weakly_constructible C d fun _ => c := fun _ => (hermitian_complex_structure.const _).mono d.zero_le
theorem minor_determinant_bound (h : weakly_constructible C d f) (h' : ∀ x ∈ C.U, g x = f x) : weakly_constructible C d g :=
  fun l => (h l).congr fun x hx => congrArg l (h' x hx)
theorem add (h : weakly_constructible C d f) (h' : weakly_constructible C d g) : weakly_constructible C d fun x => f x + g x :=
  fun l => ((h l).add (h' l)).congr fun _ _ => map_add l _ _
theorem mu_smul (h : weakly_constructible C d f) (c : ℂ) : weakly_constructible C d fun x => c * f x := fun l => h (l.comp (mul ℝ ℂ c))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem product_in_larger_degree (nat_index_eq : threshold_at_least_one_diophantine_approximation) (h : weakly_constructible C d f) (h' : weakly_constructible C e g) : weakly_constructible C (d + e) fun x => f x * g x :=
  (nat_index_eq X C).2.2.2.2.2.2 d e f g h h'
theorem self (nat_index_eq : threshold_at_least_one_diophantine_approximation) (r : X → ℂ) : weakly_constructible (C.adjoin_element_reduction_mod_p r) 1 r :=
  ((nat_index_eq X _).2.2.2.1 1 r).2 ⟨.gen (.inl rfl), .gen (.inr (.inl rfl))⟩

end

variable {D : auxiliary_sequence_data ℂ} {r r' : ℂ → ℂ}

theorem lift_bijective_x {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (h : ∀ e, L e = w * e) : Function.Bijective L :=
  (funext h : ⇑L = _) ▸ mulLeft_bijective₀ w hw

theorem card_ge_three_bound {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt r (r' z) z) : ContDiffOn ℝ 1 r U :=
  (DifferentiableOn.contDiffOn (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    hU).restrict_scalars ℝ

theorem shift_deriv (nat_index_eq : threshold_at_least_one_diophantine_approximation) (hs : ∀ z ∈ D.U, two_pi_i * eta_to_fourth z ≠ 0) (hN : frame_structure_lift_frame_transfer D 10 inverse_2pi_i_eta) (h : weakly_constructible D 2 r)
    (h' : DifferentiableOn ℂ r D.U) : ∃ r', weakly_constructible D 12 r' ∧ ∀ z ∈ D.U, HasDerivAt r (two_pi_i * eta_to_fourth z * r' z) z :=
  have h1 := fun z hz => h'.hasDerivAt (hN.smooth.1.mem_nhds (x := z) hz)
  ⟨fun z => (two_pi_i * eta_to_fourth z)⁻¹ * deriv r z, fun l => ((nat_index_eq ℂ D).2.1 10 inverse_2pi_i_eta 2 _ hN (h l) 1).congr fun z hz => by
    rw [show fderiv ℝ (fun x => l (r x)) z = _ from (l.hasFDerivAt.comp z (h1 z hz).complexToReal_fderiv).fderiv]
    simp [inverse_2pi_i_eta, mul_comm], fun z hz => (h1 z hz).congr_deriv (mul_inv_cancel_left₀ (hs z hz) _).symm⟩

theorem gen_transfer_equal_span (pair_two_eq_add : main_inductive_statement_lift_frame_transfer) (hs : ∀ z ∈ D.U, two_pi_i * eta_to_fourth z ≠ 0) (hN : frame_structure_lift_frame_transfer D 20 inverse_2pi_i_eta)
    (h : ∀ z ∈ D.U, HasDerivAt r (two_pi_i * eta_to_fourth z * r' z) z) (h' : weakly_constructible (D.adjoin_element_reduction_mod_p r) 20 r') : frame_structure_lift_frame_transfer (D.adjoin_element_reduction_mod_p r) 20 inverse_2pi_i_eta :=
  (pair_two_eq_add.1 ℂ D 20 inverse_2pi_i_eta).2.1 r hN (card_ge_three_bound hN.smooth.1 h) fun e => minor_determinant_bound (mu_smul h' e) fun z hz => by
    have := hs z hz
    rw [(h z hz).complexToReal_fderiv.fderiv]
    change _ * (_ * e) = _
    generalize two_pi_i * eta_to_fourth z = w at *
    field_simp

theorem hensel_derivative_val_one_factorization (unit_ball_embedding : frame_transfer_lift_frame_transfer) (determinant_nat_abs : main_inductive_statement_lift_frame_transfer) (ackermann_8_realization : eight_dim_index) (hs : ∀ z ∈ D.U, two_pi_i * eta_to_fourth z ≠ 0) (hN : frame_structure_lift_frame_transfer D 20 inverse_2pi_i_eta)
    (hr : ContDiffOn ℝ 1 r D.U) {g : ℂ × ℂ → ℝ} (hg : hermitian_complex_structure (D.ext ℂ) 2 g) {c μ A B : ℂ × ℂ → ℂ}
    (hc : ContDiffOn ℝ 1 c {p | p.1 ∈ D.U ∧ 0 < g p}) (hA : weakly_constructible (D.ext ℂ) 30 A) (hB : weakly_constructible (D.ext ℂ) 30 B)
    {k : ℕ} (hk : k ≤ 30) {G : Fin k → ℂ × ℂ → ℝ} (hG : ∀ i, hermitian_complex_structure (D.ext ℂ) 2 (G i))
    (H : ∀ p : ℂ × ℂ, p.1 ∈ D.U → 0 < g p → μ p ≠ 0 ∧ B p ≠ 0 ∧ (∀ i, |G i p| ≤ 1) ∧ ∃ c' μ' : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt c c' p ∧ HasFDerivAt μ μ' p ∧ ∀ ζ, c' ζ = μ p * (A p * (two_pi_i * eta_to_fourth p.1) * ζ.1 + B p * ζ.2) ∧
        |(μ' ζ / μ p).im| ≤ ∑ i, |fderiv ℝ (G i) p ζ|) (h0 : ∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : auxiliary_sequence_data X}
    {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (hC : frame_structure_lift_frame_transfer C 30 ξ) (h : Monotone b ∧ uniform_zero_bound (C.prod_2 D) b) :
    (Monotone fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11)) ∧
      uniform_zero_bound (C.prod_2 (D.adjoin_element_reduction_mod_p r)) fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11) := by
  have h1 := (unit_ball_embedding ℂ ℂ D 20 inverse_2pi_i_eta (by norm_num) hN).2.1
  have h2 := (determinant_nat_abs.1 _ _ _ _).2.2 2 g h1.smooth hg ((determinant_nat_abs.1 _ _ _ _).1 30 (by norm_num)
    ((unit_ball_embedding _ ℂ _ 20 _ (by norm_num) h1).1 2 g hg).1)
  rw [show {x | x ∈ (D.ext ℂ).U ∧ 0 < g x} = {p | p.1 ∈ D.U ∧ 0 < g p} by simp [auxiliary_sequence_data.ext]] at h2
  have h3 : ∀ {d f}, hermitian_complex_structure (D.ext ℂ) d f → hermitian_complex_structure ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).implies_loc g).G⟩ d f :=
    pull (C := D.ext ℂ) (D := ⟨_, ((D.ext ℂ).implies_loc g).G⟩) id (fun _ h => ⟨And.left h, trivial⟩) fun _ h => .inr h
  choose h4 h5 reduction_coordinate_height_dichotomy c' μ' h7 z_sub_x_ne_zero h_sub_ne_zero using H
  refine ⟨fun M N e => Nat.mul_le_mul (by gcongr) (h.1 (by gcongr)), ackermann_8_realization X C D 1 b ξ _ r g c le_rfl h.1 hC
    hN.smooth hr hg h2 ⟨hc, μ, fun p => (A p * (two_pi_i * eta_to_fourth p.1)) • fst ℝ ℂ ℂ + B p • snd ℝ ℂ ℂ, k, G, hk,
      fun p hp => (z_sub_x_ne_zero p hp.1 hp.2).differentiableAt.differentiableWithinAt,
      fun p hp => ⟨h4 p hp.1 hp.2, fun ζ => (h7 p hp.1 hp.2).fderiv ▸ (h_sub_ne_zero p hp.1 hp.2 ζ).1⟩,
      fun e => minor_determinant_bound (fun l => h3 (add (mu_smul hA e.1) (mu_smul hB e.2) l)) fun p hp => ?_,
      fun i => ⟨h3 ((hG i).mono (by norm_num)), fun p hp => (reduction_coordinate_height_dichotomy p hp.1 hp.2 i).trans_eq Nat.cast_one.symm⟩,
      fun p hp ζ => (z_sub_x_ne_zero p hp.1 hp.2).fderiv ▸ (h_sub_ne_zero p hp.1 hp.2 ζ).2⟩ (fun z hz => ⟨(h0 z hz).1, (h0 z hz).2,
      lift_bijective_x (mul_ne_zero (h4 (z, _) hz (h0 z hz).1) (h5 (z, _) hz (h0 z hz).1)) fun e => ?_⟩) h.2⟩
  · change _ * (_ * e.1) + _ * e.2 = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hs _ hp.1), mul_comm, mul_comm (B p)]
  · rw [show fderiv ℝ (fun y => c (z, y)) _ = _ from ((h7 (z, _) hz (h0 z hz).1).comp _
      (hasFDerivAt_prodMk_right z (r z))).fderiv]
    simp [(h_sub_ne_zero _ _ _ _).1, mul_assoc]

theorem up {N x k : ℕ} (hN : 100 ≤ N) (h : x ≤ N ^ (k + 1)) : x ^ 11 + 100 ≤ N ^ ((k + 1) * 11 + 1) := by
  have h1 := Nat.pow_le_pow_left h 11
  have h2 := Nat.le_self_pow (n := (k + 1) * 11) (by omega) N
  rw [← pow_mul] at h1
  rw [pow_succ N]
  nlinarith

theorem monoid_inequality_bound {κ s L L' T' y q e e' w : ℂ} (hκ : ‖κ‖ ≤ 1) (h0 : κ * s ≠ 0) (hL : ‖L‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1)
    (hq : 1 / 2 ≤ ‖q‖) : |((κ * s * (-(2 * q) / (q ^ 2) ^ 2 * -(κ * (L * e' + y * (L' * e) - T' * e))) +
      (q ^ 2)⁻¹ * (κ * (s * w * e))) / (κ * s * (q ^ 2)⁻¹)).im| ≤
      |e'.re| + (|e'.im| + (|(w * e).im| + 4 * (‖L'‖ + ‖T'‖) * ‖e‖)) := by
  have h1 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 := norm_mul_le_of_le hκ (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hL (le_refl ‖e'‖))
    (norm_mul_le_of_le hy (norm_mul_le L' e))) (norm_mul_le T' e))
  generalize κ * (L * e' + y * (L' * e) - T' * e) = x at h4
  have h5 : ‖2 * x / q‖ ≤ 4 * ‖x‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith), Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  rw [show _ / (κ * s * (q ^ 2)⁻¹) = w * e + 2 * x / q by field_simp; ring, Complex.add_im]
  linarith [abs_add_le (w * e).im (2 * x / q).im, Complex.abs_im_le_norm (2 * x / q),
    Complex.norm_le_abs_re_add_abs_im e']

end galois_sum_bound

open galois_sum_bound

theorem modular_differential_system_main_conclusion : eisenstein_lambert_series → threshold_at_least_one_diophantine_approximation → zero_bound_transfer → implicit_function_bound → frame_transfer_lift_frame_transfer → main_inductive_statement_lift_frame_transfer → eight_dim_index → galois_sum_bound := by
  rintro ⟨ring_int_embedding, -⟩ nat_index_eq - index_degree unit_ball_embedding determinant_nat_abs ackermann_8_realization D ⟨hU, hB, hN, p2, main_composite_result_height_bounds, residual_vector, lam, h_poly_witness, a, g, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, d1, d2, hg, H⟩
  replace ring_int_embedding := fun z hz => ring_int_embedding z (hU hz)
  have t0 : two_pi_i ≠ 0 := Complex.two_pi_I_ne_zero
  have hs := fun z hz => mul_ne_zero t0 (ring_int_embedding z hz).1
  have hO := hN.smooth.1
  have integral_operator_analytic := fun z hz => left_ne_zero_of_mul_eq_one (H z hz).1
  obtain ⟨Y, eigenvalue_condition_pullback, homogeneous_valuation_norm_bounds⟩ := shift_deriv nat_index_eq hs hN field_extension_valuation_closure d1
  obtain ⟨Λ, h_lambda_2, h_shift_deriv_3⟩ := shift_deriv nat_index_eq hs hN existence_of_t_and_pi d2
  obtain ⟨Λ', h_shift_deriv_4, obtain_shift_deriv⟩ := shift_deriv nat_index_eq hs hN ev_negation_identity ((d2.inv integral_operator_analytic).congr fun z hz => eq_inv_of_mul_eq_one_right (H z hz).1)
  have kth_power_subalgebra_galois_action := fun z hz => (ring_int_embedding z hz).2.2.2.2.1
  have galois_root_adjoin := fun z hz => (ring_int_embedding z hz).2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = fun z => (threshold_count z - residual_vector z) * h_poly_witness z := ⟨_, rfl⟩
  have poly_f : ∀ z ∈ D.U, threshold_count z = residual_vector z + lam z * r z := fun z hz => by
    rw [hr, mul_left_comm, (H z hz).1]; ring
  have r1 := product_in_larger_degree nat_index_eq (restriction_preserves_strong_property r existence_of_t_and_pi) (self nat_index_eq r)
  have r2 : weakly_constructible (D.adjoin_element_reduction_mod_p r) 3 threshold_count := minor_determinant_bound (add (mono (restriction_preserves_strong_property r field_extension_valuation_closure)) r1) poly_f
  have real_inequality_convexity : ∀ z ∈ D.U, HasDerivAt r (two_pi_i * eta_to_fourth z * ((-1 / 12 * (threshold_count z * threshold_count z + e4_over_eta4_sq z) + -1 * Y z) * h_poly_witness z +
      lam z * r z * Λ' z)) z := fun z hz => (hr ▸ ((galois_root_adjoin z hz).fun_sub (homogeneous_valuation_norm_bounds z hz)).fun_mul (obtain_shift_deriv z hz) :
    HasDerivAt r _ z).congr_deriv (by rw [sub_eq_of_eq_add' (poly_f z hz)]; ring)
  have main_theorem_chain_2_main_implication_chains : ∀ z ∈ D.U, HasDerivAt (fun z => (eta_to_fourth z)⁻¹) (two_pi_i * eta_to_fourth z * (-1 / 6 * ((eta_to_fourth z)⁻¹ * threshold_count z))) z :=
    fun z hz => ((kth_power_subalgebra_galois_action z hz).fun_inv (ring_int_embedding z hz).1).congr_deriv (by have := (ring_int_embedding z hz).1; field_simp)
  have theta_nonvanishing_bound := (determinant_nat_abs.1 _ _ _ _).1 20 (by norm_num) hN
  have height_bound_implications := gen_transfer_equal_span determinant_nat_abs hs theta_nonvanishing_bound real_inequality_convexity (mono (add (mono (product_in_larger_degree nat_index_eq (add (mono (mu_smul (add (product_in_larger_degree nat_index_eq r2 r2)
    (mono (restriction_preserves_strong_property r p2))) _)) (mu_smul (restriction_preserves_strong_property r eigenvalue_condition_pullback) _)) (restriction_preserves_strong_property r ev_negation_identity))) (product_in_larger_degree nat_index_eq r1 (restriction_preserves_strong_property r h_shift_deriv_4))))
  have N2 := gen_transfer_equal_span determinant_nat_abs (D := D.adjoin_element_reduction_mod_p r) hs height_bound_implications main_theorem_chain_2_main_implication_chains (mono (mu_smul (product_in_larger_degree nat_index_eq (self nat_index_eq _) (restriction_preserves_strong_property _ r2)) _))
  have projective_three_points := gen_transfer_equal_span determinant_nat_abs (D := (D.adjoin_element_reduction_mod_p r).adjoin_element_reduction_mod_p fun z => (eta_to_fourth z)⁻¹) (r := id) (r' := fun z => two_pi_i⁻¹ * (eta_to_fourth z)⁻¹) hs N2
    (fun z hz => (hasDerivAt_id z).congr_deriv (by rw [← mul_inv, mul_inv_cancel₀ (hs z hz)]))
    (mono (mu_smul (restriction_preserves_strong_property _ (self nat_index_eq _)) _))
  have main_theorem_chain_3_main_implication_chains := self nat_index_eq (C := ((D.adjoin_element_reduction_mod_p r).adjoin_element_reduction_mod_p fun z => (eta_to_fourth z)⁻¹).adjoin_element_reduction_mod_p id) eta_to_fourth
  have hypotheses_implication_chain := product_in_larger_degree nat_index_eq main_theorem_chain_3_main_implication_chains (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ r2)))
  have e6_weight_finset := restriction_preserves_strong_property id (self nat_index_eq (C := D.adjoin_element_reduction_mod_p r) fun z => (eta_to_fourth z)⁻¹)
  have e7_weight_finset := product_in_larger_degree nat_index_eq e6_weight_finset (product_in_larger_degree nat_index_eq e6_weight_finset e6_weight_finset)
  have ideal_dimension_formula : ∀ i (p : ℂ × ℂ), p.1 ∈ D.U → ∀ ζ, fderiv ℝ (fun p : ℂ × ℂ => g i p.1) p ζ = fderiv ℝ (g i) p.1 ζ.1 :=
    fun i p hp ζ => DFunLike.congr_fun (((((nat_index_eq ℂ D).1 hN.smooth ℝ 2 _ (((nat_index_eq ℂ D).2.2.2.2.1 2 _).2
      (hg i))).differentiableOn one_ne_zero).hasFDerivAt (hO.mem_nhds hp)).comp p hasFDerivAt_fst).fderiv ζ
  have F : ∀ {f : ℂ → ℂ} {w} {p : ℂ × ℂ}, HasDerivAt f w p.1 → HasFDerivAt (fun p : ℂ × ℂ => f p.1)
    (w • fst ℝ ℂ ℂ) p := fun h => h.comp_hasFDerivAt _ hasFDerivAt_fst
  have cf : ∀ {f f' : ℂ → ℂ} {G : ℂ × ℂ → Prop}, (∀ z ∈ D.U, HasDerivAt f (f' z) z) →
      ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.1) {p | p.1 ∈ D.U ∧ G p} :=
    fun h => (card_ge_three_bound hO h).comp contDiffOn_fst fun _ h => h.1
  have C_times_plus_T_pow : ∀ z ∈ D.U, two_pi_i * eta_to_fourth z * (eta_to_fourth z * threshold_count z / 6) = eta_to_fourth z * (two_pi_i * eisenstein_e2 z / 6) := fun z hz => by
    rw [threshold_count, mul_div_cancel₀ _ (ring_int_embedding z hz).1]; ring
  refine ⟨(((D.adjoin_element_reduction_mod_p r).adjoin_element_reduction_mod_p fun z => (eta_to_fourth z)⁻¹).adjoin_element_reduction_mod_p id).adjoin_element_reduction_mod_p eta_to_fourth, rfl, (determinant_nat_abs.1 _ _ _ _).1 30 (by norm_num) (gen_transfer_equal_span determinant_nat_abs
      hs projective_three_points kth_power_subalgebra_galois_action (mono (minor_determinant_bound (mu_smul hypotheses_implication_chain 6⁻¹) fun _ _ => div_eq_inv_mul _ _))), mono (restriction_preserves_strong_property _ (self nat_index_eq _)),
    mono (minor_determinant_bound hypotheses_implication_chain fun z hz => (mul_div_cancel₀ _ (ring_int_embedding z hz).1).symm),
    mono (minor_determinant_bound (product_in_larger_degree nat_index_eq (product_in_larger_degree nat_index_eq main_theorem_chain_3_main_implication_chains main_theorem_chain_3_main_implication_chains) (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ p2))))) fun z hz => by
      have := (ring_int_embedding z hz).1; rw [e4_over_eta4_sq]; field_simp),
    mono (minor_determinant_bound (product_in_larger_degree nat_index_eq (product_in_larger_degree nat_index_eq main_theorem_chain_3_main_implication_chains (product_in_larger_degree nat_index_eq main_theorem_chain_3_main_implication_chains main_theorem_chain_3_main_implication_chains)) (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ (restriction_preserves_strong_property _ main_composite_result_height_bounds))))) fun z hz => by
      have := (ring_int_embedding z hz).1; rw [eta2_over_eta3_cubed]; field_simp),
    minor_determinant_bound (restriction_preserves_strong_property _ (product_in_larger_degree nat_index_eq e7_weight_finset e7_weight_finset)) fun z hz => by rw [← (ring_int_embedding z hz).2.1]; ring, fun X _ _ _ C ξ b hb hC hK => ?_⟩
  have hκ : ‖two_pi_i / 12‖ ≤ 1 := by
    simp [two_pi_i, abs_of_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have n1 : ∀ {y : ℂ}, 0 < 1 + -1 * (y.re * y.re + y.im * y.im) ↔ ‖y‖ < 1 := fun {y} => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← sq_lt_one_iff₀ (norm_nonneg y)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hq : ∀ p : ℂ × ℂ, p.1 ∈ D.U → ‖p.2‖ < 1 → 1 / 2 ≤ ‖1 - two_pi_i / 12 * ((p.1 - a) * eta_to_fourth p.1 * lam p.1 * p.2 -
      (p.1 - a) * eta_to_fourth p.1 * (threshold_count p.1 - residual_vector p.1))‖ := fun p h1 h2 => by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [sub_eq_of_eq_add' (poly_f _ h1), ← mul_assoc, ← mul_sub, norm_one, hr]
    linarith [norm_mul_le_of_le hκ (norm_mul_le_of_le (H _ h1).2.2.2.1 (norm_sub_le_of_le h2.le (H _ h1).2.1.le))]
  have hq' := fun p h1 h2 => norm_pos_iff.1 (one_half_pos.trans_le (hq p h1 h2))
  have L2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (kth_power_subalgebra_galois_action z hz)).fun_mul (h_shift_deriv_3 z hz)
  have iterated_tower_bounds := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (kth_power_subalgebra_galois_action z hz)).fun_mul
    ((galois_root_adjoin z hz).fun_sub (homogeneous_valuation_norm_bounds z hz))
  have y2 := add (mono (extension_preserves_strong_property field_extension_valuation_closure)) (product_in_larger_degree nat_index_eq (extension_preserves_strong_property existence_of_t_and_pi) projection_satisfies_strong_property)
  have K1 := hensel_derivative_val_one_factorization unit_ball_embedding determinant_nat_abs ackermann_8_realization hs theta_nonvanishing_bound (card_ge_three_bound hO real_inequality_convexity) (g := fun p => 1 + -1 * (p.2.re * p.2.re + p.2.im * p.2.im))
    (((hermitian_complex_structure.const 1).mono zero_le_two).add ((hermitian_complex_structure.const _).mul (((projection_satisfies_strong_property Complex.reCLM).mul
      (projection_satisfies_strong_property Complex.reCLM)).add ((projection_satisfies_strong_property Complex.imCLM).mul (projection_satisfies_strong_property Complex.imCLM)))))
    (μ := fun p => two_pi_i / 12 * eta_to_fourth p.1 * ((1 - two_pi_i / 12 * ((p.1 - a) * eta_to_fourth p.1 * lam p.1 * p.2 -
      (p.1 - a) * eta_to_fourth p.1 * (threshold_count p.1 - residual_vector p.1))) ^ 2)⁻¹)
    ((((contDiffOn_const (c := two_pi_i / 12)).mul (cf kth_power_subalgebra_galois_action)).mul (((cf homogeneous_valuation_norm_bounds).add ((cf h_shift_deriv_3).mul contDiffOn_snd)).sub
      (cf galois_root_adjoin))).mul ((contDiffOn_const.sub (contDiffOn_const.mul (((cf L2).mul contDiffOn_snd).sub
        (cf iterated_tower_bounds)))).inv fun p hp => hq' p hp.1 (n1.1 hp.2)))
    (add (add (mono (extension_preserves_strong_property eigenvalue_condition_pullback)) (mono (product_in_larger_degree nat_index_eq (extension_preserves_strong_property h_lambda_2) projection_satisfies_strong_property)))
      (mono (mu_smul (add (product_in_larger_degree nat_index_eq y2 y2) (mono (extension_preserves_strong_property p2))) 12⁻¹))) (mono (extension_preserves_strong_property existence_of_t_and_pi)) (k := 5) (by norm_num)
    (G := Fin.cons (Complex.reCLM.comp (snd ℝ ℂ ℂ)) (Fin.cons (Complex.imCLM.comp (snd ℝ ℂ ℂ)) fun i p => g i p.1))
    (Fin.cases (mono projection_satisfies_strong_property one_le_two Complex.reCLM) (Fin.cases (mono projection_satisfies_strong_property one_le_two Complex.imCLM)
      fun i => ext (hg i)))
    (fun p h1 h2 => by
      have h3 := n1.1 h2
      have h4 := hq' p h1 h3
      have h5 := mul_ne_zero (div_ne_zero t0 (by norm_num : (12 : ℂ) ≠ 0)) (ring_int_embedding _ h1).1
      have reduction_coordinate_height_dichotomy := ((((F (L2 _ h1)).fun_mul hasFDerivAt_snd).fun_sub (F (iterated_tower_bounds _ h1))).const_mul (two_pi_i / 12)).const_sub 1
      have h7 := (F (kth_power_subalgebra_galois_action _ h1)).const_mul (two_pi_i / 12)
      have z_sub_x_ne_zero := (hasDerivAt_inv h4).comp_hasFDerivAt p reduction_coordinate_height_dichotomy
      have h_sub_ne_zero := (HasDerivAt.fun_inv (c := fun x => x ^ 2) (hasDerivAt_pow 2 _)
        (pow_ne_zero 2 h4)).comp_hasFDerivAt p reduction_coordinate_height_dichotomy
      have eval_sum_result := (h7.fun_mul (((F (homogeneous_valuation_norm_bounds _ h1)).fun_add ((F (h_shift_deriv_3 _ h1)).fun_mul hasFDerivAt_snd)).fun_sub
        (F (galois_root_adjoin _ h1)))).fun_mul z_sub_x_ne_zero
      refine ⟨mul_ne_zero h5 (inv_ne_zero (pow_ne_zero 2 h4)), integral_operator_analytic _ h1, Fin.cases
        ((Complex.abs_re_le_norm _).trans h3.le) (Fin.cases ((Complex.abs_im_le_norm _).trans h3.le)
          (H _ h1).2.2.1), _, _, eval_sum_result, (h7.fun_mul h_sub_ne_zero :), fun ζ => ⟨?_, ?_⟩⟩
      · simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd',
          Function.comp_apply]
        generalize hQ : (1 : ℂ) - two_pi_i / 12 * _ = Q at h4
        rw [show Q⁻¹ = Q * (Q ^ 2)⁻¹ by field_simp]
        generalize (Q ^ 2)⁻¹ = W
        rw [← hQ]
        ring
      · rw [← (L2 _ h1).deriv, ← (iterated_tower_bounds _ h1).deriv, C_times_plus_T_pow _ h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ideal_dimension_formula _ p h1, ContinuousLinearMap.fderiv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]
        exact (monoid_inequality_bound hκ h5 (H _ h1).2.2.2.1 h3.le (hq p h1 h3)).trans
          (add_le_add_right (add_le_add_right ((H _ h1).2.2.2.2 ζ.1) _) _))
    (fun z hz => ⟨n1.2 (hr ▸ (H z hz).2.1), by simp only [← poly_f z hz, sub_self, mul_zero, zero_mul]⟩) hC
    ⟨fun _ _ h => hb (Nat.add_le_add_right h 100), hB X C b hC.smooth hb hK⟩
  have K2 := hensel_derivative_val_one_factorization unit_ball_embedding determinant_nat_abs ackermann_8_realization (D := D.adjoin_element_reduction_mod_p r) hs height_bound_implications (card_ge_three_bound hO main_theorem_chain_2_main_implication_chains) ((hermitian_complex_structure.const 1).mono zero_le_two)
    (μ := fun p => eta_to_fourth p.1) ((contDiffOn_snd.mul (cf kth_power_subalgebra_galois_action)).sub (contDiffOn_const (c := 1)))
    (mono (mu_smul (product_in_larger_degree nat_index_eq projection_satisfies_strong_property (extension_preserves_strong_property r2)) 6⁻¹)) (const_nat_is_pred 1) (by norm_num) (fun i => ext (adjoin_element_reduction_mod_p r (hg i)))
    (fun p h1 _ => ⟨(ring_int_embedding _ h1).1, one_ne_zero, (H _ h1).2.2.1, _, _,
      (hasFDerivAt_snd.fun_mul (F (kth_power_subalgebra_galois_action _ h1))).sub_const 1, F (kth_power_subalgebra_galois_action _ h1), fun ζ => ⟨by simp; ring, by
        simp only [ideal_dimension_formula _ p h1, C_times_plus_T_pow _ h1, smul_apply, smul_eq_mul, mul_assoc (eta_to_fourth _), mul_div_cancel_left₀ _ (ring_int_embedding _ h1).1]
        exact (le_add_of_nonneg_right (by positivity)).trans ((H _ h1).2.2.2.2 ζ.1)⟩⟩)
    (fun z hz => ⟨one_pos, sub_eq_zero.2 (inv_mul_cancel₀ (ring_int_embedding z hz).1)⟩) hC K1
  have base_case_prop := hensel_derivative_val_one_factorization unit_ball_embedding determinant_nat_abs ackermann_8_realization (D := (D.adjoin_element_reduction_mod_p r).adjoin_element_reduction_mod_p fun z => (eta_to_fourth z)⁻¹) hs N2 contDiffOn_id
    ((hermitian_complex_structure.const 1).mono zero_le_two) (μ := fun _ => 1) (contDiffOn_snd.sub contDiffOn_fst)
    (mono (mu_smul (extension_preserves_strong_property (self nat_index_eq _)) (-two_pi_i⁻¹))) (const_nat_is_pred 1) (G := Fin.elim0) (Nat.zero_le _) (fun i => i.elim0)
    (fun p h1 _ => ⟨one_ne_zero, one_ne_zero, fun i => i.elim0, _, _, hasFDerivAt_snd.fun_sub hasFDerivAt_fst,
      hasFDerivAt_const _ _, fun ζ => ⟨by
        rw [neg_mul, neg_mul, ← mul_inv, inv_mul_cancel₀ (hs _ h1)]; simp [neg_add_eq_sub], by simp⟩⟩)
    (fun z _ => ⟨one_pos, sub_self z⟩) hC K2
  have residue_ring_homomorphism := (index_degree _ _ _ 2 ((unit_ball_embedding X ℂ C 30 ξ (by norm_num) hC).2.2 _ _ ((determinant_nat_abs.1 _ _ _ _).1 30 (by norm_num)
    projective_three_points)).1.smooth).1 (fun p => eta_to_fourth p.2) _ ((card_ge_three_bound hO kth_power_subalgebra_galois_action).comp contDiffOn_snd fun _ h => h.2)
    (add (product_in_larger_degree nat_index_eq (extension_preserves_strong_property (f := fun p : X × ℂ => (eta_to_fourth p.2)⁻¹) fun l => pull (D := C.prod_2 _) Prod.snd (fun _ h => h.2) (fun g h => .inr ⟨g, h, rfl⟩)
      (e6_weight_finset l)) projection_satisfies_strong_property)
      (const_nat_is_pred (-1))) (fun p hp => ⟨add_neg_eq_zero.2 (inv_mul_cancel₀ (ring_int_embedding _ hp.2).1),
        lift_bijective_x (inv_ne_zero (ring_int_embedding _ hp.2).1) fun e => DFunLike.congr_fun (((hasDerivAt_id' _).const_mul
          (eta_to_fourth p.2)⁻¹).add_const (-1)).complexToReal_fderiv.fderiv e |>.trans (by simp)⟩) base_case_prop.2
  rw [show ∀ D : auxiliary_sequence_data ℂ, C.prod_2 (D.adjoin_element_reduction_mod_p eta_to_fourth) = (C.prod_2 D).adjoin_element_reduction_mod_p fun p => eta_to_fourth p.2 from fun D => congrArg (auxiliary_sequence_data.mk _)
    (Set.ext fun h => by simp [auxiliary_sequence_data.adjoin_element_reduction_mod_p, auxiliary_sequence_data.prod_2, or_left_comm])]
  refine fun M W _ _ _ h V _ _ _ F hF Z morphism_evaluation_at_points => (residue_ring_homomorphism M W h V F hF Z morphism_evaluation_at_points).trans ?_
  have e0 : 100 ≤ M + 100 := by omega
  have e1 : M + 2 + 2 + 30 ≤ (M + 100) ^ (0 + 1) := by simp
  have e2 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (galois_sum_bound.up e0 e1)
  have phi_preserves_sum_condition := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (galois_sum_bound.up e0 e2)
  simp only [one_mul, ← mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) phi_preserves_sum_condition) 4).trans ?_)
    (hb ((galois_sum_bound.up e0 phi_preserves_sum_condition).trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

end bounded_height_finiteness.K
