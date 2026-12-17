import Proofs.coeff_height_bounds
import Proofs.coefficient_height_bounds
import Proofs.diophantine_approximation_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.T
open height_chain_conjectures.K
open E291425 (dual_algebraic_closure_Q)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finsupp_zmod_p K N)}

theorem fin_measurable : approximation_germ_main.height_bound_statement_approximation_germ_main := by
  intro δ b extended_derivation_on
  obtain ⟨C₀, h₀⟩ : ∃ C₀, ∀ e ≤ δ ^ 2, 2 * (height_chain_conjectures.X.lower_half_digit 1 e + e) + const_nat_is_pred 1 (height_chain_conjectures.X.lower_half_digit 1 e + e) ≤ C₀ :=
    ⟨_, fun e h => Finset.le_sup (f := fun e => 2 * (height_chain_conjectures.X.lower_half_digit 1 e + e) + const_nat_is_pred 1 (height_chain_conjectures.X.lower_half_digit 1 e + e))
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have i := polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth
  have k := polynomially_bounded_transcendence_valuation_bounds.const
  have p1 := (i.add (k 1)).pow 2
  obtain ⟨c, hc⟩ := (((k (2 * C₀)).mul i).add (i.mul ((((((k 3).mul (i.mul (k b))).add (k ((b + 1) ^ 3))).add
    (((i.mul (k b)).add p1).mul (k b))).add (k 1)).add ((k b).mul ((((k 3).mul p1).mul (i.add (k 1))).add
      (((k 3).mul p1).pow 2)))))).chain_module_at_index
  clear i k p1
  refine ⟨c + C₀ + δ ^ b + 2, fun n d hn q H j r t scale_integer_matrix field_hom_surjective_on_algebraic inv hH bool_flag_fin4 valuation_discriminant_bound_in_char_zero z => ?_⟩
  have mp := fun i => degree_m_positive (d.C.C i)
  have D1 : 0 < d.D := (mp 0).trans_le (d.C.le 0 (Nat.zero_le _))
  have intermediate_field_witness : (1 : ℝ) ≤ δ ^ d.J := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  obtain ⟨sc_inv_lam_pow_le_one, subfield_containment_prop⟩ := d.one
  have H0 : 0 ≤ H := (reduction_valuation_roth.abs_log_height_nonneg _).trans hH
  obtain rfl | t0 := eq_or_ne t 0
  · exact height_zero_is_zero_height_integer_embedding.trans_le (by positivity)
  have j_invariant_shifted_product : b ≤ d.J := (Nat.pow_le_pow_iff_right extended_derivation_on).1
    (le_trans (by omega) ((Nat.le_mul_of_pos_right n (Nat.pow_pos D1)).trans d.sigma_tendsto_at_top))
  have det_nonzero_adjoin : ∀ i ≤ 3 * d.J, ∀ x, x ≤ n → field_data (x * d.D) (d.C.X i) := fun i a x y => (d.C.gen i a).1.mono (Nat.mul_le_mul y
    ((Nat.le_mul_of_pos_left _ Module.finrank_pos).trans (Nat.le_self_pow (by omega) _))) subset_rfl
  let s : ℕ → finsupp_zmod_p dual_algebraic_closure_Q 1 := fun i => i.rec t fun i y => ((d.C.φ (j + i)).map d.σ).H_det_one y
  have hs : ∀ i, j + i ≤ 3 * d.J → s i ≠ 0 ∧
      (∃ c : dual_algebraic_closure_Q, (d.C.C (j + i)).scaled_y0 (s i) = c • (d.f.up d.σ)^[i] ((d.C.C j).scaled_y0 t)) ∧ δ ^ i *
        (d.C.m j * kigami_limit_function t - d.D * (C₀ * (d.τ + 1))) ≤ d.C.m (j + i) * kigami_limit_function (s i) - d.D * (C₀ * (d.τ + 1)) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨t0, ⟨1, (one_smul _ _).symm⟩, by rw [pow_zero, one_mul]; rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨a1, ⟨c, a2⟩, a3⟩ := ih (by omega)
      obtain ⟨c', a_le_t_minus_invR_times_J_with_Q⟩ := step_scalar_relation d.C (j := j + i) a (s i)
      obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, -⟩ := d.C.step (j + i) a
      refine ⟨homogeneous_injective_system.eval_map_nonzero _ a1, ⟨c' * c ^ δ, a_le_t_minus_invR_times_J_with_Q.trans ?_⟩, ?_⟩
      · rw [a2, Function.iterate_succ_apply', ← smul_smul]
        exact congrArg _ (funext fun l => by
          simp only [rigid_polynomial_system.up, ← eval_map, eval_smul_homogeneous_height_chain_conjectures ((d.f.hom l).map d.σ), Pi.smul_apply, smul_eq_mul])
      have := h₀ _ box_scalar_multiple
      have complex_expression_le_bound := (height_bound_under_map_coefficient_height_bounds (σ := d.σ) (Nat.pos_of_ne_zero fun w => (Nat.mul_pos (show 0 < δ by omega)
        (mp (j + i))).ne' (by rw [← box_power, w, zero_mul])) card_le_two_pow_threshold
        ((det_nonzero_adjoin _ (by omega) _ (by omega)).mono (Nat.le_mul_of_pos_right _ D1) subset_rfl) (d.low _ (by omega)) (d.low _ a)
        a1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_add_le_right this)) (by positivity)) _)
      have bound_le_two_pow_threshold := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (d.C.le _ a)) (show 0 ≤ C₀ * (d.τ + 1) by positivity)
      have poly_struct_invariance := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ δ by exact_mod_cast extended_derivation_on)
        (show 0 ≤ d.D * (C₀ * (d.τ + 1)) by positivity)
      replace complex_expression_le_bound := mul_le_mul_of_nonneg_left complex_expression_le_bound (d.C.m (j + i + 1)).cast_nonneg
      rw [← mul_assoc, ← Nat.cast_mul, mul_comm (d.C.m _), box_power, Nat.cast_mul] at complex_expression_le_bound
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left a3 δ.cast_nonneg).trans ?_
      change _ ≤ d.C.m (j + i + 1) * kigami_limit_function (homogeneous_injective_system.H_det_one _ _) - _
      change (d.C.m (j + i + 1) : ℝ) * _ ≤ _ at bound_le_two_pow_threshold
      linarith
  have u := scale_integer_matrix.2.aeval _ (homogeneous_injective_system.linear_map_preserves_reduction d.g).hom
  have u0 := (homogeneous_injective_system.linear_map_preserves_reduction d.g).bind_nonzero one_pos scale_integer_matrix.1
  obtain ⟨i, hi⟩ : ∃ i : Fin (b + 1), ¬ map d.σ (d.C.C (j + (d.J + i))).q ∣ bind₁ (homogeneous_injective_system.linear_map_preserves_reduction d.g).F q := by
    by_contra! w
    have := (totalDegree_le_of_dvd_of_isDomain (Fintype.prod_dvd_of_isRelPrime (fun i l e =>
      (d.C.C _).prime.irreducible.isRelPrime_iff_not_dvd.2 fun x => e (Fin.ext (by
        have := d.C.ne _ (by omega) _ (by omega) (associated_implies_divisibility _ _ ((d.C.C _).prime.associated_of_dvd (d.C.C _).prime x))
        omega))) w) u0).trans u.totalDegree_le
    rw [(IsHomogeneous.prod _ _ _ fun i _ => (d.C.C _).hom.2.map d.σ).totalDegree
      (Finset.prod_ne_zero_iff.2 fun i _ => (d.C.C _).prime.ne_zero)] at this
    have := (Finset.card_nsmul_le_sum _ _ 1 fun i _ => mp _).trans this
    simp at this
    omega
  have lv : j + (d.J + i) ≤ 3 * d.J := by omega
  have squared_base_times_linear_param := d.C.le _ lv
  obtain ⟨-, ⟨c', a2⟩, a3⟩ := hs _ lv
  obtain ⟨y, ρ, product_triple_homomorphism, e, hy⟩ := auxiliary_polynomial_existence_coefficient_height_bounds (d.C.C (j + (d.J + i))) ((det_nonzero_adjoin _ lv 2 (by omega)).mono (by omega) subset_rfl)
    (d.low _ lv) d.g (by positivity) fun x a => d.flat _ (by
      obtain ⟨k, l, c, kl, w⟩ := ((d.C.gen _ lv).2 x a).2
      have sc := fun n => Function.Semiconj.iterate_right (f := (d.σ ∘ ·)) (ga := d.f.H_det_one) (gb := d.f.up d.σ)
        (fun x => funext fun i => eval₂_comp _ _ _) n fun l => eval x ((d.C.C (j + (d.J + i))).ι l)
      refine ⟨k, l, d.σ c, kl, ?_⟩
      rw [show (d.C.C _).scaled_y0 (d.σ ∘ x) = d.σ ∘ _ from funext fun l => (eval₂_comp _ _ _).symm, ← sc, ← sc, w]
      exact funext fun _ => map_mul d.σ _ _)
  have ev : ∀ x, eval x (bind₁ (main_result_134 y) q) = ρ ^ q.totalDegree * eval (d.g.1 *ᵥ (d.C.C _).scaled_y0 x) q := fun x => by
    rw [eval_bind_one_eq_ev_compose, e, eval_smul_homogeneous_height_chain_conjectures scale_integer_matrix.2]
  have a_le_t_minus_invR_times_J_with_Q := eval_root_degree_bound scale_integer_matrix.2 y (fun w => hi (homogeneous_poly_divisibility _ u (MvPolynomial.funext fun x => by
    rw [eval_bind1_map_commute, homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, homogeneous_injective_system.gl_to_linear_map_apply, map_zero]
    exact (mul_eq_zero.1 ((ev x).symm.trans (by rw [w, map_zero]))).resolve_left (pow_ne_zero _ product_triple_homomorphism)))) (t := s (d.J + i)) (by
    rw [ev, a2, mulVec_smul, eval_smul_homogeneous_height_chain_conjectures scale_integer_matrix.2, Nat.le_induction (P := fun l _ => eval (d.g.1 *ᵥ (d.f.up d.σ)^[l]
      ((d.C.C j).scaled_y0 t)) q = 0) z (fun l _ h => Function.iterate_succ_apply' _ _ _ ▸ inv _ h) _ (by omega), mul_zero,
      mul_zero])
  have iterated_double_bound_ackermann_five : kigami_limit_function (s (d.J + i)) ≤ root_of_mapped_polynomial b d.D + (H + b * (3 * (d.D + 1) ^ 2 * (d.U + d.D * d.τ) + (3 * (d.D + 1) ^ 2) ^ 2)) :=
    a_le_t_minus_invR_times_J_with_Q.trans (add_le_add (Nat.cast_le.2 (by unfold root_of_mapped_polynomial; gcongr)) (add_le_add hH (mul_le_mul (Nat.cast_le.2 field_hom_surjective_on_algebraic)
      (hy.trans (by gcongr)) (height_chain_conjectures.X.height_nonneg_homogeneous_ideal_membership_4 _) b.cast_nonneg)))
  replace hc : (2 * C₀ * d.D + d.D * (root_of_mapped_polynomial b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) : ℝ) ≤
      (c + C₀ + δ ^ b + 2 : ℕ) * d.D ^ (c + C₀ + δ ^ b + 2) := by
    exact_mod_cast (hc _ D1).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right D1 (by omega)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  have spec_condition_a : 0 ≤ (d.U + H) / δ ^ d.J := by positivity
  have T1 : d.τ + (d.U + H) ≤ δ ^ (d.J + i) * (d.τ + (d.U + H) / δ ^ d.J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega))
      (Nat.le_add_right d.J i)) (by positivity))
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) intermediate_field_witness) _
  generalize (d.U + H) / δ ^ d.J = W at *
  have iterate_ack_four_le_ack_six : kigami_limit_function (s (d.J + i)) ≤ (root_of_mapped_polynomial b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) *
      (d.τ + (d.U + H)) := by
    rw [add_mul, add_mul, add_assoc, mul_assoc, add_mul, mul_assoc _ _ (_ + _), add_comm (d.D : ℝ) 1, add_mul 1]
    rw [add_comm (d.D : ℝ) 1] at iterated_double_bound_ackermann_five
    refine iterated_double_bound_ackermann_five.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) ?_)
    gcongr
    exacts [by linarith, by linarith, by linarith, le_mul_of_one_le_right (by positivity) (by linarith)]
  have a7 := le_of_mul_le_mul_left ((a3.trans (sub_le_self _ (by positivity))).trans ((mul_le_mul (Nat.cast_le.2 squared_base_times_linear_param)
    (iterate_ack_four_le_ack_six.trans (mul_le_mul_of_nonneg_left T1 (by positivity))) (height_chain_conjectures.X.height_nonneg_homogeneous_ideal_membership_4 _) (Nat.cast_nonneg _)).trans_eq (by
      rw [← mul_assoc, mul_left_comm]))) (by positivity)
  have iterated_ackermann_bound_galois_descent_iterated_bounds : kigami_limit_function t ≤ d.C.m j * kigami_limit_function t := le_mul_of_one_le_left (height_chain_conjectures.X.height_nonneg_homogeneous_ideal_membership_4 _) (Nat.one_le_cast.2 (mp j))
  change kigami_limit_function t ≤ _
  nlinarith [mul_nonneg (mul_nonneg d.D.cast_nonneg C₀.cast_nonneg) (show 0 ≤ d.τ - 1 + 2 * W by linarith)]
theorem good_triple_implies_height_bound : approximation_germ_main.implication_to_main_conclusion := fun _ => fin_measurable

end height_chain_conjectures.T
