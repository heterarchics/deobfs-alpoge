import Proofs.integral_matrix_determinant

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Metric Polynomial almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {D : data_bundle_almost_complex_lattice_automorphic} {V : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}

def matrix_map_subtype {n : ℕ} (G : sq_matrix n ℤ[X]) (q : ℤ[X]) (s : ℂ) : sq_matrix n ℂ := (aeval s q)⁻¹ • G.map (aeval s)
variable (V y) in
def cubic_rational_function_identity (N : ℝ) (M : sq_matrix D.n ℂ) : Prop := ∃ (α : sq_matrix D.n ℚ) (N' : ℕ), (N' : ℝ) ≤ N ∧ integral_matrix_structure D N' α ∧ map_ofReal_formula α = M ∧ ∀ x, x - y ∈ real_span_lie V → map_to_real_x α *ᵥ x - y ∈ real_span_lie V
section
variable {a : vec_2 D.n ℤ} {Y μ : ℕ} {G : sq_matrix D.n ℤ[X]} {q : ℤ[X]} {T : ℝ} (h : adjoin_element_structure D a Y G q μ) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem componentwise_approximation {m : ℕ} (l : Fin m) : compatible_family_truncated_gauge_approximation (4 * T)⁻¹ (2 * T) (fun z : Fin m → ℂ => matrix_map_subtype G q (z l)) 1
    fun w => (w l * μ) • ad D.L ℂ fun i => (a i : ℂ) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  have hG := fun i j => h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have lo := fun (z : Fin m → ℂ) (hz : z ∈ ball (0 : Fin m → ℂ) (4 * T)⁻¹) =>
    aeval_lower_bound_near_zero hq hT h.sz.2.1 ((norm_le_pi_norm z l).trans_lt (mem_ball_zero_iff.1 hz))
  have e : ∀ s i j, matrix_map_subtype G q s i j = (aeval s q)⁻¹ * aeval s (G i j) := fun _ _ _ => rfl
  have q0 : (q.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne h.sz.2.1)
  have o : ∀ i j, (((1 : sq_matrix D.n ℤ) i j : ℤ) : ℂ) = (1 : sq_matrix D.n ℂ) i j := fun i j => by simp [one_apply]
  have ring_int_embedding : ∀ i j, ((G i j).coeff 0 : ℂ) = q.coeff 0 * (1 : sq_matrix D.n ℂ) i j := fun i j => by
    rw [← o, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.cons_vector.1 i j)
  have delta_x_expansion_sum : ∀ i j, ((G i j).coeff 1 : ℂ) = q.coeff 1 * (1 : sq_matrix D.n ℂ) i j + μ * q.coeff 0 * (ad D.L ℤ a i j : ℂ) := fun i j => by
    rw [← o]; exact_mod_cast (congrFun₂ h.cons_vector.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : sq_matrix D.n ℤ) i j + μ * q.coeff 0 * ad D.L ℤ a i j)
  have spec_condition_a : 0 ≤ T := (sq_nonneg _).trans hT
  refine ⟨fun i j z hz => ?_, ⟨by positivity, fun z hz i j => ?_⟩, Matrix.ext fun i j => ?_, fun w i j => ?_⟩
  · have d : DifferentiableAt ℂ (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (z l) :=
      (((q.hasDerivAt_aeval (z l)).fun_inv (norm_pos_iff.1 (one_half_pos.trans_le (lo z hz).2))).fun_mul
        ((G i j).hasDerivAt_aeval (z l))).differentiableAt
    exact (DifferentiableAt.comp (f := fun z : Fin m → ℂ => z l) z d (differentiableAt_pi.1 differentiableAt_id l)).differentiableWithinAt
  · rw [e, norm_mul, norm_inv]
    exact mul_le_mul ((inv_anti₀ one_half_pos (lo z hz).2).trans_eq (by norm_num)) (A_monotone_in_degree (hG i j) hT (lo z hz).1) (norm_nonneg _) zero_le_two
  · rw [e, Pi.zero_apply, coefficient_zero_on_inr, coefficient_zero_on_inr, ring_int_embedding, inv_mul_cancel_left₀ q0]
  have d : HasDerivAt (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (μ * (ad D.L ℤ a i j : ℂ)) 0 :=
    (((a_le_t_minus_invR_times_J q).fun_inv ((coefficient_zero_on_inr q).trans_ne q0)).fun_mul (a_le_t_minus_invR_times_J (G i j))).congr_deriv (by
      simp only [coefficient_zero_on_inr, ring_int_embedding, delta_x_expansion_sum]
      field_simp
      ring)
  refine (d.comp_of_eq 0 (hasDerivAt_mul_const (w l)) (zero_mul _).symm).congr_deriv ?_
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map]
  show _ = w l * μ * (ad D.L ℤ a i j : ℂ)
  ring
theorem rational_point_approximation_analytic_polynomial_approximation (o : D.compatible_tau_lie V y) (ha : cast_vec_int_to_rat a ∈ V) (ν : ℕ) {Q : ℕ} (Q_nonneg_diagonal : 0 < Q) (hz : ‖(ν : ℂ) / Q‖ < (4 * T)⁻¹) :
    cubic_rational_function_identity V y ((Q ^ Y * T) ^ 2) (matrix_map_subtype G q (ν / Q)) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  obtain ⟨integer_matrix_one, lo⟩ := aeval_lower_bound_near_zero hq hT h.sz.2.1 hz
  have up := A_monotone_in_degree hq hT integer_matrix_one
  have c : (ν : ℂ) / Q = (((ν : ℚ) / Q : ℚ) : ℂ) := by simp
  rw [c, ← aeval_rat_cast_commute] at lo up
  have n0 : aeval ((ν : ℚ) / Q) q ≠ 0 := fun z => by rw [z, Rat.cast_zero, norm_zero] at lo; exact lo.not_gt one_half_pos
  obtain ⟨iso, ad, fx⟩ := h.aut _ n0
  obtain ⟨k, hk⟩ := exists_integer_multiple_of_aeval hq.1 ν Q_nonneg_diagonal
  choose A hA using fun i j => exists_integer_multiple_of_aeval (h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)).1 ν Q_nonneg_diagonal
  have kappa_injective : k ≠ 0 := Int.cast_ne_zero.1 (hk.trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne')) n0))
  refine ⟨_, k.natAbs ^ 2, ?_, ⟨iso.2.2, ?_, pow_pos (Int.natAbs_pos.2 kappa_injective) 2, of fun i j => k * A i j, Matrix.ext fun i j => ?_⟩,
    Matrix.ext fun i j => ?_, fun x hx => valuation_comap_le o ha ad fx hx⟩
  · rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, hk, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow,
      Rat.cast_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  · refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2 ?_))).ne_zero
    exact (Fintype.card_fin _).trans (iso.1.symm.trans (rank_eq_finrank_span_cols _))
  · show ((k * A i j : ℤ) : ℚ) = ((k.natAbs ^ 2 : ℕ) : ℚ) * ((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j))
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul, hA, hk]
    field_simp
  · show (((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j) : ℚ) : ℂ) = _
    rw [Rat.cast_mul, Rat.cast_inv, aeval_rat_cast_commute, aeval_rat_cast_commute, ← c]
    rfl
end
theorem pi_tensor_product {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ K : ℝ} {F A : ι → E → sq_matrix D.n ℂ} (h : ∀ l, compatible_family_truncated_gauge_approximation δ K (F l) 1 (A l))
    (s : Finset ι) : ∃ H, compatible_family_truncated_gauge_approximation δ ((D.n * K) ^ s.card) H 1 (fun w => ∑ l ∈ s, A l w) ∧
      ∀ z N, (∀ l, cubic_rational_function_identity V y N (F l z)) → cubic_rational_function_identity V y (N ^ s.card) (H z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, .const (by simp) fun i j => by rw [one_apply]; split_ifs <;> simp, fun _ _ _ => ⟨1, 1, by simp,
      ⟨⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y hy => ?_⟩, det_one.trans_ne one_ne_zero, one_pos, 1, ?_⟩,
        Matrix.map_one _ Rat.cast_zero Rat.cast_one, fun x hx => by rwa [coe_matrix_one, one_mulVec]⟩⟩
    · show map_to_real_x 1 *ᵥ y ∈ D.X
      rwa [coe_matrix_one, one_mulVec]
    · rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | insert l s n ih =>
    obtain ⟨H, a, b⟩ := ih
    refine ⟨fun z => F l z * H z, ?_, fun z N r => ?_⟩
    · simpa only [mul_one, one_mul, Finset.sum_insert n, Finset.card_insert_of_notMem n, pow_succ'] using (h l).mul a
    obtain ⟨α, N₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := r l
    obtain ⟨β, N₂, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := b z N r
    refine ⟨α * β, N₁ * N₂, ?_, a2.mul k_leq_R_bound, by rw [mapMatrix_mul, a3, card_le_two_pow_T], fun x hx => by rw [rat_det_mul, ← mulVec_mulVec]; exact a_le_t_minus_invR_times_J_with_Q _ (block_matrix_assembly x hx)⟩
    rw [Finset.card_insert_of_notMem n, pow_succ', Nat.cast_mul]
    exact mul_le_mul a1 bound_iterated (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a1)

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
