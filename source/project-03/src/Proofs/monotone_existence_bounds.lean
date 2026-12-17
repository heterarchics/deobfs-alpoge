module
public import Proofs.iterated_log_bound_growth
public import Proofs.lattice_point_bound

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem monotone_in_Q_preserves_structure {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : reduced_basis_structure E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    reduced_basis_structure E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  coordinate_norm_upper_bound v c a := (h.coordinate_norm_upper_bound v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem frame_indexing_data.main_existence_theorem_linear_recurrence_and_polynomial_bounds_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : frame_indexing_data F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ b) (hm : m ≤ b) (hn : n ≤ b) (hB : B ≤ b)
    (hd : finrank ℚ F ≤ b) (h_n_le_d : n * D ≤ B) (hdisc : Real.log (discr F).natAbs ≤ max 1 J)
    (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) (hu : LinearIndependent F u) (h_deformation : Submodule.span F (Set.range u) = E)
    (pred_trace : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → (make_size_from_height_scaled F J).poly_height_instance.size
      ((S.frame c).trace_polynomial (∏ a, (S.frame c).triv k (u a) ^ γ a)) ≤ b) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) F),
      reduced_basis_structure E (S.closure_system_sublattice E k) (S.norm B k)
        ((iterated_99_composition^[2] G b : ℕ) * ((discr F).natAbs : ℝ) ^ iterated_99_composition^[2] G b) f lam ∧
      (∀ a, f a = ∑ c, P a c • u c) ∧ (∀ a c, (make_size_from_height_scaled F J).size (P a c) ≤ iterated_99_composition^[2] G b) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (iterated_99_composition^[2] G b : ℕ) * max 1 J := by
  set L := max 1 J with hessian_def
  have hL : (1 : ℝ) ≤ L := le_max_left _ _
  have hH := hG.iterated_99_composition
  set c := iterated_99_composition G b with h_c_def_4
  set q := iterated_99_composition^[2] G b with hq_def
  have norm_inv_two_complex_le_one : 2 ≤ c := by have := hH.g_lower_bound_linear b; omega
  have q_lam_sq_nonneg : G^[1 + 40] b ≤ c := hG.bounded_iterate_implies_one_step (by norm_num) le_rfl
  have cq_ne_zero : 11 * c ≤ q := by
    have h1 : c ≤ (iterated_99_composition G)^[2] b := hH.up (i := 1) le_rfl (by omega)
    have h2 : 11 ≤ (iterated_99_composition G)^[2] b := hH.iterate_bound_1000 (i := 0) (by norm_num)
    exact hG.bounded_composite_iterate_bound (k := 1) (n := 3) (by norm_num) (hH.dual_scalar_mul_le h2 h1)
  obtain ⟨M, hM, theta_series_eq⟩ := frame_indexing_data.existence_of_log_bound_with_submodule_condition hG (i := 1) (hG.weight_dominate 1 hΦ) (hG.weight_dominate 1 hm)
    (hG.weight_dominate 1 hn) (hG.weight_dominate 1 hB) (hG.weight_dominate 1 hd) h_n_le_d hE hu h_deformation
    fun c γ hγ j => (make_size_from_height_scaled F J).coeff_bound_via_house hG (i := 0) (pred_trace c γ hγ) j
  obtain ⟨f, lam, hf⟩ := theta_series_eq.existence_lattice_point_bound hG hd hm (fun v s t => frame_indexing_data.val_norm_add_le_max s t)
    (fun v a s => frame_indexing_data.norm_scalar_mul_schneider_lakserman_estimate a s)
  obtain ⟨P, -, hP, -, h_nonvanishing_11, -⟩ := theta_series_eq.good_basis_change_of_basis_with_height_bound hf
  have hD1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have supported_by_k : (c : ℝ) ≤ c * L := le_mul_of_one_le_right hc0.le hL
  have h_log_eq : Real.log ((c : ℝ) * ((discr F).natAbs : ℝ) ^ c) ≤ 2 * (c * L) := by
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ (by positivity)), Real.log_pow]
    have h1 := Real.log_le_self hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdisc hc0.le
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast theta_series_eq.pos
  have h_log_nonneg_3 : Real.log M ≤ c * L :=
    hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast q_lam_sq_nonneg) (zero_le_one.trans hL))
  have log_nonneg_2 := Real.log_nonneg hM1
  have h_q_ne_zero : 11 * (c * L) ≤ q * L := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast cq_ne_zero : ((11 * c : ℕ) : ℝ) ≤ q) (zero_le_one.trans hL)
    push_cast at this
    linarith
  have h_val_ne_zero_2 : c ≤ q := by omega
  refine ⟨f, lam, P, monotone_in_Q_preserves_structure hf ?_ fun v x => frame_indexing_data.norm_nonneg_schneider_lakserman_estimate x, hP,
    fun a i => size_from_height_scaled_le_iff.mpr ((h_nonvanishing_11 a i).trans (by linarith)), fun a => ?_⟩
  · exact mul_le_mul (by exact_mod_cast h_val_ne_zero_2) (pow_le_pow_right₀ hD1 h_val_ne_zero_2) (by positivity) (by positivity)
  have hlo := theta_series_eq.lam_lower_bound_by_inverse_M_squared hf a
  have hhi := theta_series_eq.cost_and_regularization_bounds hf a
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast theta_series_eq.pos
  have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := Real.log_le_log (by positivity) hlo
    rw [Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  · have := Real.log_le_log hpos hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
