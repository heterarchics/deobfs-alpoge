import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.theta_lattice_bounds
import Proofs.lattice_gauss_sum_convergence
import Proofs.complex_exp_symmetry_2

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem imaginary_part_matrix_shift_analytic_bounds_quadratic_forms (Ω : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (Ω + t • 1).map Complex.im = Ω.map Complex.im + t.im • 1 := by
  ext i j
  by_cases e : i = j <;> simp [e, one_apply]

theorem positive_imaginary_shift_preserves_property (s : symmetric_positive_definite_imaginary Ω) {t : ℂ} (k : 0 ≤ t.im) : symmetric_positive_definite_imaginary (Ω + t • 1) :=
  ⟨s.1.add (isSymm_one.smul t), by rw [imaginary_part_matrix_shift_analytic_bounds_quadratic_forms]; exact s.2.add_posSemidef (PosSemidef.one.smul k)⟩

theorem big_o_power.mul {N N' : ℕ} {h h' : Matrix (Fin g) (Fin g) ℂ → ℂ} (a : big_o_power r N h) (b : big_o_power r N' h') :
    big_o_power r (N + N') (h * h') := fun Ω s => by
  obtain ⟨φ, p, q⟩ := a Ω s
  obtain ⟨φ', p', q'⟩ := b Ω s
  exact ⟨_, p.smul p', fun t k => by rw [Pi.mul_apply, q t k, q' t k, smul_eq_mul, pow_add]; ring⟩

theorem from_vanishing_sums (z : r ≠ 0) {l N : ℕ} {x : (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) → ℂ}
    (h : ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat < N → ∑ m, x m * row m (ex (1 / r ^ 2)) M = 0) :
    big_o_power r N fun Ω => ∑ m, x m * ∏ j, fin_function_fin_equiv_combinatorics r Ω (m j) := fun Ω s => by
  have H : ∀ Ω, symmetric_positive_definite_imaginary Ω → HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (1 / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, fin_function_fin_equiv_combinatorics r Ω (m j)) := fun Ω h => by
    simpa only [Finset.sum_mul, mul_assoc, fin_function_fin_equiv_combinatorics] using
      hasSum_sum (s := Finset.univ) fun m _ => (multi_row_lattice_sum_product z h m).mul_left (x m)
  have S := (H Ω s).summable.norm
  have h' : ∀ M : Fin g → Fin g → ℤ, ∑ i, M i i < N → ∑ m, x m * row m (ex (1 / r ^ 2)) M = 0 :=
    fun M k => by
      by_cases o : 0 ≤ ∑ i, M i i
      · exact h M (by omega)
      refine Finset.sum_eq_zero fun m _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f e => absurd ?_ o)
      rw [← (Finset.mem_filter.1 e).2]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  replace H := fun (t : ℂ) (k : 0 ≤ t.im) => H _ (positive_imaginary_shift_preserves_property s k)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_div, approximation_hypotheses_valuation_definitions.ex_additive_law,
    ← mul_assoc, ← Finset.sum_mul] at H
  set A := fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (1 / r ^ 2)) M) *
    ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2) with hA
  have le : ∀ M, ∀ q ∈ Metric.closedBall (0 : ℂ) 1, ‖A M * q ^ (∑ i, M i i - N).toNat‖ ≤ ‖A M‖ :=
    fun M q k => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by simpa using k))
  refine ⟨fun q => ∑' M, A M * q ^ (∑ i, M i i - N).toNat, .mk_ball
    (Complex.differentiableOn_tsum_of_summable_norm S (fun M => by fun_prop) Metric.isOpen_ball
      fun M q k => le M q (Metric.ball_subset_closedBall k))
    (continuousOn_tsum (fun M => by fun_prop) S le), fun t k => ?_⟩
  beta_reduce
  rw [← (H t k).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun M => ?_
  by_cases o : ∑ i, M i i < N
  · simp only [hA, h' M o, zero_mul, mul_zero]
  rw [mul_left_comm, ← pow_add, ← zpow_natCast (ex _), show ((N + (∑ i, M i i - N).toNat : ℕ) : ℤ) = ∑ i, M i i by
    omega]
  refine congrArg (A M * ·) ?_
  rw [ex, ex, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem big_o_power.le (z : r ≠ 0) {K N : ℕ} (k : K ≠ 0) {h : Matrix (Fin g) (Fin g) ℂ → ℂ} (a : big_o_power r N h) {B : ℝ}
    (b : ∀ Ω, bounded_mv_polynomial_norm (2 * K) Ω → ‖h Ω‖ ≤ B) (s : bounded_mv_polynomial_norm K Ω) : ‖h Ω‖ ≤ Real.exp (-(N / (K * r ^ 2))) * B := by
  have K0 : (0 : ℝ) < K := by positivity
  have poly_f : (0 : ℝ) < r := by positivity
  have r1 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ.im = 1 / (2 * K) := ⟨⟨0, _⟩, rfl⟩
  have lb : ∀ t : ℝ, bounded_mv_polynomial_norm (2 * K) (Ω + (-τ) • 1 + (t : ℂ) • 1) := fun t => by
    have e : ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ (2 * K : ℕ) * x ⬝ᵥ
        (Ω + (-τ) • 1 + (t : ℂ) • 1).map Complex.im *ᵥ x := fun x => by
      have := s.2 x
      rw [imaginary_part_matrix_shift_analytic_bounds_quadratic_forms, imaginary_part_matrix_shift_analytic_bounds_quadratic_forms, Complex.neg_im, hτ, Complex.ofReal_im]
      simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      push_cast
      field_simp
      linarith
    have y := (s.1.1.add (isSymm_one.smul (-τ))).add (isSymm_one.smul (t : ℂ))
    refine ⟨⟨y, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (y.map _)) fun x o => ?_⟩, e⟩
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ (e x)) (Nat.cast_nonneg _)
    exact (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' (mt dotProduct_self_eq_zero.1 o)
  obtain ⟨φ, p, q⟩ := a _ (by simpa using (lb 0).1 : symmetric_positive_definite_imaginary (Ω + (-τ) • 1))
  have n : ‖ex (τ / r ^ 2)‖ ≤ Real.exp (-(1 / (K * r ^ 2))) := by
    rw [complex_exp_norm_complex_exponential_fundamentals, Real.exp_le_exp, neg_le_neg_iff, ← Nat.cast_pow (α := ℂ), Complex.div_natCast_im, hτ]
    push_cast
    field_simp
    exact Real.two_le_pi
  have := q τ (by rw [hτ]; positivity)
  rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
  rw [this, norm_mul, norm_pow]
  refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) n N).trans_eq ?_) ?_ (norm_nonneg _) (by positivity)
  · rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball p (fun w m => ?_) ?_
  · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at m
    obtain ⟨u, rfl⟩ := (Complex.norm_eq_one_iff _).1 m
    have e : ex ((u / Real.pi * r ^ 2 : ℝ) / r ^ 2) = Complex.exp (u * Complex.I) := by
      have : (Real.pi : ℂ) ≠ 0 := by simp
      rw [ex]
      congr 1
      push_cast
      field_simp
    have := b _ (lb (u / Real.pi * r ^ 2))
    rwa [q _ (by rw [Complex.ofReal_im]), e, norm_mul, norm_pow, m, one_pow, one_mul] at this
  · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact n.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
