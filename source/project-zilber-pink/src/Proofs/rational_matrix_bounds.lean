import Proofs.bounded_geometry_decomposition
import Proofs.holomorphic_approximation
import Proofs.psd_matrix_determinant_bounds
import Proofs.tower_exp_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation tower_exp_and_integral_bounds

theorem norm_bound_via_real_span : heat_kernel_expansion := fun e _ Ψ b h d => holomorphic_approximation.norm_bound_via_real_span e d Ψ b h
theorem det_product_inequality : quadratic_form_inequality_growth_bounds_and_global_properties := fun _ _ _ _ _ _ _ _ hQ hA r spec_condition_a hT hu _ h => matrix_decomposition_determinant_inequality.det_product_inequality hQ hA r spec_condition_a hT hu h
theorem is_evaluation_lift_propagation : bounded_conjugate_existence := fun n Q K ρ ε v hQ hK b height_zero_real r1 h p hp q hq => by
  obtain ⟨T, U, o, c, s, l⟩ := matrix_decomposition_determinant_inequality.diophantine_union hQ height_zero_real r1
  obtain ⟨i, -, m⟩ := c p (b p hp)
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h p hp p hp (s i p m p m))
  exact (holomorphic_approximation.error_bound_for_injective_evaluation hK T U o (fun x u => c x (b x u)) e0 (fun i _ x u y w => h y w.1 x u.1 (s i y w.2 x u.2)) q hq p hp).trans
    (mul_le_mul_of_nonneg_right l e0)

theorem iterate_bound_le_A {k R : ℕ} (h : 4 * k ≤ R) : nat_poly_bound_growth_bound_predicates^[k] R ≤ A 1 R := (iterated_ack5_le_ack6 h).trans (ack_mono_left R (by norm_num : 4 ≤ 6))
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.mono {n R R' : ℕ} {K : Type} [CommRing K] {T : sq_matrix n K} (h : matrix_entrywise_analytic_analytic_matrix_implicit_function R T) (l : R ≤ R') : matrix_entrywise_analytic_analytic_matrix_implicit_function R' T :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem of_bounded_entries {n R S : ℕ} (T : sq_matrix n ℚ) (b : fast_growing_bounds_algebraic.growth_param_conditions R) (l : n ≤ S) (s : S ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates R)) (cancellation_mod_three : 3 ≤ S)
    (h : ∀ i j, (T i j).den ≤ S ∧ |(T i j).num| ≤ S) : matrix_entrywise_analytic_analytic_matrix_implicit_function (A 1 R) T := by
  have a : 3 * S ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates S) := (matrix_mul_span_mem cancellation_mod_three le_rfl).trans (power_ge_self _)
  obtain ⟨P, p0, d, c, e⟩ := matrix_decomposition_determinant_inequality.rational_matrix_annihilating_polynomial (M := nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates S)) T l (by omega) h (matrix_mul_span_mem (matrix_mul_span_mem le_rfl le_rfl) (factorial_le_tower_exp S)) (by omega)
  have choice_cubic_bound := iterate_bound_le_A (k := 5) (R := R) (le_trans (by norm_num) b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at choice_cubic_bound
  refine matrix_entrywise_analytic_analytic_matrix_implicit_function.mono ⟨P, p0, d.trans (le_trans (by omega) (power_ge_self _)), fun i => (c i).trans (Nat.cast_le.2 (two_pow_q_leq_C (by omega) (by omega))), ?_⟩
    ((strict_mono_iff (strict_mono_iff (strict_mono_iff s))).trans choice_cubic_bound)
  exact (Polynomial.aeval_def _ _).trans ((congrArg (fun f => P.eval₂ f T) (RingHom.eq_intCast' _)).trans e)
theorem rational_matrix_annihilating_polynomial : rational_integral_element_bound := fun _ _ T b l h => of_bounded_entries T b l ((power_ge_self _).trans (power_ge_self _)) (le_trans (by norm_num) b) h

theorem ht {R : ℕ} {a x y : ℚ} (a1 : a.den = 1) (a2 : |a| ≤ 1) (r : 1 ≤ R) (hx : x.den ≤ R ∧ |x.num| ≤ R) (hy : y.den ≤ R ∧ |y.num| ≤ R) :
    (a + x + (a + y)).den ≤ 4 * R * (R * R) ∧ |(a + x + (a + y)).num| ≤ (4 * R * (R * R) : ℕ) := by
  have e : ∀ q : ℚ, ((|q.num| : ℤ) : ℚ) = |q| * q.den := fun q => by
    rw [Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have f : ∀ q : ℚ, |q.num| ≤ R → |q| ≤ R := fun q h => (le_mul_of_one_le_right (abs_nonneg q) (Nat.one_le_cast.2 q.den_pos)).trans
    ((e q).ge.trans (by exact_mod_cast h))
  have d := (Rat.add_den_dvd _ _).trans (mul_dvd_mul (Rat.add_den_dvd a x) (Rat.add_den_dvd a y))
  rw [a1, one_mul, one_mul] at d
  replace d := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) d).trans (Nat.mul_le_mul hx.1 hy.1)
  refine ⟨d.trans (Nat.le_mul_of_pos_left _ (by omega)), Int.cast_le (R := ℚ).1 ?_⟩
  have r' : (1 : ℚ) ≤ R := Nat.one_le_cast.2 r
  rw [e]
  push_cast
  refine mul_le_mul ?_ (by exact_mod_cast d) (Nat.cast_nonneg _) (by positivity)
  linarith [abs_add_le (a + x) (a + y), abs_add_le a x, abs_add_le a y, f x hx.2, f y hy.2]
theorem of_two_matrices {n R : ℕ} (t : Fin 2 → sq_matrix n ℚ) (b : fast_growing_bounds_algebraic.growth_param_conditions R) (l : n ≤ R) (h : ∀ k i j, (t k i j).den ≤ R ∧ |(t k i j).num| ≤ R) :
    matrix_entrywise_analytic_analytic_matrix_implicit_function (A 1 R) (1 + t 0 + (1 + t 1)) := by
  have r : 4 ≤ R := le_trans (by norm_num) b
  have u : 4 * R ≤ 4 * R * (R * R) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine of_bounded_entries (S := 4 * R * (R * R)) _ b (by omega) (matrix_mul_span_mem (matrix_mul_span_mem r le_rfl) (matrix_mul_span_mem le_rfl le_rfl)) (by omega) fun i j =>
    ht (a := (1 : sq_matrix n ℚ) i j) ?_ ?_ (by omega) (h 0 i j) (h 1 i j) <;> rw [one_apply] <;> split_ifs <;> simp

theorem X_monotone (k : ℕ) : Monotone (X k) := Real.exp_monotone.iterate k
theorem X_le_iterate (k R : ℕ) : X k R ≤ (nat_poly_bound_growth_bound_predicates^[k] R : ℕ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Real.exp_le_exp.2 ih).trans ?_
    generalize nat_poly_bound_growth_bound_predicates^[k] R = m
    have : 3 ^ m ≤ nat_poly_bound_growth_bound_predicates m := by
      cases m with
      | zero => simp [nat_poly_bound_growth_bound_predicates]
      | succ m => exact two_pow_q_leq_C (by omega) (by omega)
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m).trans (by exact_mod_cast this)
theorem X_le_A {k R : ℕ} (h : 4 * k ≤ R) : X k R ≤ (A 1 R : ℕ) := (X_le_iterate k R).trans (Nat.cast_le.2 (iterate_bound_le_A h))
theorem eigenspace_approximation_bound.mono {b b' : ℝ} {D : data_bundle_almost_complex_lattice_automorphic} {y t P} (h : eigenspace_approximation_bound b D y t P) (index_three : 0 ≤ b) (l : b ≤ b') : eigenspace_approximation_bound b' D y t P := fun W w k => by
  obtain ⟨v, a, c, d, x, e, f, g⟩ := h W w k
  exact ⟨v, a, c, d, x, e, f, fun z m => (g z m).trans (mul_le_mul_of_nonneg_right l
    (not_lt.1 fun o => by nlinarith [g z m]))⟩

end fast_growing_bounds_algebraic.growth_bounds_and_global_properties
