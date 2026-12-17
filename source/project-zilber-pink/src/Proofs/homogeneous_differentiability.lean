import Proofs.approximation_data_valuation
import Proofs.homogeneous_poly_vanishing_2
import Proofs.nonvanishing_integrability

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology smoothness_elimination_density.K
open W (derivation_as_end integrality_conditions_main prime_span_is_prime)
open galois_descent_framework (analytic_at_point_galois_descent_framework)
variable {D : data_bundle_almost_complex_lattice_automorphic} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {y : vec_2 D.n ℝ}
  {u : vec_2 D.n ℝ → σ → ℂ} {η : vec_2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : vec_2 D.n ℝ → ℂ}
theorem homogeneous_mv_poly_bound (h : ∀ o, D.symplectic_change_of_basis M w (u · o)) (p : P.IsHomogeneous j) : D.symplectic_change_of_basis M (w * j) fun y => eval (u y) P :=
  bounded_fn_weighted_homogeneous_eval (wt := 1) (fun o => (mul_one w).symm ▸ h o) p
theorem predicate_subtractive (h : D.symplectic_change_of_basis M k f) (h' : D.symplectic_change_of_basis M k g) : D.symplectic_change_of_basis M k fun y => f y - g y :=
  bounded_fn_congr (bounded_fn_sum Finset.univ (F := ![f, fun y => -1 * g y]) fun i _ => (Fin.forall_fin_two
    (p := fun i => D.symplectic_change_of_basis M k (![f, fun y => -1 * g y] i))).2 ⟨h, bounded_fn_smul _ h'⟩ i) fun y _ => by simp [sub_eq_add_neg]
theorem coordinate_projection_preserves_bound (h : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η w) (i) : D.symplectic_change_of_basis M w (η · i) := mul_one w ▸ (h.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
theorem differentiability_of_power [Fintype κ] {v : vec_2 D.n ℝ → κ → ℂ} (h : data_structure_height_bounds_and_theta_series_approximation D w v) (p : 0 < k) : data_structure_height_bounds_and_theta_series_approximation D (w * k) fun y i => v y i ^ k :=
  ⟨mul_pos h.1 p, fun j f a => let ⟨C, c⟩ := h.2 (k * j) f (mul_assoc w k j ▸ a); ⟨|C|, fun y m => (c y m).trans (by
    rw [pow_mul]; exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (norm_pow_bound _ p) j) (by positivity) (abs_nonneg C))⟩⟩
variable (β) in
def row (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : Fin (derivation_as_end D + 1) → ℂ := Fin.cons (f y) fun i => prime_span_is_prime D (β i) f y
variable (c : local_chart_structure_nonvanishing_interpolation D β cd)
include c
theorem euler_operator [Fintype σ] (h : ∀ o, D.smooth_decay_condition (u · o)) (p : P.IsHomogeneous d) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = Fin.cons (d * eval (u y) P) fun i => prime_span_is_prime D (β i) (fun x => eval (u x) P) y :=
  funext (Fin.cases ((Finset.sum_apply _ _ _).trans (by simpa [row, mul_comm] using congrArg (eval (u y)) p.sum_X_mul_pderiv))
    fun i => (Finset.sum_apply _ _ _).trans (c.directional_deriv_polynomial_chain_rule h P m i).symm)
theorem rel_zero_explicit_form [Fintype σ] (h : ∀ o, D.smooth_decay_condition (u · o)) (p : P.IsHomogeneous d) (z : ∀ x ∈ D.X, eval (u x) P = 0) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = 0 := (euler_operator c h p m).trans (funext (Fin.cases (mul_eq_zero_of_right _ (z y m))
      fun i => (c.directional_deriv_congr (g := fun _ => 0) z m i).trans (by simp [prime_span_is_prime])))
theorem nonvanishing_partial_derivative_exists {u : vec_2 D.n ℝ → Option (Fin (derivation_as_end D + 1)) → ℂ} {P} (h : ∀ o, D.smooth_decay_condition (u · o)) (p : P.IsHomogeneous d) (n : P ≠ 0)
    (z : ∀ x ∈ D.X, eval (u x) P = 0) (l : ∀ j < d, ∀ Q, Q.IsHomogeneous j → (∀ x ∈ D.X, eval (u x) Q = 0) → Q = 0) (m : y ∈ D.X)
    (w_is_grade_zero : W.taylor_determinant D β (fun x i => u x (some i)) y ≠ 0) : ∃ x ∈ D.X, eval (u x) (pderiv none P) ≠ 0 := by
  by_contra! b
  refine n (derivation_vanishes_via_etale p (z y m) fun d0 o => l _ (Nat.sub_one_lt d0.ne') _ p.pderiv (o.rec b fun i => ?_))
  refine (c.minimal_primes_degree_bound (mvPoly_eval_analytic (RingHom.id ℂ) h _) (c.composition_integrability fun i => h (some i)) fun x q => scalar_times_det_zero_from_vanishing_sum (ρ := fun i => row β (u · (some i)) x)
    (a := fun i => eval (u x) (pderiv (some i) P)) ?_ i).resolve_right fun t => w_is_grade_zero (t y m)
  simpa only [Fintype.sum_option, b x q, zero_smul, zero_add] using rel_zero_explicit_form c h p z q
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
