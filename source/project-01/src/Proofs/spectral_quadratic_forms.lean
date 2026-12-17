import Proofs.spectral_sl2_triple

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Polynomial
open Matrix hiding vec
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace holomorphic_approximation
theorem eval_analytic_at {A : Type} [Ring A] [Algebra ℂ A] {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, add_mul, mul_add, a, b]
  | monomial n c =>
    have : T' ^ n * X = X * T ^ n := (SemiconjBy.pow_right (show SemiconjBy X T T' from h.symm) n).symm
    rw [aeval_monomial, aeval_monomial, mul_assoc, this, ← mul_assoc, Algebra.commutes, mul_assoc]
theorem conjugate_clm {A : Type} [Ring A] {U U' : A} (h : U' * U = 1) (X Y : A) : U * X * U' * (U * Y * U') = U * (X * Y) * U' := by
  simp only [mul_assoc]
  rw [← mul_assoc U' U, h, one_mul]
theorem eigenvalue_conjugation_invariance_conjugation_spectral_quadratic_forms {A : Type} [Ring A] [Algebra ℂ A] {U U' N X : A} {c : ℂ} (h : U' * U = 1) (w : weight_data N X c) : weight_data (U * N * U') (U * X * U') c := by
  unfold weight_data at *
  rw [conjugate_clm h, conjugate_clm h, ← sub_mul, ← mul_sub, w, mul_smul_comm, smul_mul_assoc]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
theorem independent_family_Z [FiniteDimensional ℂ B] (fourier_coefficient : commuting_connection_values) {A : Type} [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A} {θ : B → B →ₗ[ℂ] A}
    (h : star_analytic_gauge_data coefficient_factorization_sieve_bilinear_intersection_axioms n O N θ U U') {s : B} (hs : s ∈ O) (v w : B) : Commute (θ s v) (θ s w) := by
  have m : row_op_closed_property n O (fun t => U t * N t * U' t) (fun t => ⟨⟨fun v => U t * θ t v * U' t, fun a b => by simp [mul_add, add_mul]⟩, fun c a => by simp⟩)
      (fun t => ⟨⟨fun v => U t * -star (θ t v) * U' t, fun a b => by rw [map_add, star_add, neg_add, mul_add, add_mul]⟩, fun c a => by simp⟩) := by
    refine ⟨h.isOpen, fun t ht => ?_, fun t ht v => ⟨eigenvalue_conjugation_invariance_conjugation_spectral_quadratic_forms (h.inv t ht).2 (h.wt t ht v), eigenvalue_conjugation_invariance_conjugation_spectral_quadratic_forms (h.inv t ht).2 ?_⟩, fun t ht => (h.deriv t ht).congr_left fun x => ?_⟩
    · have a := eval_analytic_at (T := N t) (T' := U t * N t * U' t) (X := U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one]) (Lagrange.nodal (Finset.range (n + 1)) (pair_index_to_nat n))
      rw [(h.subring_of_pairs t ht).1, mul_zero] at a
      have b := congrArg (· * U' t) a
      simp only [mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one, zero_mul] at b
      exact b
    · have a := congrArg star (h.wt t ht v)
      rw [star_sub, star_mul, star_mul, (h.subring_of_pairs t ht).2, star_smul] at a
      unfold weight_data
      rw [mul_neg, neg_mul, neg_sub_neg, a]
      simp
    · show _ = _ - (2 : ℂ) • (U t * θ t (x - t) * U' t + U t * -star (θ t (x - t)) * U' t)
      rw [← add_mul, ← mul_add, ← sub_eq_add_neg]
  have c : U s * θ s v * U' s * (U s * θ s w * U' s) = U s * θ s w * U' s * (U s * θ s v * U' s) := fourier_coefficient B A n O _ _ _ m s hs v w
  rw [conjugate_clm (h.inv s hs).2, conjugate_clm (h.inv s hs).2] at c
  have d := congrArg (fun x => U' s * x * U s) c
  simp only [mul_assoc, (h.inv s hs).2, mul_one] at d
  simp only [← mul_assoc, (h.inv s hs).2, one_mul] at d
  exact d
variable {r : ℕ}
open scoped Matrix.Norms.L2Operator
def q (β : Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : ℝ := (star β ⬝ᵥ Z *ᵥ β).re
theorem norm_sq_via_q (β : Fin r → ℂ) : squared_norm_vector β = (star β ⬝ᵥ β).re := by
  simp [squared_norm_vector, dotProduct, Complex.sq_norm, Complex.normSq_apply]
theorem q_at_star_X_mul_X (β : Fin r → ℂ) (X : Matrix (Fin r) (Fin r) ℂ) : q β (star X * X) = squared_norm_vector (X *ᵥ β) := by
  rw [norm_sq_via_q, q, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose]
theorem q_bounded_by_operator_norm (β : Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : q β Z ≤ ‖Z‖ * squared_norm_vector β := by
  have a : ‖ev (Z *ᵥ β)‖ ≤ ‖Z‖ * ‖ev β‖ := l2_opNorm_mulVec Z (ev β)
  have b : squared_norm_vector β = ‖ev β‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have c : star β ⬝ᵥ Z *ᵥ β = inner ℂ (ev β) (ev (Z *ᵥ β)) := by rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have d := norm_inner_le_norm (𝕜 := ℂ) (ev β) (ev (Z *ᵥ β))
  rw [q, c, b]
  refine (Complex.re_le_norm _).trans (d.trans ((mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans_eq (by ring)))
theorem F_b_relation {X S T M : Matrix (Fin r) (Fin r) ℂ} {ε : ℝ} (e : M = 1 + star S * S - star T * T) (h : ‖star X * X - M‖ ≤ ε) (β : Fin r → ℂ) :
    squared_norm_vector (X *ᵥ β) ≤ squared_norm_vector β + squared_norm_vector (S *ᵥ β) - squared_norm_vector (T *ᵥ β) + ε * squared_norm_vector β := by
  have a := (q_bounded_by_operator_norm β _).trans (mul_le_mul_of_nonneg_right h (show 0 ≤ squared_norm_vector β by unfold squared_norm_vector; positivity))
  have b : q β (star X * X - M) = q β (star X * X) - (squared_norm_vector β + q β (star S * S) - q β (star T * T)) := by
    simp only [e, q, norm_sq_via_q, sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re]
  rw [b, q_at_star_X_mul_X, q_at_star_X_mul_X, q_at_star_X_mul_X] at a
  linarith
theorem small {f : B → Matrix (Fin r) (Fin r) ℂ} {s : B} (h : matrix_entries_o_at_point f s) : coefficient_factorization_sieve_bilinear_intersection_axioms f s :=
  ((LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ : (Fin r → Fin r → ℂ) ≃ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ).toLinearMap).isBigO_comp
    (fun t i j => f t i j) _).trans_isLittleO (isLittleO_pi.2 fun i => isLittleO_pi.2 fun j => h i j)
theorem indicator_map {f : B → Matrix (Fin r) (Fin r) ℂ} {s : B} (h : eventually_differentiable f s) (i j : Fin r) : eventually_differentiable (fun t => f t i j) s :=
  h.mono fun t a => (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiableAt.comp t a
theorem row : spectral_decomposition_axioms → unitary_correction_cstar → commuting_connection_values → eigenvector_bundle_existence := by
  intro pl reduction_map_nonvanishing_coefficient fourier_coefficient B _ _ _ n r O N θ U U' h
  have h' : star_analytic_gauge_data coefficient_factorization_sieve_bilinear_intersection_axioms n O N θ U U' := ⟨h.isOpen, h.subring_of_pairs, h.wt, h.inv, h.flat, fun s hs => small (h.deriv s hs)⟩
  refine ⟨h.isOpen, fun t ht => independent_family_Z fourier_coefficient h' ht, fun t ht l hl => ?_, fun t ht => ⟨N t, (h.subring_of_pairs t ht).1, (h.subring_of_pairs t ht).2, h.wt t ht⟩, fun s hs => ?_⟩
  · refine ((pl _ n (N t)).2.2.1 (h.subring_of_pairs t ht).1).2.2.2.2.2.2.2.2 _ (fun X m => ?_) (by rwa [List.length_map])
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 m
    exact h.wt t ht v
  · obtain ⟨C, X, Y, c0, x1, parameter_y_at_least_one, c_prime_is_valid, ev⟩ := reduction_map_nonvanishing_coefficient B (Matrix (Fin r) (Fin r) ℂ) n O N θ U U' h' s hs
    refine ⟨C, X, Y, c0, x1, parameter_y_at_least_one, ev.mono fun t a => ⟨a.1, F_b_relation (S := star (θ s (t - s))) (by rw [star_star]) a.2.2.1,
      F_b_relation (T := star (θ s (t - s))) (by rw [star_star]; abel) a.2.2.2⟩, fun v => indicator_map (c_prime_is_valid v), fun Ω m => ?_⟩
    have e : ∀ᶠ t in 𝓝 s, (Y t)ᴴ *ᵥ Ω t = (probability_x n 0 (N s) * U' s) *ᵥ (U t *ᵥ Ω t) := by
      filter_upwards [ev, m.1] with t a b
      have p : probability_x n 0 (N t) *ᵥ Ω t = Ω t := by
        simpa using ((pl _ n (N t)).2.2.2 (Fin r → ℂ) Matrix.toLinAlgEquiv'.toAlgHom 0 (Ω t) n.zero_le (by simpa [pair_index_to_nat] using b)).1 0 n.zero_le
      have := congrArg (· *ᵥ Ω t) a.2.1
      simp only [← mulVec_mulVec, p] at this
      rw [← mulVec_mulVec]
      exact this
    filter_upwards [e.eventually_nhds, m.2] with t a b
    exact ((LinearMap.toContinuousLinearMap (Matrix.toLin' (probability_x n 0 (N s) * U' s))).differentiableAt.comp t b).congr_of_eventuallyEq a
end holomorphic_approximation
theorem spectral_triple_row_corollary : spectral_decomposition_axioms → unitary_correction_cstar → commuting_connection_values → eigenvector_bundle_existence := holomorphic_approximation.row
end ideal_saturation_main_theorems.spectral_sl2_analytic
