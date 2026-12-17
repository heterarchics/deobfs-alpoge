import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.lattice_isogeny_structure
import Proofs.cone_polynomial_analyticity
import Proofs.theta_nonzero_density

namespace divisibility_constraints_full.H

open Matrix Complex Filter Topology ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem class_function_mul {k k' : ℝ} {F G : V ν → ℂ} (h : structure_differentiable_at_zero Ω k F) (h' : structure_differentiable_at_zero Ω k' G) :
    structure_differentiable_at_zero Ω (k + k') (F * G) := by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨f * g, f1.mul g1, fun a => by
    simp only [Pi.mul_apply, f2, g2, ofReal_add, add_mul, ex_additive_law]; ring⟩

theorem commutation_relation_modular_forms_cones_isogenies (a b : V ν) (F) : sqrt_eight_lambda_eta 1 a (sqrt_eight_lambda_eta 1 b F) = ex (2 * sym b a) • sqrt_eight_lambda_eta 1 b (sqrt_eight_lambda_eta 1 a F) := by
  rw [gaussian_shift_composition, gaussian_shift_composition, smul_smul, ← ex_additive_law, sym_antisymmetric_theta_exponential_symmetry a, add_comm a]
  congr 2
  push_cast
  ring

theorem even_K_class_function_scaling {K : ℕ} (s : symmetric_positive_definite_imaginary Ω) (K0 : K ≠ 0) (e : Even K) {F : V ν → ℂ} (h₂ : structure_differentiable_at_zero Ω K F)
    (h₃ : ∀ l, sqrt_eight_lambda_eta K (lattice_span l) F = F) {G} (hG : G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2)) :
    symmetric_positive_definite_imaginary ((K : ℂ) • Ω) ∧ ∀ b : extended_index_type_sieve_bilinear_intersection_axioms ν K, ∃ c : ℂ, P b G = c • sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic ((K : ℂ) • Ω)) ∧
      (P b G ≠ 0 → b.2 = fun _ => ⟨0, K0.bot_lt⟩) := by
  have := NeZero.mk K0
  have var_index_eq : (K : ℝ) ≠ 0 := NeZero.ne _
  have nat_index_eq : (K : ℂ) ≠ 0 := NeZero.ne _
  have s' : symmetric_positive_definite_imaginary ((K : ℂ) • Ω) := ⟨s.1.smul _, by
    convert s.2.smul (a := (K : ℝ)) (by positivity) using 1
    ext
    simp⟩
  have t : ∀ l : (ν → ℤ) × (ν → ℤ), sqrt_eight_lambda_eta 1 (lattice_span (l.1, (K : ℤ) • l.2)) G = G := fun l => funext fun y => by
    have := congrFun (h₃ l) (y.1, (K : ℝ)⁻¹ • y.2)
    rw [hG]
    convert this using 1
    simp only [sqrt_eight_lambda_eta]
    congr 2
    · simp only [sym, lattice_span, dotProduct, Pi.smul_apply, smul_eq_mul, ← ofReal_mul, mul_sub,
        Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> field_simp
    · ext i <;> simp [lattice_span, mul_add, var_index_eq]
  have g : structure_differentiable_at_zero ((K : ℂ) • Ω) 1 G := by
    obtain ⟨f, f₁, f₂⟩ := h₂
    refine ⟨fun z => f ((K : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun y => ?_⟩
    have : affine_transform ((K : ℂ) • Ω) y = (K : ℂ) • affine_transform Ω (y.1, (K : ℝ)⁻¹ • y.2) := by
      simp [affine_transform, real_to_complex_smul, smul_mulVec, smul_smul, nat_index_eq]
    simp only [hG, f₂, this, inv_smul_smul₀ nat_index_eq, dotProduct_smul, smul_eq_mul, ofReal_one, one_mul,
      ofReal_natCast]
  refine ⟨s', fun b => (theta_projection_eigenvalue s' e g (fun l => ?_) b).imp fun c hc => ⟨hc, fun ne => funext fun i => ?_⟩⟩
  · convert t ((K : ℤ) • l.1, l.2) using 2
    ext <;> simp [lattice_span]
  have p := t (Pi.single i 2, 0)
  rw [smul_zero] at p
  have q : sqrt_eight_lambda_eta 1 (lattice_span (Pi.single i 2, 0)) (P b G) = P b G := by
    rw [P, sum_compat]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, smul_compat_theta_exponential_symmetry, smul_compat_theta_exponential_symmetry, commutation_relation_modular_forms_cones_isogenies, p, sym_of_embed_pair_formula, ofReal_intCast, complex_exp_two_mul_integer, one_smul]
  have p' := t (Pi.single i 1, 0)
  rw [smul_zero] at p'
  have q' : sqrt_eight_lambda_eta 1 (lattice_span (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, sum_compat]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, smul_compat_theta_exponential_symmetry, smul_compat_theta_exponential_symmetry, commutation_relation_modular_forms_cones_isogenies, p', sym_of_embed_pair_formula, ofReal_intCast, complex_exp_two_mul_integer, one_smul]
  conv_lhs at q' => rw [hc, smul_compat_theta_exponential_symmetry, commutation_relation_modular_forms_cones_isogenies, s'.gaussian_shift_on_base, dotProduct_zero, zpow_zero, one_smul,
    smul_comm, ← hc]
  obtain ⟨j, hj⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := sym (scaled_y0 b) (lattice_span (Pi.single i 1, 0))) (by
    push_cast
    exact smul_left_injective ℂ ne (q'.trans (one_smul _ _).symm))
  rw [embedding_first_component] at hj
  simp only [sym, scaled_y0, dotProduct_zero, dotProduct_single, mul_one, zero_sub] at hj
  have : ((b.2 i : ℕ) : ℤ) = K * -j := by
    field_simp at hj
    exact_mod_cast (by push_cast; linear_combination -hj : ((b.2 i : ℕ) : ℝ) = K * (-j : ℤ))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, this⟩) (b.2 i).2)

theorem exists_nonvanishing_even_class_function (s : symmetric_positive_definite_imaginary Ω) (k : ℕ) : ∃ F, structure_differentiable_at_zero Ω (2 * k : ℕ) F ∧
    (∀ l, sqrt_eight_lambda_eta (2 * k : ℕ) (lattice_span l) F = F) ∧ F 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 s.nonzero_complex_exponential_fundamentals
  induction k with
  | zero => exact ⟨1, ⟨1, differentiable_const _, by simp [ex_zero]⟩,
      fun l => funext fun a => by simp [sqrt_eight_lambda_eta, ex_zero], one_ne_zero⟩
  | succ k ih =>
    obtain ⟨F, a, b, c⟩ := ih
    refine ⟨F * (sqrt_eight_lambda_eta 1 u (relation_data_fast_growing_bounds_algebraic Ω) * sqrt_eight_lambda_eta 1 (-u) (relation_data_fast_growing_bounds_algebraic Ω)), ?_, fun l => funext fun y => ?_, ?_⟩
    · convert class_function_mul a (class_function_mul (s.c_prime_is_valid.sqrt_eight_lambda_eta s u) (s.c_prime_is_valid.sqrt_eight_lambda_eta s (-u))) using 1
      push_cast
      ring
    · have e₁ := congrFun (commutation_relation_modular_forms_cones_isogenies (lattice_span l) u (relation_data_fast_growing_bounds_algebraic Ω)) y
      have e₂ := congrFun (commutation_relation_modular_forms_cones_isogenies (lattice_span l) (-u) (relation_data_fast_growing_bounds_algebraic Ω)) y
      have e₃ := congrFun (b l) y
      rw [s.gaussian_shift_on_base, smul_compat_theta_exponential_symmetry, smul_smul, Pi.smul_apply, smul_eq_mul, sqrt_eight_lambda_eta] at e₁ e₂
      rw [sqrt_eight_lambda_eta] at e₃
      have e₄ : ex (2 * sym u (lattice_span l)) * ex (2 * sym (-u) (lattice_span l)) = 1 := by
        rw [← ex_additive_law, sym_neg_left, ← ex_zero]
        congr 1
        push_cast
        ring
      rw [sqrt_eight_lambda_eta, show (((2 * (k + 1) : ℕ) : ℝ) : ℂ) * sym (lattice_span l) y = ((2 * k : ℕ) : ℝ) * sym (lattice_span l) y +
        (((1 : ℝ) : ℂ) * sym (lattice_span l) y + (1 : ℝ) * sym (lattice_span l) y) by push_cast; ring, ex_additive_law, ex_additive_law]
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (ex _) (ex _), e₁, e₂, e₃, mul_mul_mul_comm,
        mul_mul_mul_comm (ex _), e₄, neg_one_pow_sq_eq_one_complex_exponential_fundamentals, one_mul, one_mul]
    · simpa [sqrt_eight_lambda_eta, c, exp_complex_nonzero, gaussian_even_symmetry] using hu

theorem vanishing_class_function (s : symmetric_positive_definite_imaginary Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : structure_differentiable_at_zero Ω (2 * k : ℕ) F) (h₃ : ∀ l, sqrt_eight_lambda_eta (2 * k : ℕ) (lattice_span l) F = F)
    (h₄ : ∀ a, conjugate_ring_condition m a → F a = 0) : F = 0 := by
  obtain ⟨H, a₁, a₂, a₃⟩ := exists_nonvanishing_even_class_function s k
  obtain ⟨d, rfl⟩ := h₁
  have e := even_two_mul k
  generalize 2 * k = K at *
  have K0 := left_ne_zero_of_mul h₀
  have := NeZero.mk K0
  have var_index_eq : (K : ℝ) ≠ 0 := NeZero.ne _
  have c0 : (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_contra ne
  obtain ⟨G, hG⟩ : ∃ G, G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2) := ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((theta_projection_sum_identity (m := K) (F := G)).trans_ne (smul_ne_zero c0 fun z => ne (funext fun y => by
      simpa [hG, var_index_eq] using congrFun z (y.1, (K : ℝ) • y.2))))
  obtain ⟨c, p, q⟩ := (even_K_class_function_scaling s K0 e h₂ h₃ hG).2 b
  have z : ∀ b' : extended_index_type_sieve_bilinear_intersection_axioms ν K, (b'.2 = fun _ => ⟨0, K0.bot_lt⟩) → relation_data_fast_growing_bounds_algebraic ((K : ℂ) • Ω) (scaled_y0 b') = 0 :=
    fun b' q' => by
      have := congrFun p (scaled_y0 b' - scaled_y0 b)
      rw [P, Finset.sum_apply, Finset.sum_eq_zero fun x _ => by
        rw [Pi.smul_apply, S, Pi.smul_apply, sqrt_eight_lambda_eta, hG]
        beta_reduce
        rw [h₄ _ ⟨h₀, (fun i => d * ((b'.1 i : ℕ) - (b.1 i : ℕ) + K * (x.1 i : ℕ)),
          fun i => d * (x.2 i : ℕ)), by
            ext i <;> simp [scaled_y0, lattice_span, up, q', q hb] <;> field_simp⟩]
        simp, Pi.smul_apply, sqrt_eight_lambda_eta, sub_add_cancel, smul_eq_mul, eq_comm] at this
      simpa [exp_complex_nonzero, show c ≠ 0 from fun z => hb (by rw [p, z, zero_smul])] using this
  have := congrFun (theta_projection_sum_identity (m := K) (F := fun y : V ν => H (y.1, (K : ℝ)⁻¹ • y.2))) 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun b' _ => by
    obtain ⟨c', p', q'⟩ := (even_K_class_function_scaling s K0 e a₁ a₂ rfl).2 b'
    by_contra n
    exact n (by rw [p', Pi.smul_apply, sqrt_eight_lambda_eta, zero_add, z b' (q' fun w => n (congrFun w 0))]; simp)] at this
  exact mul_ne_zero c0 a₃ (by simpa using! this.symm)

theorem analytic_on_univ_modular_forms_cones_isogenies (s : symmetric_positive_definite_imaginary Ω) : AnalyticOnNhd ℂ (discrete_gaussian_lattice 2 Ω) Set.univ :=
  analytic_on_mth_order_derivative (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
    differentiableOn_id (fun _ _ => s) 2

theorem proportional_to (s : symmetric_positive_definite_imaginary Ω) (a : V ν) : ∃ c : ℂ, c ≠ 0 ∧ discrete_gaussian_lattice 2 Ω (affine_transform Ω a) = c • to_int_finsupp 2 Ω a :=
  ⟨_, inv_ne_zero (exp_complex_nonzero _), by rw [s.gaussian_power_formula, inv_smul_smul₀ (exp_complex_nonzero _)]⟩

theorem nonvanishing_modular_forms_cones_isogenies (s : symmetric_positive_definite_imaginary Ω) (z) : discrete_gaussian_lattice 2 Ω z ≠ 0 := by
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨c, p, q⟩ := proportional_to s a
  rw [hP, q]
  exact smul_ne_zero p (s.vector_x_one_ne_zero even_two two_ne_zero a)

theorem proportional_iff_lattice_translate (s : symmetric_positive_definite_imaginary Ω) {z w} :
    (∃ c : ℂ, discrete_gaussian_lattice 2 Ω z = c • discrete_gaussian_lattice 2 Ω w) ↔ ∃ l, z = w + affine_transform Ω (lattice_span l) := by
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨b, rfl⟩ := P.surjective w
  obtain ⟨c, p, q⟩ := proportional_to s a
  obtain ⟨c', p', q'⟩ := proportional_to s b
  rw [hP, q, q']
  refine ⟨fun ⟨x, e⟩ => (s.theta_level2_proportional_lattice (c := c⁻¹ * (x * c')) (by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p])).imp fun l e => by rw [e, omega_form_additive],
    fun ⟨l, e⟩ => ?_⟩
  rw [← omega_form_additive, ← hP] at e
  exact ⟨_, by rw [P.injective e, s.gaussian_even_power_shift even_two, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩

theorem compact_fundamental_domain_modular_forms_cones_isogenies (s : symmetric_positive_definite_imaginary Ω) : ∃ K, IsCompact K ∧ ∀ z, ∃ x ∈ K, ∃ l, z = x + affine_transform Ω (lattice_span l) := by
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  refine ⟨P '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  refine ⟨_, ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_, rfl⟩,
    (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩
  · rw [← hP, ← map_add]
    congr 1
    ext i <;> simp [lattice_span]

theorem homogeneous_poly_class_function (s : symmetric_positive_definite_imaginary Ω) {d : ℕ} {Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms ν 2) ℂ} (h : Q.IsHomogeneous d) :
    structure_differentiable_at_zero Ω (2 * (2 * d) : ℕ) (fun a => MvPolynomial.eval (to_int_finsupp 2 Ω a) Q) ∧ ∀ l,
      sqrt_eight_lambda_eta (2 * (2 * d) : ℕ) (lattice_span l) (fun a => MvPolynomial.eval (to_int_finsupp 2 Ω a) Q) =
        fun a => MvPolynomial.eval (to_int_finsupp 2 Ω a) Q := by
  have p : ∀ t : ℂ, ex t ^ d = ex (d * t) := fun t => by rw [ex, ex, ← exp_nat_mul, mul_left_comm]
  refine ⟨⟨fun z => MvPolynomial.eval (discrete_gaussian_lattice 2 Ω z) Q, fun z => ?_, fun a => ?_⟩,
    fun l => funext fun a => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (analytic_on_univ_modular_forms_cones_isogenies s z trivial) i)
      Q).differentiableAt
  · beta_reduce
    rw [s.gaussian_power_formula, symmetric_positive_definite_imaginary.eval_smul_homogeneous_height_chain_conjectures h, p]
    congr 2
    push_cast
    ring
  · rw [sqrt_eight_lambda_eta, s.gaussian_even_power_shift even_two, symmetric_positive_definite_imaginary.eval_smul_homogeneous_height_chain_conjectures h, p, ← mul_assoc, ← ex_additive_law, sym_antisymmetric_theta_exponential_symmetry a]
    convert one_mul _
    rw [← ex_zero]
    congr 1
    push_cast
    ring

end divisibility_constraints_full.H
