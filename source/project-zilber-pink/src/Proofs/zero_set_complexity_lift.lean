import Proofs.polynomial_degree_tower_bounds
import Proofs.equivariant_point_transfer
import Proofs.polynomial_vanishing_valuation
import Proofs.rank_bound_monotonicity
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace diophantine_approximation_bounds_7.matrix_entrywise_analytic_complex_structure_analytic_matrices
open MvPolynomial fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.U.minimal_idempotent_structure Set
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix Le)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
open good_triples_height (valuation_matrix_data approximation_structure_probabilistic_independence_bounds is_compatible_galois_descent_and_valuation_bounds parametric_algebraic_dependence)
open almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers (homogeneous_eval_scalar_mul)
variable {B B' κ κ' : Type} {X V W : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}
theorem height_one_real {a x : κ → ℂ} {b y : κ' → ℂ} (h : valid_params_probabilistic_independence_bounds (fun k : κ × κ' => a k.1 * b k.2) fun k => x k.1 * y k.2)
    (n : (fun k : κ × κ' => a k.1 * b k.2) ≠ 0) : valid_params_probabilistic_independence_bounds a x ∧ valid_params_probabilistic_independence_bounds b y := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨n1, shift_two⟩ := mul_ne_zero_iff.1 ((congrFun e k).trans_ne (mul_ne_zero s0 n))
  exact ⟨⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n)) shift_two, funext fun i =>
    (eq_div_of_mul_eq shift_two (congrFun e (i, k.2))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    _, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n)) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
variable [Fintype κ] [Fintype κ']
theorem lift (ζ : ℂ) {N d k : ℕ} {f : MvPolynomial κ ℂ} (h : f.totalDegree ≤ d) (w : f.IsHomogeneous k) (n : (κ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k ∧
      integer_matrix_properties F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧ ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (MvPolynomial.X (.inl 0) ^ i * ∏ k ∈ m.support, MvPolynomial.X (.inr k) ^ m k),
    .sum _ _ _ fun m u => .sum _ _ _ fun i _ => ?_, fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · convert (isWeightedHomogeneous_C _ _).mul (((isWeightedHomogeneous_X ℤ _ _).pow i).mul
      (IsWeightedHomogeneous.prod m.support (fun k => MvPolynomial.X (Sum.inr k : Fin 1 ⊕ κ) ^ m k) (fun k => m k • 1)
        (w := Sum.elim (fun _ => 0) fun _ => 1) fun k _ => (isWeightedHomogeneous_X ℤ _ (Sum.inr k)).pow (m k)))
    rw [← w (mem_support_iff.1 u)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl 0) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
attribute [local irreducible] fast_growing_bounds_algebraic.A
theorem zero_preserving_integer_lift (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) (pair_action_identity : bounded_set_finiteness) (b : growth_param_conditions R) (c : Fintype.card κ ≤ R) : ∃ ζ : ℂ, is_compatible_galois_descent_and_valuation_bounds (fun _ : Fin 1 => ζ) (A 1 R) (A 1 R) ∧
    ∀ (f : MvPolynomial κ ℂ) k, analytic_path_structure R f → f.IsHomogeneous k → ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, valuation_matrix_data (A 1 (A 1 R)) {F} ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = 0 ↔ eval w f = 0 := by
  obtain ⟨-, -, ζ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ := pair_action_identity R {z | vanishing_ideal_cone_geometry R z} b fun _ h => h
  have choice_q_H_pi_bound := tower_exp_and_integral_bounds.bound_A_monotone 1 R
  have shift_le_out : growth_param_conditions (A 1 R) := b.trans choice_q_H_pi_bound
  generalize A 1 R = d at *
  have l1 := le_refl d
  refine ⟨ζ, ?_, fun g k ⟨g2, eta2_over_eta3_cubed⟩ w => ?_⟩
  · rw [← power_p_minus_one_in_closure] at convexity_bound
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional total_scale.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, convexity_bound.1.trans l1, fun _ => rfl, ?_⟩
    have h := almost_complex_lattice_automorphic.lie_adjugation_intertwining.contraction_like_map.weight_entry_bound (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨total_scale, fun s => (bounded_complex_number_property_holds_root_norm_and_integrality _ _ ((bounded_complex_number_property_holds_root_norm_and_integrality _ _ integer_matrix_one).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  choose q q_bracket_bound pm_identity ev_negation_identity using fun m => four_vector_interleave _ (eta2_over_eta3_cubed m)
  choose n matrix_right_inverse matrix_left_inverse using fun m i => alg_closure_over_Q.proportional_entries_from bounded_complex_number_property_holds_root_norm_and_integrality (pm_identity m i)
  obtain ⟨F, f_i_nonzero, f1, f2⟩ := lift ζ (g2.trans choice_q_H_pi_bound) w n d.factorial matrix_right_inverse fun m => by
    rw [← ev_negation_identity, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (q_bracket_bound m)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [matrix_left_inverse, Rat.smul_def, mul_assoc]
  have D : ∀ {j}, Le j d d := Le.le_of_le_R le_rfl
  refine ⟨F, forall_eq.2 ⟨fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
    exact_mod_cast (alg_closure_over_Q.bound_A_monotone shift_le_out (Le.mul (Le.Le_antitone (tower_exp_and_integral_bounds.support_card_le_bound (c.trans choice_q_H_pi_bound) (g2.trans choice_q_H_pi_bound))
      (Le.pow (Le.add D Le.rational_num_bound) (Le.add D Le.rational_num_bound))) (Le.mul (Le.add D Le.rational_num_bound) (Le.mul (Le.le_factorial D) D)))).trans
      Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 (alg_closure_over_Q.bound_A_monotone shift_le_out (Le.add D D))) (by positivity) (by positivity)), k, f_i_nonzero⟩, fun w => ?_⟩
  rw [f2, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
theorem zero_set_characterization_iterate_bounds_and_zero_sets (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) {r : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : valuation_matrix_data r 𝒢) (l : 2 ^ r ≤ R) :
    ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, analytic_path_structure R P ∧ ∃ k, P.IsHomogeneous k) ∧ approximation_structure_probabilistic_independence_bounds X θ 𝒢 0 = {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0} := by
  refine ⟨(fun F => rename (Sum.elim Fin.elim0 id) (map (algebraMap ℤ ℂ) F)) '' 𝒢, forall_mem_image.2 fun F m => ⟨tower_exp_and_integral_bounds.rank_preserved_under_injective_rename (by
    rintro (i | i) (i' | i') e; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ e]) ⟨((Finset.sup_mono (support_map_subset _ F)).trans
      (p1 _ F _ _ (h F m).1).1).trans (Nat.lt_two_pow_self.le.trans l), fun μ => ?_⟩, (h F m).2.imp fun k i => ?_⟩,
    Set.ext fun p => and_congr_right' ((forall₂_congr fun F _ => ?_).trans forall_mem_image.symm)⟩
  · rw [coeff_map]
    exact tower_exp_and_integral_bounds.alpha_k_is_integer (by exact_mod_cast ((p1 _ F _ _ (h F m).1).2 μ).trans (show (2 : ℝ) ^ r ≤ R by exact_mod_cast l)) (Nat.one_le_two_pow.trans l)
  · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
    exact ((show F.IsHomogeneous k from i).map _).rename_isHomogeneous
  · rw [eval_rename, eval_map, aeval_def, show θ p ∘ Sum.elim Fin.elim0 id = Sum.elim (0 : Fin 0 → ℂ) (θ p) from funext (Sum.rec (·.elim0) fun _ => rfl)]

variable (alternating_form : bounded_equivalence_instance_one) (b : growth_param_conditions R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include alternating_form b c c'
theorem self (ε : κ' ≃ κ) (e : ∀ p i, θ' p i = θ p (ε i)) (g : complex_invariance R fun x => ∃ p ∈ X, valid_params_probabilistic_independence_bounds (θ' p) x) : complex_invariance (A 9 R) (pair_in_scaled_fiber_product X θ θ) := by
  have := bounded_equivalence_extension.sc_from_ack_two alternating_form b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨c⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ') 0 := ⟨c'⟩
  generalize hS : (fun x => ∃ p ∈ X, valid_params_probabilistic_independence_bounds (θ' p) x) = S at g
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) g).comp
  have k : complex_invariance ((sc_from_ack_two b).tower_10_pow_100 9) fun p : (κ → ℂ) × (κ → ℂ) => S (fun i => p.1 (ε i)) ∧ ∃ t : ℂ, ¬t = 0 ∧ ∀ i, p.2 i = t * p.1 i := bounded_equivalence_monotone (sc_from_ack_two b) 9
  subst hS
  unfold A
  refine (congrArg (complex_invariance _) (funext fun p => propext ⟨?_, fun ⟨⟨y, u, s, s0, o⟩, t, t0, o'⟩ => ?_⟩)).mpr k
  · rintro ⟨y, u, s, t, s0, t0, rfl⟩
    exact ⟨⟨y, u, s, s0, funext fun i => congrArg (s * ·) (e y i).symm⟩, t / s, div_ne_zero t0 s0, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
  · have : p.1 = s • θ y := funext fun i => by simpa [e] using congrFun o (ε.symm i)
    exact ⟨y, u, s, t * s, s0, mul_ne_zero t0 s0, Prod.ext this (funext fun i => by rw [o', this]; exact (mul_assoc _ _ _).symm)⟩
variable (witt_ideal : lie_ideal_nerette_bound) (g : complex_invariance R (pair_in_scaled_fiber_product X θ θ'))
include witt_ideal g
theorem subset_zero_set_bound (v : definable_set_via_polynomials X θ univ R V) (l : V ⊆ W) (h : ∀ q ∈ W, ∃ p ∈ V, valid_params_probabilistic_independence_bounds (θ' p) (θ' q)) {w ω : ℕ} (d : parametric_algebraic_dependence θ' w ω W) :
    parametric_algebraic_dependence θ' w (A 27 (A 9 R)) W := fun a => by
  have galois_gl_finite_fiber_3 := tower_exp_and_integral_bounds.bound_A_monotone 9 R
  by_cases z : Fintype.card κ' < Fintype.card (Fin (w + 2))
  · obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a z
    exact ⟨.X i - .X i', sub_ne_zero.2 (X_injective.ne n), ⟨⟨1, (P.iterate_R_ge_two b (k := 1)).trans (galois_gl_finite_fiber_3.trans (tower_exp_and_integral_bounds.bound_A_monotone 27 _)), IsHomogeneous.sub
      (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ i')⟩, fun _ => trivial⟩, fun p _ => by simp [e]⟩
  replace z := (not_lt.1 z).trans c'
  have k : complex_invariance (A 9 R) fun p : (κ → ℂ) × (Fin (w + 2) → ℂ) => ∃ u : κ' → ℂ, pair_in_scaled_fiber_product X θ θ' (p.1, u) ∧ ∀ i, p.2 i = u (a i) := by
    have := bounded_equivalence_extension.sc_from_ack_two alternating_form b
    have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨c⟩
    have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ') 0 := ⟨c'⟩
    have : sc_reaches_class (sc_from_ack_two b) (Fintype.card (Fin (w + 2))) 0 := ⟨z⟩
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) g).comp
    unfold A
    exact bounded_equivalence_monotone (sc_from_ack_two b) 9
  have g' : complex_invariance (A 9 R) (pair_in_scaled_fiber_product X θ fun p => θ' p ∘ a) := by
    refine (congrArg (complex_invariance _) (funext fun p => propext ⟨?_, fun ⟨u, ⟨y, m, s, t, s0, t0, o⟩, o'⟩ => ⟨y, m, s, t, s0, t0,
      Prod.ext (congrArg Prod.fst o :) (funext fun i => (o' i).trans (congrFun (congrArg Prod.snd o :) _))⟩⟩)).mpr k
    rintro ⟨y, m, s, t, s0, t0, rfl⟩
    exact ⟨_, ⟨y, m, s, t, s0, t0, rfl⟩, fun _ => rfl⟩
  obtain ⟨f, f_i_nonzero, ⟨⟨k, -, f1⟩, -⟩, f2⟩ := d a
  obtain ⟨x, n⟩ := U.unit_eigenvalue_nonzero f_i_nonzero
  have := mt (fun h => homogeneous_vanishing_extension_field_reduction_and_iterate_bounds (x := x) (b.trans galois_gl_finite_fiber_3) (c.trans galois_gl_finite_fiber_3) (z.trans galois_gl_finite_fiber_3) witt_ideal alternating_form g' (v.imp fun _ u => ⟨fun P m => degree_bound_monotone_field_reduction_and_iterate_bounds (u.1 P m) galois_gl_finite_fiber_3, u.2⟩) h f1
    fun y m => f2 y (l m)) n
  simp only [not_forall] at this
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := this
  refine ⟨P, fun e => two_pow_le_ack_three (by rw [e, map_zero]), p1, fun q m => ?_⟩
  obtain ⟨p, m', s, -, e⟩ := h q m
  obtain ⟨k, -, o⟩ := p1.1
  rw [e, show (s • θ' p) ∘ a = s • (θ' p ∘ a) from rfl, homogeneous_eval_scalar_mul o, p2 p m', mul_zero]
theorem reverse_zero_set_lift (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) (pair_action_identity : bounded_set_finiteness) {T : Set (MvPolynomial κ ℂ)} (t : ∀ P ∈ T, analytic_path_structure R P ∧ ∃ k, P.IsHomogeneous k) {X' V' : Set B'} {Θ : B' → κ' → ℂ}
    (cl : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X' (theta_specialization Θ) V') (h : ∀ w ∈ V', ∃ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, valid_params_probabilistic_independence_bounds (θ' p) (Θ w))
    (h' : ∀ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ∃ w ∈ V', θ' p = Θ w) : ∃ (𝒢 : Set (MvPolynomial (Fin 1 ⊕ κ') ℤ)) (a : Fin 1 → ℂ),
      valuation_matrix_data (A 20 R) 𝒢 ∧ is_compatible_galois_descent_and_valuation_bounds a (A 19 R) (A 19 R) ∧ V' = approximation_structure_probabilistic_independence_bounds X' Θ 𝒢 a := by
  have d : complex_invariance R fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0 := fun _ u _ u' e z P m => by
    have k : ∀ u : κ → ℂ, ev u (rename (·, ()) P) = eval u P := fun u => eval_rename _ _ _
    exact (k u').symm.trans (((e _ _ (tower_exp_and_integral_bounds.rank_preserved_under_injective_rename (Prod.mk_left_injective ()) (t P m).1) (tower_exp_and_integral_bounds.constant_polynomial_valuation (tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b)))).1
      ((k u).trans ((z P m).trans (eval_C _).symm))).trans (eval_C _))
  have k : complex_invariance (A 9 R) fun p : Unit × (κ' → ℂ) => ∃ u : κ → ℂ, pair_in_scaled_fiber_product X θ θ' (u, p.2) ∧ (fun u => ∀ P ∈ T, eval u P = 0) u := by
    have := bounded_equivalence_extension.sc_from_ack_two alternating_form b
    have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨c⟩
    have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ') 0 := ⟨c'⟩
    generalize (fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0) = S at d
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) g).comp
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) d).comp
    unfold A
    exact bounded_equivalence_monotone (sc_from_ack_two b) 9
  have id := ((witt_ideal Unit _ _ _ () (b.trans (tower_exp_and_integral_bounds.bound_A_monotone 9 R)) (Nat.zero_le _) (c'.trans (tower_exp_and_integral_bounds.bound_A_monotone 9 R)) k).2 _ (Or.inl rfl)).2 (·.elim)
  rw [tower_exp_and_integral_bounds.A_composition_law_bounded_growth_height_transcendence] at id
  obtain ⟨ζ, integer_matrix_one, total_scale⟩ := zero_preserving_integer_lift bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity (b.trans (tower_exp_and_integral_bounds.bound_A_monotone (9 + 9) R)) (c'.trans (tower_exp_and_integral_bounds.bound_A_monotone _ R))
  simp only [tower_exp_and_integral_bounds.A_composition_law_bounded_growth_height_transcendence] at integer_matrix_one total_scale
  obtain ⟨U, u, e⟩ := cl
  refine ⟨{F | valuation_matrix_data (A 20 R) {F} ∧ ∀ w ∈ V', aeval (Sum.elim (fun _ => ζ) (Θ w)) F = 0}, _, fun F m => m.1 F rfl, integer_matrix_one, Subset.antisymm
    (fun w m => ⟨(e.le m).1, fun F n => n.2 w m⟩) fun w m => e.ge ⟨m.1, fun f n => ?_⟩⟩
  obtain ⟨i, P, p, -, rfl⟩ := u n
  refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Θ w))) ?_
  · rintro f ⟨f1, f2, l_fixes_vector_c⟩
    refine (sum_homogeneousComponent f).subst (motive := (· ∈ RingHom.ker (eval (Θ w)))) (sum_mem fun i l => ?_)
    obtain ⟨F, a1, a2⟩ := total_scale _ i ⟨(homogeneousComponent_isHomogeneous i f).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 l).trans f2), fun μ => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [l_fixes_vector_c μ, tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (tower_exp_and_integral_bounds.predicate_implies_R_at_least_one (l_fixes_vector_c μ))]⟩ (homogeneousComponent_isHomogeneous i f)
    refine (a2 _).1 (m.2 F ⟨a1, fun y v => (a2 _).2 (homogeneous_component_vanishes_on_scaling (fun s s0 => ?_) (Finset.mem_range.1 l))⟩)
    obtain ⟨p, q, s', s1, o⟩ := h y v
    exact f1 _ ⟨_, ⟨p, q.1, 1, s * s', one_ne_zero, mul_ne_zero s0 s1, Prod.ext (one_smul _ _).symm (by rw [o, smul_smul])⟩, q.2⟩
  · rintro x ⟨v, ⟨y, m, s, s', s0, -, o⟩, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj o
    obtain ⟨w', w_of_EE_identity, w_of_WEx_identity⟩ := h' y ⟨m, fun P n => (t P n).2.elim fun k q =>
      (mul_eq_zero.1 ((homogeneous_eval_scalar_mul q _ _).symm.trans (z P n))).resolve_left (pow_ne_zero _ s0)⟩
    exact (homogeneous_eval_scalar_mul p _ _).trans (mul_eq_zero_of_right _ (w_of_WEx_identity ▸ (e.le w_of_EE_identity).2 _ n))
end diophantine_approximation_bounds_7.matrix_entrywise_analytic_complex_structure_analytic_matrices
