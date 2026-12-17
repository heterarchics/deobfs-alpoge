import Proofs.ackermann_growth_bound_2
import Proofs.bounded_predicate_tower
import Proofs.archimedean_height_extension
import Proofs.theta_series_fiber

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.alg_closure_over_Q
open automorphic_transfer_framework MvPolynomial
open fast_growing_bounds_algebraic (growth_param_conditions A vanishing_ideal_cone_geometry analytic_path_structure complex_invariance derivation_basis_structure)
open fast_growing_bounds_algebraic.tower_exp_and_integral_bounds (denominator_monotone zero_bounded_tower_exp_and_integral_bounds support_card_le_bound)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
open approximation_growth_bounds (Le le_one_of_le_enum)
variable {σ τ : Type} {R d : ℕ}

theorem rename_preserves_coeff_bound {P : MvPolynomial σ ℂ} (h : analytic_path_structure R P) (l : R ≤ d) (p : 1 ≤ d) {e : σ → τ} (i : Function.Injective e) : analytic_path_structure d (rename e P) :=
  ⟨((totalDegree_rename_le _ _).trans h.1).trans l, fun m => by
    by_cases z : (rename e P).coeff m = 0
    · rw [z]; exact zero_bounded_tower_exp_and_integral_bounds p
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
    rw [coeff_rename_mapDomain _ i]
    exact denominator_monotone (h.2 u) l⟩
theorem property_preserved_under_disjoint_union [Fintype σ] [Fintype τ] {S : (σ → ℂ) × (τ → ℂ) → Prop} (h : complex_invariance R S) (l : R ≤ d) (p : 1 ≤ d) :
    complex_invariance d fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl, w.2 ∘ .inr) := fun _ w _ w' u => h () _ () _ fun P Q a b => by
  let e : σ × Unit ⊕ τ × Unit → Empty ⊕ (σ ⊕ τ) × Unit := fun x => .inr (x.map Prod.fst Prod.fst, ())
  have i : Function.Injective e := by rintro (⟨x, _⟩ | ⟨x, _⟩) (⟨y, _⟩ | ⟨y, _⟩) c <;> simp_all [e]
  have v : ∀ (w : Unit × (σ ⊕ τ → ℂ)) P, fast_growing_bounds_algebraic.ev (K := ℂ) w (rename e P) = fast_growing_bounds_algebraic.ev (K := ℂ) (w.2 ∘ Sum.inl, w.2 ∘ Sum.inr) P := fun w P =>
    (eval_rename e _ P).trans (congrArg (eval · P) (funext (by rintro (x | x) <;> rfl)))
  rw [← v, ← v, ← v, ← v]
  exact u _ _ (rename_preserves_coeff_bound a l p i) (rename_preserves_coeff_bound b l p i)
theorem lift [Fintype σ] (ζ : ℂ) {N : ℕ} {f : MvPolynomial σ ℂ} (h : f.totalDegree ≤ d) (n : (σ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Unit ⊕ σ) ℤ, integer_matrix_properties F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (X (.inl ()) ^ i * ∏ k ∈ m.support, X (.inr k) ^ m k),
    fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl ()) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
theorem proportional_entries_from (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) {q : ℚ} (h : vanishing_ideal_cone_geometry d q) : ∃ n : ℤ, |n| ≤ (d.factorial * d : ℕ) ∧ (n : ℂ) = d.factorial * q := by
  obtain ⟨P, a, b, c, e⟩ := h
  obtain ⟨u, v⟩ := (bounded_complex_number_property_holds_root_norm_and_integrality d q ⟨P, a, b, c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos u
  refine ⟨k * q.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hk ▸ Nat.le_mul_of_pos_left _ q.den_pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    rw [hk, Rat.cast_def]
    push_cast
    field_simp
theorem g_S_bound (S : diophantine_approximation_structure_automorphic_transfer_framework) {p : S.A} (m : p ∈ S.X) {u x : S.κ → ℂ} (a : valid_params_probabilistic_independence_bounds (S.θ p) u) (n : ∀ i, u i ≠ 0 → x i ≠ 0)
    (h : ∀ P : MvPolynomial S.κ ℂ, (∀ q ∈ S.X, ∀ y, valid_params_probabilistic_independence_bounds (S.θ q) y → eval y P = 0) → eval x P = 0) : ∃ T ∈ S.X, valid_params_probabilistic_independence_bounds (S.θ T) x := by
  obtain ⟨s, s0, rfl⟩ := a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne p m)
  obtain ⟨T, t1, t2⟩ := S.model.Z_F_family p m
  refine S.model.image x (fun z => n i (mul_ne_zero s0 hi) (congrFun z i)) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun i v =>
    n i (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i v))⟩ fun k P b c => h P ?_
  rintro q v _ ⟨t, -, rfl⟩
  rw [theta_series_lie_algebra.hom_preserves_smul b, c q v, mul_zero]
theorem A_composition_law_bounded_growth_height_transcendence (m n R : ℕ) : A m (A n R) = A (m + n) R := (Function.iterate_add_apply _ _ _ _).symm
theorem bound_A_monotone {a : ℕ} (b : growth_param_conditions R) (h : Le 99 R a) : a ≤ A 1 R :=
  have : 65536 ≤ R := b
  (le_one_of_le_enum b h).trans (ekR_bound_by_ackermann6 (by omega) (by omega))
theorem R_leq_A_k_R (k R : ℕ) : R ≤ A k R := ackermann_level_ordering (Nat.zero_le k) R
attribute [local irreducible] fast_growing_bounds_algebraic.A

theorem bounded_complex_main_property_implication (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) : main_property_implication_diophantine_approximation_bounds_8 := fun witt_ideal pair_action_identity b B => by
  have germ_valuation_axioms : ∀ k, growth_param_conditions (A k b) := fun k => le_trans B (R_leq_A_k_R k b)
  obtain ⟨-, -, ζ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ := pair_action_identity (A 10 b) {z | vanishing_ideal_cone_geometry (A 10 b) z} (germ_valuation_axioms 10) fun _ h => h
  rw [A_composition_law_bounded_growth_height_transcendence] at integer_matrix_one four_vector_interleave convexity_bound
  have l1 : A (1 + 10) b ≤ A 20 b := ackermann_level_ordering (by norm_num) b
  have choice_q_H_pi_bound : A 10 b ≤ A (1 + 10) b := ackermann_level_ordering (by norm_num) b
  have m_divisible_by_three : A 1 (A (1 + 10) b) ≤ A 20 b := (A_composition_law_bounded_growth_height_transcendence _ _ _).trans_le (ackermann_level_ordering (by norm_num) b)
  have shift_le_out := germ_valuation_axioms (1 + 10)
  generalize A (1 + 10) b = d at *
  refine ⟨ζ, ?_, fun s e x h => ?_, fun S S' respects_quadratic_scaling c c' col_dot_symm p p' u u' x x' r a a' hf n n' => ?_⟩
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
  · obtain ⟨q, -, -, rfl⟩ := four_vector_interleave x (denominator_monotone h (R_leq_A_k_R 10 b))
    exact (Polynomial.aeval_algHom_apply (s : ℂ →+* ℂ).toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) e)
  have c2 : Fintype.card (S.κ ⊕ S'.κ) ≤ A 1 b := bound_A_monotone B (by rw [Fintype.card_sum]; exact Le.add (Le.le_of_le_R c) (Le.le_of_le_R c'))
  have id := ((witt_ideal Unit _ (A 1 b) _ () (germ_valuation_axioms 1) (Nat.zero_le _) c2 (property_preserved_under_disjoint_union col_dot_symm (R_leq_A_k_R 1 b) (le_trans (by norm_num) (germ_valuation_axioms 1)))).2 _
    (Or.inl rfl)).2 (·.elim)
  rw [A_composition_law_bounded_growth_height_transcendence] at id
  have key : ∀ f : MvPolynomial (S.κ ⊕ S'.κ) ℂ, (∀ q q' y y', respects_quadratic_scaling.R q q' → valid_params_probabilistic_independence_bounds (S.θ q) y → valid_params_probabilistic_independence_bounds (S'.θ q') y' →
      eval (Sum.elim y y') f = 0) → eval (Sum.elim x x') f = 0 := fun f h => by
    refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Sum.elim x x'))) fun w ⟨q, q', r, a, a'⟩ =>
      (congrArg (eval · f) (Sum.elim_comp_inl_inr w).symm).trans (h q q' _ _ r a a')
    rintro g ⟨g1, g2, eta2_over_eta3_cubed⟩
    choose q q_bracket_bound pm_identity ev_negation_identity using fun m => four_vector_interleave _ (eta2_over_eta3_cubed m)
    choose k matrix_right_inverse matrix_left_inverse using fun m i => proportional_entries_from bounded_complex_number_property_holds_root_norm_and_integrality (pm_identity m i)
    obtain ⟨F, f1, f2⟩ := lift ζ (g2.trans choice_q_H_pi_bound) k d.factorial matrix_right_inverse fun m => by
      rw [← ev_negation_identity, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (q_bracket_bound m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [matrix_left_inverse, Rat.smul_def, mul_assoc]
    have g_at_base : eval (Sum.elim u u') g = 0 := g1 _ ⟨p, p', r, a, a'⟩
    have D : ∀ {j}, Le j d d := Le.le_of_le_R le_rfl
    have := hf F (fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
      exact_mod_cast ((bound_A_monotone shift_le_out (Le.mul (Le.Le_antitone (support_card_le_bound (c2.trans ((ackermann_level_ordering (by norm_num) b).trans choice_q_H_pi_bound)) (g2.trans choice_q_H_pi_bound))
        (Le.pow (Le.add D Le.rational_num_bound) (Le.add D Le.rational_num_bound))) (Le.mul (Le.add D Le.rational_num_bound) (Le.mul (Le.le_factorial D) D)))).trans m_divisible_by_three).trans
        Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 ((bound_A_monotone shift_le_out (Le.add D D)).trans m_divisible_by_three)) (by positivity) (by positivity)))
      (by rw [f2, g_at_base, mul_zero])
    rw [f2] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 d.factorial_ne_zero)
  obtain ⟨T, t1, t2⟩ := g_S_bound S (respects_quadratic_scaling.mem _ _ r).1 a n fun P h => (eval_rename Sum.inl (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r a _ => (eval_rename _ _ _).trans (h q (respects_quadratic_scaling.mem _ _ r).1 y a))
  obtain ⟨T', sum_bounded_by_next_growth, opaque_implication_3⟩ := g_S_bound S' (respects_quadratic_scaling.mem _ _ r).2.1 a' n' fun P h => (eval_rename Sum.inr (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r _ a => (eval_rename _ _ _).trans (h q' (respects_quadratic_scaling.mem _ _ r).2.1 y' a))
  obtain ⟨𝓡, -, cl⟩ := respects_quadratic_scaling.cl
  refine ⟨T, T', ?_, t2, opaque_implication_3⟩
  obtain ⟨s, s0, rfl⟩ := t2
  obtain ⟨s', s1, rfl⟩ := opaque_implication_3
  refine (cl T t1 T' sum_bounded_by_next_growth s s' s0 s1).1 fun f m => key f ?_
  rintro q q' _ _ r ⟨t, t0, rfl⟩ ⟨t', t1, rfl⟩
  exact (cl q (respects_quadratic_scaling.mem _ _ r).1 q' (respects_quadratic_scaling.mem _ _ r).2.1 t t' t0 t1).2 r f m
end diophantine_approximation_bounds_7.alg_closure_over_Q
