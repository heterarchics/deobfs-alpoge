import Proofs.spanning_family_axioms
import Proofs.bounded_factorization_galois
import Proofs.vanishing_ideal_zero_set
import Proofs.ackermann_valuation_transfer
import Proofs.bounded_eval_height_span

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.sl2_triple_quadratic_forms
open almost_complex_lattice_automorphic MvPolynomial analytic_homogeneous_polynomial_framework fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex fast_growing_bounds_algebraic.K gl_scaling_invariance
variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

theorem ultrametric_alg_closed_embedding (b : growth_param_conditions N) (c : Fintype.card τ ≤ N) (c' : Fintype.card σ ≤ N) {P : σ → MvPolynomial τ ℂ} (p : ∀ i, analytic_path_structure N (P i))
    {H : MvPolynomial σ ℂ} (h : analytic_path_structure N H) : ∃ Q, analytic_path_structure (A 1 N) Q ∧ ∀ x, eval x Q = eval (cauchy_approximation P x) H := by
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (holds_free_lattice_evaluation.to_mvpolynomial ℂ _ _ N b ((Q.H.cardinality_of_function_space _).trans_le c) ((Q.H.cardinality_of_function_space _).trans_le c')).2.2.2.2.1 _ _ _ (galois_stability_and_bound_framework.automorphic_pair_conclusion.bounded_mv_polynomial_matrix_rank p)
    (galois_stability_and_bound_framework.automorphic_pair_conclusion.bounded_mv_polynomial_matrix_rank (a := fun _ : Unit => H) fun _ => h) ((), ())
  exact ⟨rename (Prod.fst : τ × Unit → τ) Q, tower_exp_and_integral_bounds.rank_preserved_under_injective_rename (fun _ _ e => Prod.ext e rfl) q_bracket_bound, fun x =>
    (eval_rename (Prod.fst : τ × Unit → τ) x Q).trans (pm_identity x).symm⟩
theorem indicator_vec (p v : σ → ℂ) (g : MvPolynomial σ ℂ) : HasDerivAt (fun t : ℂ => eval (p + t • v) g) (∑ i, eval p (pderiv i g) * v i) 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add f g a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X f j a =>
    convert a.fun_mul (((hasDerivAt_id' (0 : ℂ)).mul_const (v j)).const_add (p j)) using 1
    · simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, zero_smul, add_zero, zero_mul,
      one_mul, Finset.sum_mul]
    rw [add_comm, Finset.sum_eq_single j (f := fun i => eval p f * eval p (pderiv i (X j)) * v i) (fun i _ n => by simp [pderiv_X_of_ne n.symm])
      (by simp), pderiv_X_self, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem axiom_of_nonvanishing_instance : linear_independent_span_extension := by
  rintro B ι κ _ _ Y Z Θ b f_preserves_bound c d inv_apply_2 _ ⟨y₀, u₀, s₀, s0, rfl⟩
  classical
  have c' : Fintype.card (κ ⊕ ι) ≤ b := Fintype.card_sum.trans_le (by omega)
  have I := by
    have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) (Fintype.card κ) 0 := ⟨le_add_self.trans c⟩
    have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) (Fintype.card ι) 0 := ⟨le_self_add.trans c⟩
    have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound f_preserves_bound) d).comp
    exact ((holds_free_lattice_evaluation.witt_ideal Unit (κ ⊕ ι) (A 1 b) (fun p => ∃ z : ι → ℂ, pair_in_scaled_fiber_product Y Θ Z (fun k => p.2 (.inl k), z) ∧ ∑ i, p.2 (.inr i) * z i = 0) () (tower_one_lower_bound f_preserves_bound)
      (Nat.zero_le _) (base_three_property_automorphism_valuation_transfer c') (valuation_bound_implies_coverage f_preserves_bound)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  rw [A_composition_law_bounded_growth_height_transcendence] at I
  generalize hT : {x : κ ⊕ ι → ℂ | _} = T at I
  have image_in_domain : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → ∀ w : ι → ℂ, ∑ i, w i * Z y i = 0 → Sum.elim (s • Θ y) w ∈ T := fun y u s z w e =>
    hT.le ⟨Z y, ⟨y, u, s, 1, z, one_ne_zero, Prod.ext rfl (one_smul _ _).symm⟩, e⟩
  obtain ⟨-, t, e, P, p1, p2, two_pow_le_ack_three⟩ := inv_apply_2 y₀ u₀
  have m₀ := image_in_domain y₀ u₀ s₀ s0 0 (by simp)
  obtain ⟨g, ⟨g1, g2⟩, eta2_over_eta3_cubed⟩ : ∃ g ∈ {f ∈ vanishingIdeal ℂ T | analytic_path_structure (A (9 + 1) b) f}, eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) g) ≠ 0 := by
    by_contra! k
    have f : rename .inl (P t) * ∑ i, rename .inl (P i) * X (.inr i) ∈ vanishingIdeal ℂ T := by
      rw [← hT]
      rintro x ⟨_, ⟨y, u, s, s', -, s1, q⟩, w⟩
      obtain ⟨q_bracket_bound, rfl⟩ := Prod.mk.inj q
      have r : ∀ i, eval x (rename .inl (P i)) = s ^ e * eval (Θ y) (P i) := fun i =>
        (eval_rename _ _ _).trans ((congrArg (eval · _) q_bracket_bound).trans (theta_series_lie_algebra.hom_preserves_smul (p1 i) s _))
      change eval x _ = 0
      simp only [map_mul, map_sum, r, eval_X]
      by_cases z : eval (Θ y) (P t) = 0
      · rw [z, mul_zero, zero_mul]
      refine mul_eq_zero_of_right _ (mul_left_cancel₀ (mul_ne_zero s1 ((two_pow_le_ack_three y u).2 z)) ?_)
      rw [mul_zero, Finset.mul_sum, ← mul_zero (s ^ e * eval (Θ y) (P t)), ← w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul]; linear_combination -(s' * s ^ e * x (.inr i)) * (two_pow_le_ack_three y u).1 i
    rw [I] at f
    have := (Submodule.span_induction (p := fun f _ => eval (Sum.elim (s₀ • Θ y₀) 0) f = 0 ∧
      eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) f) = 0) (fun f m => ⟨m.1 _ m₀, k f m⟩) (by simp)
      (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) f).2
    have r : eval (Sum.elim (s₀ • Θ y₀) (0 : ι → ℂ)) (rename .inl (P t)) ≠ 0 :=
      ((eval_rename Sum.inl (Sum.elim (s₀ • Θ y₀) 0) _).trans (theta_series_lie_algebra.hom_preserves_smul (p1 t) s₀ _)).trans_ne (mul_ne_zero (pow_ne_zero _ s0) p2)
    simp [Pi.single_apply, apply_ite, r] at this
  have bound_iterated := tower_one_lower_bound (j := 11) f_preserves_bound
  choose Q q_bracket_bound pm_identity using fun i => ultrametric_alg_closed_embedding bound_iterated (base_three_property_automorphism_valuation_transfer (le_add_self.trans c)) (base_three_property_automorphism_valuation_transfer c') (P := Sum.elim X 0) (H := pderiv (.inr i) g)
    (Sum.rec (tower_exp_and_integral_bounds.variable_satisfies (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) fun _ => ⟨Nat.zero_le _, fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))⟩)
    (mv_poly_pred_monotone (arithmetical_definability.derivative_coefficient_valuation_bound g2 (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) _) ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (tower_one_lower_bound f_preserves_bound)).trans A_composition_law_bounded_growth_height_transcendence.le))
  have ev_negation_identity : ∀ x i, cauchy_approximation Q x i = eval (Sum.elim x 0) (pderiv (.inr i) g) := fun x i =>
    (pm_identity i x).trans (congrArg (eval · _) (funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
  refine ⟨Q, fun i => mv_poly_pred_monotone (q_bracket_bound i) (A_composition_law_bounded_growth_height_transcendence.le.trans (A_monotone_lie_algebra_determinant_bounds (by decide))), fun z => eta2_over_eta3_cubed ((ev_negation_identity _ t).symm.trans (congrFun z t)), fun y u s z => ?_⟩
  obtain ⟨-, t', _, _, -, o, o'⟩ := inv_apply_2 y u
  have n := (o' y u).2 o
  refine ⟨cauchy_approximation Q (s • Θ y) t' / Z y t', funext fun i => ?_⟩
  have := (indicator_vec (Sum.elim (s • Θ y) 0) (Sum.elim 0 (Pi.single i (Z y t') - Pi.single t' (Z y i))) g).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun a => Eq.trans
      (congrArg (eval · g) (funext (Sum.rec (fun _ => by simp) fun _ => by simp)))
      (g1 _ (image_in_domain y u s z (a • (Pi.single i (Z y t') - Pi.single t' (Z y i))) (by simp [mul_sub, sub_mul, Pi.single_apply]; ring)))))
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, ev_negation_identity, ev_negation_identity]
  simpa [mul_sub, Pi.single_apply, sub_eq_zero] using this
end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.sl2_triple_quadratic_forms
