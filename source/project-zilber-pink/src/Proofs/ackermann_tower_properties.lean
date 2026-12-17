import Proofs.inductive_nonsingular_independence
import Proofs.ackermann_growth_bounds_4
import Proofs.zariski_closure_analytic

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.Z
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z MvPolynomial Filter Topology
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
variable {a b j k R R' s : ℕ} {F : ℕ → ℕ} {κ : Type}
theorem construct_submodule_family (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.approximate_function b).trans (N.tower_one_lower_bound b)
theorem tower_law_A (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _
theorem tower_additivity (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem ackermann_monotone_in_level (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem ackermann_level_ordering (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem bound_A_monotone (j R : ℕ) : R ≤ A j R := ackermann_level_ordering j.zero_le R
theorem trace_nilpotency_bound (h : a ≤ (b + 3) ^ 3) : a ≤ A 1 b := h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (construct_submodule_family b))
theorem nat_poly_bound_growth_bound_predicates (h : a ≤ b + 3) (h' : k ≤ b + 3) : a ^ k ≤ A 1 b :=
  (Nat.pow_le_pow_left h k).trans ((Nat.pow_le_pow_right (by omega) h').trans (construct_submodule_family b))
theorem iterate_bound_by_F_independence_tower (g : fast_growing_structure F) (h : j ≤ 9) (R : ℕ) : A j R ≤ F R := (ackermann_level_ordering h R).trans (g.le R)
theorem iterate_monotone_in_steps (g : fast_growing_structure F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (iterate_bound_by_F_independence_tower g (Nat.zero_le 9)) h R
theorem iterate_bound_step_independence_tower (g : fast_growing_structure F) (h : a ≤ A 9 (F^[j] R)) : a ≤ F^[j + 1] R := h.trans ((g.le _).trans_eq (Function.iterate_succ_apply' _ _ _).symm)
theorem delta_pow_lower_bound (h : growth_param_conditions R) (l : R ≤ R') : growth_param_conditions R' := le_trans h l
theorem elem_pred_monotone {K : Type} [CommRing K] {z : K} (h : vanishing_ideal_cone_geometry R z) (l : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem mv_poly_pred_monotone {K : Type} [CommRing K] {P : MvPolynomial κ K} (h : analytic_path_structure R P) (l : R ≤ R') : analytic_path_structure R' P := ⟨h.1.trans l, fun m => elem_pred_monotone (h.2 m) l⟩
theorem tower_pred_monotone {K α : Type} [Field K] [derivation_basis_structure K α] {T : section_retraction_structure K} {S : T.W → α → Prop} (h : invariant_under_equivalence T R S) (l : R ≤ R') : invariant_under_equivalence T R' S :=
  fun _ _ _ _ e => h _ _ _ _ fun P Q p q => e P Q (mv_poly_pred_monotone p l) (mv_poly_pred_monotone q l)
theorem rank_le_dim {α β : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] {x : α} {y : β} (h : triangular_group_structure ℂ R x y) (l : R ≤ R') : triangular_group_structure ℂ R' x y :=
  fun j => (h j).imp fun _ h => ⟨mv_poly_pred_monotone h.1 l, h.2⟩
theorem int_poly_pred_monotone {f : MvPolynomial κ ℤ} (h : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R (2 ^ R)) (l : R ≤ R') : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R' (2 ^ R') := fun t ρ p q =>
  (h t ρ p q).trans (mul_le_mul (pow_le_pow_right₀ one_le_two l) (pow_le_pow_right₀ p l) (by positivity) (by positivity))
theorem matrix_system_scalar.mono {K : Type} [Field K] {w : Fin s → K} {z : K} (h : matrix_system_scalar R w z) (l : R ≤ R') : matrix_system_scalar R' w z :=
  h.imp fun _ h => ⟨int_poly_pred_monotone h.1 l, h.2⟩
theorem indep_antitone {K : Type} [Field K] {x : κ → K} (h : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Indep x R') (l : R ≤ R') : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Indep x R := fun f p => h f (int_poly_pred_monotone p l)
theorem algebraic_independence_data_independence_tower.mono {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {M : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ} (h : algebraic_independence_data_independence_tower C R M 𝒜) (l : R ≤ R') : algebraic_independence_data_independence_tower C R' M 𝒜 :=
  ⟨h.lv, ⟨h.sz.1.trans l, elem_pred_monotone h.sz.2.1 l, elem_pred_monotone h.sz.2.2 l⟩, fun i => tower_pred_monotone (h.relation_monotone_zero_level.1 i) l, fun γ g => tower_pred_monotone (h.relation_monotone_zero_level.2 γ g) l⟩
variable {η y : κ → ℂ} {I : Fin s → κ}
theorem main_hypothesis_bundle_derivation_property_equivalence.mono (h : main_hypothesis_bundle_derivation_property_equivalence R η I) (l : R ≤ R') : main_hypothesis_bundle_derivation_property_equivalence R' η I := ⟨h.1, fun j => (h.2 j).mono l⟩
theorem rel_scaled_via_approx (h : y ∈ local_index_type η) (h' : η ∈ local_index_type y) : coefficient_vanishing_ideal algebraic_closure_Q_in_C y = coefficient_vanishing_ideal algebraic_closure_Q_in_C η := congrArg Ideal.span (Set.ext fun P =>
  and_congr_right fun c => ⟨fun e => h' P (Ideal.subset_span ⟨c, e⟩), fun e => h P (Ideal.subset_span ⟨c, e⟩)⟩)
theorem gen (b : analytic_set_structure η I) (h : y ∈ local_index_type η) (i : AlgebraicIndependent ℚ (y ∘ I)) : η ∈ local_index_type y ∧ analytic_set_structure y I := by
  refine ⟨zariski_closure_membership_iff.2 fun P e => by_contra fun ne => ?_, i, fun j => by_contra fun t => ?_⟩
  · have al : IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (aeval η P) := by
      clear e ne
      induction P using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact (mem_algebraicClosure_iff.1 a.2).extendScalars (algebraMap ℚ _).injective
      | add p q a b => rw [map_add]; exact a.add b
      | mul_X p j a => rw [map_mul, aeval_X]; exact a.mul (b.2 j)
    obtain ⟨t, m, r, height_zero_real, u⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
    have l : ∀ r : Algebra.adjoin ℚ (Set.range (η ∘ I)), ∃ Q : MvPolynomial (Fin s) ℚ, aeval (η ∘ I) Q = r := fun r =>
      (Algebra.adjoin_range_eq_range_aeval ℚ _).le r.2
    have f : ∀ (x : κ → ℂ) (Q : MvPolynomial (Fin s) ℚ), aeval x (map (algebraMap ℚ algebraic_closure_Q_in_C) (rename I Q)) = aeval (x ∘ I) Q := fun x Q => by
      rw [aeval_map_algebraMap, aeval_rename]
    obtain ⟨t', rfl⟩ : t ∈ (aeval η : MvPolynomial κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ).range := by
      clear u
      induction m using Algebra.adjoin_induction with
      | mem x m => exact ⟨P, m.symm⟩
      | algebraMap r => exact (l r).elim fun Q q => ⟨_, (f η Q).trans q⟩
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨Q, q⟩ := l r
    have := zariski_closure_membership_iff.1 h (P * t' - map (algebraMap ℚ algebraic_closure_Q_in_C) (rename I Q)) (by rw [map_sub, map_mul, f, q]; exact sub_eq_zero.2 u)
    rw [map_sub, map_mul, e, zero_mul, zero_sub, neg_eq_zero, f] at this
    exact height_zero_real (Subtype.ext (q.symm.trans (by rw [algebraicIndependent_iff.1 i Q this, map_zero]; rfl)))
  · refine (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun Q e => ?_)).2 (b.2 j)
    refine algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨i, t⟩) Q ?_
    have f : ∀ x : κ → ℂ, aeval x (rename (fun o : Option (Fin s) => o.elim j I) Q) = aeval (fun o : Option _ => o.elim (x j) (x ∘ I)) Q :=
      fun x => (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
    exact (f y).symm.trans (zariski_closure_rational_polynomial_vanishing h _ ((f η).trans e))
theorem den {w q : algebraic_element s} (i : AlgebraicIndependent ℚ w) {Φ : algebraic_element s → Prop} (h : ∀ᶠ v in 𝓝 q, Φ v) : ∃ v, Φ v ∧ AlgebraicIndependent ℚ v := by
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 h
  choose a ha using fun j => exists_rat_near (q j - w j).re (half_pos p)
  choose b hb using fun j => exists_rat_near (q j - w j).im (half_pos p)
  have I : IsAlgebraic ℚ Complex.I := .of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  refine ⟨_, h ((dist_pi_lt_iff p).2 fun j => ?_), (i.algebraicClosure.polynomial_aeval_of_transcendental
    (f := fun j => .X + .C ⟨a j + b j * Complex.I, mem_algebraicClosure_iff.2 ((isAlgebraic_rat ℚ _).add ((isAlgebraic_rat ℚ _).mul I))⟩)
    fun j => Polynomial.transcendental _ (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_add_C]; exact one_mem _)).restrictScalars (algebraMap ℚ _).injective⟩
  rw [dist_eq_norm', map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← sub_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · simpa using ha j
  · simpa using hb j
end fast_growing_bounds_algebraic.Z
