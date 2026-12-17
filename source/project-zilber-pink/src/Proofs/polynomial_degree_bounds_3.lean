import Proofs.zero_set_decomposition
import Proofs.encard_differentiable_constrained
import Proofs.quasi_regular_sequence
import Proofs.transcendence_degree_bounds_5

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate
open MvPolynomial Set automorphic_forms.complex_factorization matrix_quadratic_form_bounds.algebraic_closure_countability
open matrix_quadratic_form_bounds.F (trivial_implication_to faithful_variable_substitution coefficient_vanishing_ideal adjoin_range_T theta_specialization homogeneous_poly_eval_set_irreducible_component_dimension_3 affine_substitution)
variable {κ : Type} {w c : ℕ}
theorem rank_bounded_by_card [Fintype κ] (matrix_right_inverse : adjoin_range_T) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : faithful_variable_substitution P j)
    (h : ∀ k, ¬ faithful_variable_substitution P (Fin.cons k j : Fin (w + 1) → κ)) : trivial_implication_to P ≤ w := by
  obtain ⟨f, g⟩ := ((matrix_right_inverse _ P p).1 _).1 le_rfl
  have trace_zero_sl2_subalgebra := Ideal.Quotient.mkₐ_surjective ℂ P
  simp only [alg_indep_iff_poly_vanishes] at i h g
  generalize Ideal.Quotient.mkₐ ℂ P = π at trace_zero_sl2_subalgebra i h g
  have b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by
    obtain ⟨x, rfl⟩ := trace_zero_sl2_subalgebra x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [show π (C a) = algebraMap ℂ _ a from π.commutes a]
      exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ a⟩ : Algebra.adjoin ℂ (range fun i => π (X (j i))))
    | add x y u v => rw [map_add]; exact u.add v
    | mul_X x k u =>
      rw [map_mul]
      refine u.mul (by_contra fun n => h k ?_)
      exact (algebraicIndependent_equiv' (_root_.finSuccEquiv w) (funext fun l => l.cases rfl fun _ => rfl)).2
        ((i.option_iff_transcendental _).2 n)⟩
  have := g.cardinalMk_le_trdeg
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact_mod_cast this
theorem homogeneous_dehomogenization_transcendence_degree_bounds_5 (F : MvPolynomial κ ℂ) (c₀ : κ) {N : ℕ} (h : F.totalDegree ≤ N) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + N) ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) F = 0) := by
  have q : (∑ i ∈ Finset.range (F.totalDegree + 1), X c₀ ^ (N - i) * homogeneousComponent i F).IsHomogeneous N :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [(Nat.lt_succ_iff.1 (Finset.mem_range.1 u)).trans h] using ((isHomogeneous_X ℂ c₀).pow (N - i)).mul
        (homogeneousComponent_isHomogeneous i F)
  refine ⟨_, (isHomogeneous_X ℂ c₀).mul q, fun x => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  refine imp_congr_right fun u => (eval_homogeneous_division_equivalence q u x).symm.trans ?_
  conv_rhs => rw [← sum_homogeneousComponent F]
  simp [u]

theorem degree_2 : cocycle_vanishing_hypotheses := fun v A κ _ X θ 𝒯 is_toric_image_set sp bound_predicate ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨1 + (Fintype.card κ + 1) * c, fun V cut W w => ?_⟩
  obtain ⟨-, -, -, -, N⟩ := v.n1 A X (theta_specialization θ) (v.proj_second_component A κ X θ 𝒯 M).1
  have matrix_map_subtype : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) V := let ⟨T, a, e⟩ := cut; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((v.unit_shift_lemma A κ X θ).1 V matrix_map_subtype).1
  obtain ⟨K, derivation_vanishes_on_k0, preserves_mem, alg_closed_subfield, global_lift_condition⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := subfield_closure_countable_algebraic_closure_countability_3 (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, algebraic_closure_countable_algebraic_closure_countability_3 _, algebraic_closure_is_alg_closed_algebraic_closure_countability_3 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => global_lift_condition (b m), d⟩
  obtain ⟨-, a3, card_le_two_pow_T⟩ := v.two_pow_le_ack_three A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ M S
  have k_leq_R_bound := (v.p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K preserves_mem
  have weight_div_mul_left : ∀ p ∈ X, p ∈ matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  obtain ⟨p, m, l⟩ := (v.p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 derivation_vanishes_on_k0)
  have slice_by_bool : W ⊆ X := fun x u => (w.1.1.choose_spec.2.le u).1
  have one_point_to_k := slice_by_bool m
  have lw : matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K p = W := by_contra fun n => by
    have lt : W ⊂ matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (k_leq_R_bound p one_point_to_k).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (k_leq_R_bound p one_point_to_k).1 lt
    rw [(a3 K preserves_mem p one_point_to_k).2 W m l, (a3 K preserves_mem p one_point_to_k).2 _ (weight_div_mul_left p one_point_to_k) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p one_point_to_k)
  obtain ⟨r1, r2⟩ := (k_leq_R_bound p one_point_to_k).2 c₀ c0
  rw [lw] at r1 r2
  have excluded_index : ∀ q ∈ X, matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K q = W → θ q c₀ ≠ 0 → ∀ j : Fin (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) W) → κ, AlgebraicIndependent K (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ q ∘ j) →
      ¬ matrix_quadratic_form_bounds.F.level_relation X θ sp {τ ∈ V | ∀ i, θ τ (j i) = matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ q (j i) * θ τ c₀} q := by
    rintro q u rfl c1 j
    exact v.hecke_Hv_satisfies_condition A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ M S K derivation_vanishes_on_k0 preserves_mem V ⟨T, hT, e⟩ q u w c₀ j c1
  have iterate_f_bound := fun W (u : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) (m : p ∈ W) => And.intro (((v.matrix_left_inverse A κ X θ 𝒯 M).2 c₀).1 W u ⟨p, m, c0⟩).1
    ((v.proj_second_component A κ X θ 𝒯 M).2 W c₀ u ⟨p, m, c0⟩)
  obtain ⟨p1, p2⟩ := iterate_f_bound W w.1 m
  obtain ⟨j, hj⟩ := ((v.matrix_right_inverse _ _ p1).1 _).1 p2.le
  have omega_matrix_def := p2.trans_le (v.matrix_right_inverse _ _ p1).2.1
  replace N := (N W w.1).2
  clear p2 a3
  generalize matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) W = d at j hj omega_matrix_def N excluded_index r2
  have R := cross_annihilation_identity (w := d) (c := c) K (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ p) fun j i => by
    obtain ⟨e0, e1, e2⟩ := val_adjugate K (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ p ∘ j)
    generalize (IntermediateField.adjoin K (range (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ p ∘ j))).toSubfield = E at e0 e1 e2
    have al : ∀ k, matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ p k ∈ algebraicClosure E ℂ := fun k => dependent_element_in_algebraic_closure _
      (fun y u => isAlgebraic_algebraMap (⟨y, e1 u⟩ : E)) e2 i _ fun u => d.not_succ_le_self ((r2 _).2 ⟨Fin.cons k j, by rwa [Fin.comp_cons]⟩)
    obtain ⟨n, σ, s1, -, ⟨L, l1, choice_q_H_pi_bound, m_divisible_by_three⟩, s2⟩ := (v.a2 E e0).2.2 κ (θ p) (M.ne p one_point_to_k) fun a b => mem_algebraicClosure_iff.1
      (by rw [← div_div_div_cancel_right₀ c0]; exact div_mem (al b) (al a))
    refine ⟨L, l1, choice_q_H_pi_bound.trans ?_, m_divisible_by_three c₀⟩
    choose q matrix_conjugate _ using fun i => S.p_adic_main_theorem (σ i) (s1 i ζ (e1 alg_closed_subfield)) p one_point_to_k
    have of_symm_c : ∀ i i', matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ (q i)) (θ (q i')) → i = i' := fun i i' u => s2 i i' (main_polynomial_property_under_hypotheses (matrix_conjugate i).2.2 u (matrix_conjugate i').2.2)
    have := h _ (automorphic_torus_weight.box_sum_over_finite_set M.ne cut c₀ j fun i => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ p (j i)) (Finset.univ.image q) (fun x u => ?_) fun x u y u' z => ?_
    · rwa [Finset.card_image_of_injective _ fun i i' u => of_symm_c i i' ⟨1, one_ne_zero, by rw [u, one_smul]⟩, Finset.card_fin] at this
    · obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨c1, t⟩ := theta_ratio_equality (matrix_conjugate i').2.2 c0
      have sc_inv_lam_pow_c : ∀ k, matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (q i') (j k) = matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ p (j k) := fun k => (t (j k)).trans (s1 i' _ (e2 k))
      have lq := (((card_le_two_pow_T _ (s1 i' ζ (e1 alg_closed_subfield))).2 p _ (matrix_conjugate i')).2 K fun y u => s1 i' y (e1 u)).1.trans lw
      have := excluded_index _ (matrix_conjugate i').2.1 lq c1 j (by rwa [show matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (q i') ∘ j = matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ p ∘ j from funext sc_inv_lam_pow_c])
      simp only [sc_inv_lam_pow_c] at this
      exact ⟨⟨w.2.1 (lq.le (weight_div_mul_left _ (matrix_conjugate i').2.1)), fun k => ((congrArg (· * _) (sc_inv_lam_pow_c k).symm).trans (div_mul_cancel₀ _ c1)).symm⟩, this⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u'
      rw [of_symm_c i i' z]
  rw [← r1] at R
  choose F f_i_nonzero f1 f2 using bounded_homogeneous_vanishing v.matrix_right_inverse p1 hj R
  choose Q q_bracket_bound pm_identity using fun k => homogeneous_dehomogenization_transcendence_degree_bounds_5 (rename (Fin.cons k j : Fin (d + 1) → κ) (F k)) c₀ ((totalDegree_rename_le _ _).trans
    ((f1 k).trans (Nat.mul_le_mul_right c (Nat.succ_le_succ omega_matrix_def))))
  refine ⟨_, ⟨range Q, forall_mem_range.2 q_bracket_bound, rfl⟩, ⟨w.1, fun x u => ⟨slice_by_bool u, forall_mem_range.2 fun k => (pm_identity k _).2 fun z =>
    f2 k _ ⟨x, ⟨u, z⟩, rfl⟩⟩⟩, fun W' u t => by_contra fun n => ?_⟩
  obtain ⟨two_pow_le_ack_three, pow_four_le_two_pow⟩ := iterate_f_bound W' u.1 (t m)
  refine (N W' u.1 ⟨t, n⟩).not_ge (pow_four_le_two_pow.trans_le (rank_bounded_by_card v.matrix_right_inverse two_pow_le_ack_three (j := j) (fun R z => hj R fun _ ⟨x, y, e⟩ => z _ ⟨x, ⟨t y.1, y.2⟩, e⟩)
    fun k z => f_i_nonzero k (z _ ?_)))
  rintro _ ⟨x, y, rfl⟩
  exact (pm_identity k _).1 ((u.2 y.1).2 _ ⟨k, rfl⟩) y.2
end almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate
