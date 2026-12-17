import Proofs.theta_abelian_heights
import Proofs.eval_embedding_transfer
import Proofs.integral_closure_analytic
import Proofs.slice_differentiable_analytic
set_option autoImplicit false

open MvPolynomial
namespace theta_abelian_variety_heights.P.embedding_proportional_analytic_transfer
variable {g n : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {ϑ : (Fin g → ℂ) → I → ℂ} {threshold_val : (Fin g → ℂ) → I' → ℂ}
theorem and_of_pred (h : Differentiable ℂ ϑ) : AnalyticOnNhd ℂ ϑ Set.univ := ring_automorphism_lifting.K.analytic_on_nhd_of_slice_diff isOpen_univ h.continuous.continuousOn fun u _ t => span_single h u t
theorem computable_pair_computable_function_closure_5_2 {Λ Λ' : AddSubgroup (Fin g → ℂ)} {f : (Fin g → ℂ) → Fin n → ℂ} (lattice_span : group_action_lifting.T.lattice_relation_data Λ) (le : Λ ≤ Λ') (joint_vanishing_ideal : group_action_lifting.T.T_analytic_structure (RingHom.id ℂ) Λ' f)
    {H H' : Matrix (Fin g) (Fin g) ℂ} (t : group_action_lifting.T.theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (t' : group_action_lifting.T.theta_function_transformation_theta_function_analytic_lattice Λ H' threshold_val) (n0 : ∀ z, ϑ z ≠ 0) (h_nonzero_cond : ∀ z, threshold_val z ≠ 0) {p : I → ℂ} {p' : I' → ℂ}
    (p0 : p ≠ 0) (h_nonvanishing_13 : p' ≠ 0) (h : ∀ m : MvPolynomial (I ⊕ I') ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • ϑ z) (s' • threshold_val z)) m = 0) → eval (Sum.elim p p') m = 0) :
    ∃ z, (∃ c : ℂ, p = c • ϑ z) ∧ ∃ c : ℂ, p' = c • threshold_val z := by
  obtain ⟨K, large_bound_formula, hK⟩ := compact_set_of_matrices lattice_span.2
  have q : ∀ w, ∀ l ∈ Λ, ∃ c : ℂ, f (w + l) = c • f w := fun w l m => (joint_vanishing_ideal.inj _ _).2 (by rw [add_sub_cancel_left]; exact le m)
  have co : ring_automorphism_lifting.K.multi_cone_structure (ι := fun _ : Unit => Fin n) Set.univ fun _ => f := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => and_of_pred joint_vanishing_ideal.diff, fun u _ _ => joint_vanishing_ideal.ne u, ⟨K, large_bound_formula, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l, term_mul, rfl⟩ := hK u
      exact ⟨w, m, fun _ => q w l term_mul⟩
    · obtain ⟨c, r⟩ := r ()
      exact joint_vanishing_ideal.injective_linear_preserves_rank u v c r
  obtain ⟨S, hS⟩ := ring_automorphism_lifting.K.multi_cone_structure.finite_polynomial_characterization_with_compactness (ι := fun _ : Bool => I ⊕ I') (f := fun b z => negation_equiv (ϑ z) (threshold_val z) b) co (fun b => and_of_pred (differentiable_of_pairwise_combination t.diff t'.diff b))
    (fun u _ => select_component_nonzero (n0 u) (h_nonzero_cond u)) ⟨K, large_bound_formula, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l, term_mul, rfl⟩ := hK u
      obtain ⟨χ, -, a⟩ := t.affine_transform l term_mul
      obtain ⟨χ', -, a'⟩ := t'.affine_transform l term_mul
      exact ⟨w, m, select_component_proportional_iff.2 ⟨⟨_, a w⟩, _, a' w⟩, fun _ => q w l term_mul⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (negation_equiv p p') (select_component_nonzero p0 h_nonvanishing_13)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (negation_equiv (ϑ z) (threshold_val z)) (select_component_nonzero (n0 z) (h_nonzero_cond z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, select_component_proportional_iff.1 hz⟩
end theta_abelian_variety_heights.P.embedding_proportional_analytic_transfer

open theta_abelian_variety_heights.P.embedding_proportional_analytic_transfer in
theorem theta_abelian_variety_heights.P.independence_transfer : theta_abelian_variety_heights.direct_sum_submodule_correspondence := by
  intro g G _ e Λ u B I I' _ _ H H' ϑ y y' t n0 v all cross_term_matrix η eta_pos η' h_cross_term
  obtain ⟨threshold_val, t', h_nonzero_cond, v'⟩ := cross_term_matrix.ex
  obtain ⟨n, Λ', f, le, joint_vanishing_ideal⟩ := B.proj_comp_distrib
  have w : ∀ a (d d' : theta_abelian_variety_heights.Q), ∃ z, ∃ s s' : ℂ, (fun i => e (Sum.elim (d • y a) (d' • y' a) i)) = Sum.elim (s • ϑ z) (s' • threshold_val z) := fun a d d' => by
    obtain ⟨z, m⟩ := B.mvpoly_eq_sum_monomials_from_support a
    obtain ⟨c, p⟩ := v z a m
    obtain ⟨c', p'⟩ := v' z a m
    exact ⟨z, lift e (n0 z) (h_nonzero_cond z) p p' d d'⟩
  constructor
  · intro h
    obtain ⟨z, ⟨c, p⟩, c', p'⟩ := computable_pair_computable_function_closure_5_2 B.lattice_span le joint_vanishing_ideal t t' n0 h_nonzero_cond (nz e eta_pos) (nz e h_cross_term) fun m hm => by
      obtain ⟨S, s1, s2⟩ := ring_automorphism_lifting.K.finite_witness_for_vanishing_under_embedding e m
      refine s1 _ fun P hP => eval2_vanishing_specialized e (h P fun a _ d d' _ _ => s2 _ ?_ P hP)
      obtain ⟨z, s, s', q⟩ := w a d d'
      rw [q]
      exact hm z s s'
    obtain ⟨a, m⟩ := all z _ η (theta_abelian_variety_heights.P.embedding_proportional_analytic_transfer.inv_2 (nz e eta_pos) p)
    obtain ⟨d, q⟩ := v z a m
    obtain ⟨d', q'⟩ := v' z a m
    exact ⟨a, G_base_constant e eta_pos p q, G_base_constant e h_cross_term p' q'⟩
  · rintro ⟨a, ⟨d, -, rfl⟩, d', -, rfl⟩ P hP
    obtain ⟨z, s, s', q⟩ := w a d d'
    refine (ev e _ P).1 ?_
    rw [q]
    refine congrFun (Continuous.ext_on (theta_abelian_variety_heights.P.embedding_proportional_analytic_transfer.generic_fiber B.lattice_span.2) (matrix_content e t.diff.continuous t'.diff.continuous s s' P) (continuous_const (y := (0 : ℂ))) ?_) z
    rintro x ⟨r, poly_f, m⟩
    obtain ⟨b, lower_half_digit⟩ := B.tor x r poly_f m
    have nb : r • b = 0 := B.ker.2 _ (by simpa using u.sub_mem (u.nsmul_mem lower_half_digit r) ((B.ker.1 _).2 m))
    obtain ⟨c, p⟩ := v x b lower_half_digit
    obtain ⟨c', p'⟩ := v' x b lower_half_digit
    show eval₂ e (Sum.elim (s • ϑ x) (s' • threshold_val x)) P = 0
    rw [p, p', smul_smul, smul_smul]
    exact successor_via e (fun c c' => hP b r c c' poly_f nb) _ _
