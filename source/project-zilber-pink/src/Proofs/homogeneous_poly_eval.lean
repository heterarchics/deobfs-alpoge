import Proofs.vanishing_bound_witnesses
import Proofs.rapid_growth_sequences
import Proofs.determinant_eval_invariance

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic gl_scaling_invariance Matrix MvPolynomial almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q almost_complex_lattice_automorphic.smoothness_elimination_density.T almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar paired_relation_structure)

theorem homogeneous_poly_linear_indep {Y : Type} (X : Set Y) {r : ℕ} (θ : Y → Fin r → ℂ) (w : ℕ) : ∃ (r' : ℕ) (μ : Fin r' → Fin r →₀ ℕ), (∀ i, (μ i).degree = w) ∧
    LinearIndependent ℂ (fun i (y : X) => eval (θ y) (monomial (μ i) (1 : ℂ))) ∧ ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous w →
      ∃ x : Fin r' → ℂ, ∀ y ∈ X, eval (θ y) P = x ⬝ᵥ fun i => eval (θ y) (monomial (μ i) 1) := by
  haveI : Finite {μ : Fin r →₀ ℕ // μ.degree = w} := ((Finsupp.finite_of_degree_le w).subset fun _ (h : _ = w) => h.le).to_subtype
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℂ fun (μ : {μ : Fin r →₀ ℕ // μ.degree = w}) (y : X) =>
    eval (θ y) (monomial μ.1 (1 : ℂ))
  haveI := Finite.of_injective a ia
  obtain ⟨r', ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨r', fun i => (a (e.symm i)).1, fun i => (a _).2, li.comp _ e.symm.injective, fun P h => ?_⟩
  rw [← e.symm.surjective.range_comp] at sp
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (sum_mem fun μ (m : μ ∈ P.support) =>
    Submodule.smul_mem _ (P.coeff μ) (x := fun y : X => eval (θ y) (monomial μ (1 : ℂ)))
      (Submodule.subset_span ⟨⟨μ, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)⟩, rfl⟩)))
  refine ⟨x, fun y m => ?_⟩
  have := congrFun hx ⟨y, m⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
  refine Eq.trans ?_ this.symm
  rw [eval_eq]
  exact Finset.sum_congr rfl fun μ _ => by rw [eval_monomial, one_mul, Finsupp.prod]
theorem homogeneous_eval_property {Y κ : Type} {X : Set Y} {k : ℕ} {b : Y → κ → ℂ} {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous k) :
    W.Int X Set.univ k (fun y => eval (b y) Q) b := by
  refine ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
    fun x _ => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  exacts [by simpa using q.neg, by simpa using isHomogeneous_one _ _, by simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]

theorem epsilon_M (commutator_x : smoothness_elimination_density.m_def_5) (S : zeta_measure_structure) : prop_step_bound_20_to_9 S := by
  rintro D n R R' f_preserves_bound sz ⟨minimum_exponential_sum_implies_zero_derivative, k, span_of_algebra_map_image, wt⟩ ⟨c₁, l1, real_span_lie⟩ ⟨c, lc, r, z, coefficient_true_branch, property_embedding_monotone_in_R⟩ lR hp
  have kl := det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound sz
  have bad_reduction_condition : R ≤ R' := (base_three_property_automorphism_valuation_transfer le_rfl).trans lR
  have house_bound_5 : growth_param_conditions R' := f_preserves_bound.trans bad_reduction_condition
  refine ⟨c, base_three_property_automorphism_valuation_transfer (lc.trans bad_reduction_condition), r, z, coefficient_true_branch, fun w em => ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (determinant_nat_abs D + 5) ^ c + k + (S.C D).r 3 + 3 := ⟨_, rfl⟩
  have delta_le_a : Δ ≤ A 11 R := hΔ.trans_le (gl_scaling_invariance.ad f_preserves_bound (gl_scaling_invariance.ad f_preserves_bound (gl_scaling_invariance.ad f_preserves_bound (nat_poly_bound_growth_bound_predicates f_preserves_bound (gl_scaling_invariance.ad f_preserves_bound kl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) (base_three_property_automorphism_valuation_transfer lc)) (base_three_property_automorphism_valuation_transfer span_of_algebra_map_image)) (base_three_property_automorphism_valuation_transfer minimum_exponential_sum_implies_zero_derivative)) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))
  obtain ⟨Ξ, s1, s2⟩ := property_embedding_monotone_in_R ((Δ + 2) ^ c₁)
  have log_card_bound : (determinant_nat_abs D + (Δ + 2) ^ c₁ + 5) ^ c ≤ A 20 R := up (nat_poly_bound_growth_bound_predicates f_preserves_bound (gl_scaling_invariance.ad f_preserves_bound (gl_scaling_invariance.ad f_preserves_bound (up kl) (nat_poly_bound_growth_bound_predicates f_preserves_bound (gl_scaling_invariance.ad f_preserves_bound delta_le_a (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) (base_three_property_automorphism_valuation_transfer l1)))
    (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) (base_three_property_automorphism_valuation_transfer lc))
  obtain ⟨-, -, -, w_is_grade_zero, lw⟩ := em.pos
  obtain ⟨r', μ, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := homogeneous_poly_linear_indep D.X ((S.C D).θ 3) w
  have galois_division_valuation : ∀ i, (monomial (μ i) (1 : ℂ)).IsHomogeneous w := fun i => isHomogeneous_monomial _ (m1 i)
  have transfer_integral_closure : ∀ i, D.symplectic_change_of_basis 3 (k * w) fun y => eval ((S.C D).θ 3 y) (monomial (μ i) 1) := fun i => (wt.2 _ _).2 ⟨_, galois_division_valuation i, fun _ _ => rfl⟩
  have germ_valuation_axioms : (R' : ℝ) ≤ (w * R' : ℕ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left _ w_is_grade_zero)
  obtain ⟨d, ρ, d0, hz, t⟩ := real_span_lie D _ 3 w (z D 3) Δ le_rfl (by omega) (transfer_monotone em (by omega)) k w _ _ r' ((S.C D).θ 3) (z D 3)
    (fun y i => eval ((S.C D).θ 3 y) (monomial (μ i) 1)) Ξ (w * R' : ℕ) (Nat.cast_nonneg _) wt.1 w_is_grade_zero (by omega) s1 (transcendence_flatness_framework.P.componentwise_preserves_property wt) em.theta_specialization double_poly_map
    (fun f => (wt.2 _ _).trans ⟨fun ⟨P, a, b⟩ => (ad_J_is_idempotent_cubed P a).imp fun _ e y m => (b y m).trans (e y m), fun ⟨x, e⟩ =>
      ⟨∑ i, C (x i) * monomial (μ i) 1, IsHomogeneous.sum _ _ _ fun i _ => (galois_division_valuation i).C_mul _, fun y m => by
        rw [e y m, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]⟩⟩)
    (fun i => ⟨homogeneous_eval_property (galois_division_valuation i), em.int 3 k _ three_pos (mul_comm k w ▸ transfer_integral_closure i)⟩) (existence_of_indexing_transfer_approximation commutator_x em) (fun _ => implies_nonvanishing_schwarz_lemma_monotonicity em) fun y m => by
      obtain ⟨n0, s, s0, p⟩ := hp y (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.approximation_level_monotone (s2 y m).1 log_card_bound)
      refine ⟨monotone_in_bound_schwarz_lemma_monotonicity_3 ⟨n0, s, s0, p⟩ germ_valuation_axioms, monotone_in_bound_schwarz_lemma_monotonicity_3 (s2 y m).2 ((Nat.cast_le.2 (log_card_bound.trans lR)).trans germ_valuation_axioms), fun o => ?_, s ^ w, pow_ne_zero _ s0,
        fun i => ?_⟩
      · obtain ⟨i, n1⟩ := Function.ne_iff.1 n0
        obtain ⟨x, e⟩ := ad_J_is_idempotent_cubed (X i ^ w) (isHomogeneous_X_pow i w)
        exact pow_ne_zero w n1 (by simpa using (e y (s1.1 m)).trans ((congrArg _ o).trans (dotProduct_zero x)))
      · rw [← homogeneous_eval_scalar_mul (galois_division_valuation i), eval_monomial, one_mul, Finsupp.prod]
        refine W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.height_prod_le _ _ _ fun j _ => W.matrix_determinant_and_nullspace.pow (p j) (μ i j)) (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, ← m1 i, Finsupp.degree_apply]
  have product_triple_homomorphism : ρ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n1⟩ := Function.ne_iff.1 (implies_nonvanishing_schwarz_lemma_monotonicity em matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
    have := (le_pointwise_from_family (t.2 i) matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).2 (.refl ℂ)
    rw [zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin ((S.C D).r 3) → ℂ) = 0 from rfl, norm_zero, zero_pow w_is_grade_zero.ne', mul_zero] at this
    exact mul_ne_zero d0 (pow_ne_zero _ n1) (norm_le_zero_iff.1 this)
  obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ρ⁻¹ ^ w) wt.1
  have t2 := bound_with_complex_scalar_family t (σ := fun _ => ρ⁻¹) (τ := fun _ => τ) fun _ => e.symm
  simp only [inv_smul_smul₀ product_triple_homomorphism] at t2
  have choice_q_H_pi_bound : Δ ≤ R' := (up delta_le_a).trans lR
  have m_divisible_by_three : ((Δ : ℝ) + (w * R' : ℕ) + 2) ^ c₁ ≤ (A 9 R' : ℕ) := by
    exact_mod_cast up (k := 9) (nat_poly_bound_growth_bound_predicates house_bound_5 (gl_scaling_invariance.ad house_bound_5 (gl_scaling_invariance.ad house_bound_5 (base_three_property_automorphism_valuation_transfer choice_q_H_pi_bound) (filter_mul_step (j := 0) house_bound_5 (show w ≤ R' by omega) le_rfl)) (ring_hom_agreement_on_vanishing_elements house_bound_5 (by decide)))
      (base_three_property_automorphism_valuation_transfer (l1.trans bad_reduction_condition)))
  exact ⟨τ, d, k, base_three_property_automorphism_valuation_transfer (span_of_algebra_map_image.trans bad_reduction_condition), ne_zero_pow wt.1.ne' (e.trans_ne (pow_ne_zero _ (inv_ne_zero product_triple_homomorphism))), d0, W.matrix_determinant_and_nullspace.mono hz m_divisible_by_three, wt.1,
    bound_monotone_in_B_transfer_approximation ⟨t2.2, t2.1⟩ m_divisible_by_three⟩

end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
