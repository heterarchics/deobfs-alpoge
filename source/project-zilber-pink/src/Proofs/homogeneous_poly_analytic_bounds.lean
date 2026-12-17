import Proofs.homogeneous_ideal_approximation
import Proofs.nonsingular_jacobian_condition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.polynomial_function_degree_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation Matrix Complex Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds ex)

theorem homogeneous_poly_eval_bound_galois_valuation_analytic_structure {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (x : κ → ℂ) :
    ‖eval x P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖x‖ ^ j := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m e => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support e, ← Finsupp.degree_apply, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _)
theorem homogeneous_poly_deriv_at_zero {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {j : ℕ} {f : ℂ → κ → ℂ} {t : ℂ}
    (h : ∀ s : ℂ, eval (s • f 0) P = eval (f 0) P * s ^ j) (d : HasDerivAt f (t • f 0) 0) :
    HasDerivAt (fun s => eval (f s) P) (j * t * eval (f 0) P) 0 := by
  have a := (AnalyticOnNhd.eval_mvPolynomial P (f 0) trivial).differentiableAt.hasFDerivAt
  have b := a.comp_hasDerivAt_of_eq 1 ((hasDerivAt_id (1 : ℂ)).smul_const (f 0)) (one_smul _ _).symm
  have c := b.unique (((hasDerivAt_pow j 1).const_mul _).congr_of_eventuallyEq (.of_forall h))
  refine (a.comp_hasDerivAt 0 d).congr_deriv ?_
  rw [one_smul] at c
  rw [map_smul, c, one_pow, smul_eq_mul]; ring

theorem opaque_decomposition_existence (ch : almost_complex_lattice_automorphic.N.arc_relation_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (monomial_to_poly : group_action_analytic_solution.m_property) (s : algebra_closure_property) (embed_to_r_vector : approximation_property_statement) (block_embed : assignment_family) (extract_witness_from_existential_bounded_field_degree_framework : vanishing_implies_zero_property) (matrix_map_subtype : covering_condition_graded_module_integrality) (commutator_x : smoothness_elimination_density.m_def_5)
    (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (eval_at_o : main_approximation_statement_approximation_hypotheses_valuation_definitions) : base_property_from_nonvanishing_cover_approximation_hypotheses_valuation_definitions := fun D M w r η T₀ M0 block_matrix_type ⟨_, w_is_grade_zero, triple_y_one_one_y_inv⟩ hb hc => by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨u, rfl⟩ : ∃ u : Fin r → vec_2 D.n ℝ → ℂ, η = fun y i => u i y := ⟨fun i y => η y i, rfl⟩
  have u1 : ∀ i, D.symplectic_change_of_basis M w (u i) := fun i => (congrArg (D.symplectic_change_of_basis M · (u i)) (mul_one w)).mp ((triple_y_one_one_y_inv 1 _).2
    ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X (f := fun i => u i y) i).symm⟩)
  have ne : ∀ y ∈ D.X, (fun i => u i y) ≠ 0 := fun y m z => (hc y m).elim fun i a => a.2 (congrFun z i)
  beta_reduce at triple_y_one_one_y_inv
  have par : ∀ {v : Fin r → ℂ} {t}, ∀ y ∈ D.X, (∀ i, v i * t = u i y) → t ≠ 0 ∧ (fun i => u i y) = t • v := fun y m h =>
    ⟨fun z => ne y m (funext fun i => (h i).symm.trans (mul_eq_zero_of_right _ z)),
      funext fun i => (h i).symm.trans (mul_comm _ _)⟩
  have hs : ∀ {P : MvPolynomial (Fin r) ℂ} {j} (t : ℂ) v, P.IsHomogeneous j → eval (t • v) P = eval v P * t ^ j :=
    fun {P _} t v h => (congrArg (eval · P) (funext fun i => mul_comm _ _)).trans (aeval_scaled_homogeneous_graded_module_integrality v t h)
  have idempotent_commutes_with_ad : ∀ a : D.cone_data_approximation_admissibility, ∃ Θ, a.Ext M (fun y i => u i y) (T₀.image ({·})) Θ ∧ ∀ x ∈ a.K, ∀ z, (∀ j, 0 ≤ (z j).im) → ∃ y,
      D.structure_morphism_data (a.cone_vector z) x y ∧ ∀ i, Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) i * D.twisted_determinant (D.e2 (a.cone_vector z)) x ^ w = u i y :=
    fun a => by
      obtain ⟨η, eta_pos, O, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, T⟩ := block_embed D M a _ M0 a.annihilator_is_zero.1 a.annihilator_is_zero.2
      choose Θ t1 t2 sum_bounded_by_next_growth using fun i => T _ _ (u1 i)
      have block_extract_lower_right := Set.prod_mono (sub_2 (m := a.m) M0 eta_pos) one_le_two_pow_nat
      refine ⟨fun p i => Θ i p, ⟨fun p m => analyticAt_pi_iff.2 fun i => t1 i p (block_extract_lower_right m), fun p m T t z => ?_, η, eta_pos,
        fun x m => ((((ch D).1 _ top_divides_y0.1).1 x (a.annihilator_is_zero.2 m)).eventually (one_le_I_one.mem_nhds (one_le_two_pow_nat ⟨x, m, rfl⟩)) |>.and
          self_mem_nhdsWithin).mono fun x b z y p q => ⟨_, par y q.1 fun i => t2 i x b.2 b.1 z y p q⟩⟩, fun x m z p =>
        have p := fun j => (neg_lt_zero.2 eta_pos).trans_le (p j)
        (positive_definite_preserved_by x (a.annihilator_is_zero.2 m) (one_le_two_pow_nat ⟨x, m, rfl⟩) z p).imp fun y q => ⟨q, fun i => t2 i x (a.annihilator_is_zero.2 m) (one_le_two_pow_nat ⟨x, m, rfl⟩) z y p q⟩⟩
      obtain ⟨i, b, rfl⟩ := Finset.mem_image.1 t
      exact (Finset.prod_singleton _ _).trans (sum_bounded_by_next_growth i (extract_witness_from_existential_bounded_field_degree_framework D _ _ w_is_grade_zero (hb i b)) p (block_extract_lower_right m) z)
  refine ⟨fun i => (u1 i).1, ⟨_, w_is_grade_zero, triple_y_one_one_y_inv⟩, ⟨ne, fun y m => (hc y m).elim fun i a => ⟨_, Finset.mem_image_of_mem _ a.1,
    (Finset.prod_singleton _ _).trans_ne a.2⟩, fun z _ ⟨_, a, b⟩ h => ?_⟩, fun y m y' m' => ⟨fun ⟨t, t0, p⟩ => by_contra fun n => ?_, ?_⟩, fun y ⟨a, b, _⟩ t h i => ?_,
    fun a => (idempotent_commutes_with_ad a).imp fun _ h => h.1, (matrix_map_subtype D M M0 block_matrix_type).imp fun 𝒞 h => ⟨h.1, h.2.1, fun a m => (idempotent_commutes_with_ad a).imp fun Θ b =>
      ⟨b.1, ?_⟩⟩⟩
  · obtain ⟨i, i_two_ge_one, rfl⟩ := Finset.mem_image.1 a
    rw [Finset.prod_singleton, ← norm_pos_iff] at b
    obtain ⟨C, hC⟩ := hb i i_two_ge_one
    have dl : ∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖fun i => u i y‖ ^ k := fun k f a =>
      let ⟨_, p, q⟩ := (triple_y_one_one_y_inv k f).1 a; ⟨_, fun y m => q y m ▸ homogeneous_poly_eval_bound_galois_valuation_analytic_structure p _⟩
    have z0 := b.trans_le (norm_le_pi_norm z i)
    have ε0 : 0 < ‖z i‖ / 2 / ‖z‖ := by positivity
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (pr D M w r _ _ (fun _ => i) M0 block_matrix_type u1 (commutator_x D).1.choose_spec).2.2
      ((√C + 1) / (‖z i‖ / 2 / ‖z‖)) w_is_grade_zero dl
    refine ((eval_at_o D M w _ _ M0 block_matrix_type w_is_grade_zero ⟨u1, dl⟩).2.2 (Pi.single i 1) z _ K matrix_right_inverse matrix_left_inverse (fun x m => ?_) h (by
      rw [div_mul_cancel₀ _ z0.ne', single_one_dotProduct]; exact half_lt_self b)).imp fun x a => ⟨matrix_right_inverse a.1, a.2⟩
    have l := (div_le_iff₀' ε0).1 (unit_shift_lemma x m)
    have l' := Real.sqrt_le_sqrt (hC x m.1)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at l'
    rw [single_one_dotProduct]
    exact (lt_of_mul_lt_mul_right ((l'.trans_lt (lt_add_one _)).trans_le (l.trans_eq (mul_assoc _ _ _).symm)) (Real.sqrt_nonneg _)).le
  · obtain ⟨𝓜, o⟩ := (s D).1
    have key : ∀ y ∈ D.X, ∀ y' ∈ D.X, (∀ γ ∈ D.tag_of M, multiplicative_action_instance γ y' ≠ y) → ∃ E : ℕ → vec_2 D.n ℝ → ℂ,
        (∀ᶠ k in atTop, D.symplectic_change_of_basis M k (E k)) ∧ Tendsto (fun k => ‖E k y‖ * inner_product_of_Z_up D y ^ k) atTop (𝓝 1) ∧
          Tendsto (fun k => ‖E k y'‖ ^ 2 * (inner_product_of_Z_up D y' * inner_product_of_Z_up D y) ^ k) atTop (𝓝 0) := fun y m y' m' n => by
      obtain ⟨g, O, a, b, T⟩ := embed_to_r_vector D M M0 block_matrix_type y m
      obtain ⟨E, e1, e2, g_inverse_lipschitz⟩ := T 1 ((o 1).1 (one_mem _))
      exact ⟨E, e1.mono fun _ h => h.1, by simpa [b] using (e2.tendsto_at (mem_of_mem_nhdsWithin m a)).norm, g_inverse_lipschitz y' m' n⟩
    obtain ⟨E, e1, e2, g_inverse_lipschitz⟩ := key y m y' m' fun γ a b => n ⟨γ⁻¹, inv_mem a, by rw [← b, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]⟩
    obtain ⟨E', d1, d2, d3⟩ := key y' m' y m fun γ a b => n ⟨γ, a, b.symm⟩
    obtain ⟨j, ⟨a, b⟩, l⟩ := (summand_weight ((e1.and d1).and ((g_inverse_lipschitz.mul d3).eventually_lt ((e2.mul d2).pow 2) (by simp))) w_is_grade_zero).exists
    obtain ⟨P, a1, a2⟩ := (triple_y_one_one_y_inv j _).1 a
    obtain ⟨Q, bound_iterated, k_leq_R_bound⟩ := (triple_y_one_one_y_inv j _).1 b
    rw [a2 y m, a2 y' m', k_leq_R_bound y m, k_leq_R_bound y' m', show (fun i => u i y') = _ from p, hs _ _ a1, hs _ _ bound_iterated, norm_mul,
      norm_mul] at l
    exact l.ne (by ring)
  · rintro ⟨γ, a, rfl⟩
    exact ⟨_, par _ m' fun i => (mul_comm _ _).trans ((u1 i).2 γ a y m).symm⟩
  · obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have n : ∀ᶠ t in 𝓝 0, y t ∈ D.X := mem_of_superset (ball_mem_nhds 0 one_pos) b
    have m := n.self_of_nhds
    obtain ⟨v, d⟩ : ∃ v, HasDerivAt (fun t => c.cd (y t)) v 0 := ⟨_, ((l.toContinuousLinearMap.differentiableAt.comp 0
      (differentiableAt_pi.2 fun i => (a i).differentiableAt (ball_mem_nhds 0 one_pos))).congr_of_eventuallyEq (n.mono
        fun t m => (LinearMap.congr_fun hl _).symm.trans (congrArg l (c.bij.2 _ m).2.2))).hasDerivAt⟩
    have analytic := fun i => (((monomial_to_poly D c).choose_spec.2.2.2 _).1 (u1 i).1.1 _ (c.bij.2 _ m).1).differentiableAt
    have indicator_vec : ∀ {f : vec_2 D.n ℝ → ℂ}, DifferentiableAt ℂ (fun v => f (c.pt v)) (c.cd (y 0)) →
        HasDerivAt (fun t => f (y t)) (fderiv ℂ (fun v => f (c.pt v)) (c.cd (y 0)) v) 0 := fun {f} a =>
      (HasFDerivAt.comp_hasDerivAt (f := fun t => c.cd (y t)) 0 a.hasFDerivAt d).congr_of_eventuallyEq
        (n.mono fun t m => congrArg f (c.bij.2 _ m).2.1.symm)
    obtain ⟨j, E, e1, e2⟩ := (summand_weight (derivation_orbit_set monomial_to_poly s embed_to_r_vector c M0 block_matrix_type m) w_is_grade_zero).exists
    obtain rfl := (e2 (-(j * t)) v fun i => by
      obtain ⟨P, p1, p2⟩ := (triple_y_one_one_y_inv j _).1 (e1 i).1
      rw [(indicator_vec (((monomial_to_poly D c).choose_spec.2.2.2 _).1 (e1 i).1.1.1 _ (c.bij.2 _ m).1).differentiableAt).unique
        ((homogeneous_poly_deriv_at_zero (f := fun t i => u i (y t)) (fun s => hs s _ p1) (hasDerivAt_pi.2 fun i => (indicator_vec (analytic i)).congr_deriv
          ((indicator_vec (analytic i)).deriv.symm.trans (h i)))).congr_of_eventuallyEq (n.mono fun t m => p2 _ m)), neg_mul]
      exact neg_add_eq_zero.2 (congrArg (j * t * ·) ((congrArg (E i) (c.bij.2 _ m).2.1).trans (p2 _ m)))).2
    exact (hasDerivAt_pi.1 ((c.B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
      (f₁ := fun t => D.co D.y₀ (y t)) (n.mono fun t m => (c.bij.2 _ m).2.2.symm)) i).deriv.trans (by simp)
  · rintro ⟨q, _⟩ ⟨q_bracket_bound, x, x1, rfl⟩ z
    obtain ⟨j, f, ring_int_embedding, f1, ε, ε0, lo⟩ := h.2.2 a m
    obtain ⟨P, p1, p2⟩ := (triple_y_one_one_y_inv j _).1 (power_of_bounded_function_q_submodule_and_formal_series s f1 _)
    have := ContinuousWithinAt.closure_le (s := Set.univ.pi fun _ => closedBall 0 1 ∩ {0}ᶜ) (x := q)
      (f := fun _ => ε ^ w) (g := fun q => ‖eval (Θ (q, D.co D.y₀ x)) P‖) (mem_closure_pi.2 fun i _ => by
        obtain o | o := eq_or_ne (q i) 0
        · exact closure_mono (Set.inter_subset_inter_left _ ball_subset_closedBall) (isOpen_ball.inter_closure
            ⟨o ▸ mem_ball_self one_pos, dense_compl_singleton 0 _⟩)
        · exact subset_closure ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 q_bracket_bound)), o⟩)
      continuousWithinAt_const ((MvPolynomial.continuous_eval P).continuousAt.comp (f := fun q => Θ (q, _)) ((b.1.1 _ ⟨q_bracket_bound, x, x1,
        rfl⟩).continuousAt.comp (f := fun q => (q, D.co D.y₀ x)) (by fun_prop))).norm.continuousWithinAt fun q o => by
      have z : ∀ i, 0 ≤ (-I * (M / Real.pi : ℝ) * log (q i)).im := fun i => by
        simp only [neg_mul, mul_assoc, neg_im, I_mul_im, re_ofReal_mul, log_re, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (o i trivial).1))
      obtain ⟨y, one_le_y_x, y2⟩ := b.2 x x1 _ z
      rw [show (fun i => ex (-I * (M / Real.pi : ℝ) * log (q i) / (2 * M))) = q from funext fun i => by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
        have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine (congrArg exp ?_).trans (exp_log (o i trivial).2)
        push_cast
        field_simp
        rw [I_sq]
        ring] at y2
      obtain ⟨t0, t1⟩ := par y one_le_y_x.1 y2
      have := pow_le_pow_left₀ (by positivity) (lo x x1 _ y z one_le_y_x) w
      rw [← norm_pow (f y), show f y ^ _ = _ from p2 y one_le_y_x.1, t1, hs _ _ p1, mul_pow, pow_right_comm, norm_mul, norm_pow,
        ← norm_pow _ w] at this
      exact le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 t0) j)
    rw [z, ← zero_smul ℂ (0 : Fin r → ℂ), hs _ _ p1, zero_pow ring_int_embedding.ne', mul_zero, norm_zero] at this
    exact this.not_gt (pow_pos ε0 _)

end fast_growing_bounds_algebraic.irreducible_triple_structure.polynomial_function_degree_bounds
