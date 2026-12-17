import Proofs.finite_index_valuation
import Proofs.complex_diff_composition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index matrix_inverse_data shift_le_out submodule_extension_structure nonvanishing_existence valuation_uniqueness_implies_alpha_existence)
open Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {T T' : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {m' : T'.main_structure_graded_algebra_evaluation_complex} {M r p : ℕ} {Δ : Subgroup T.G} {x : T.X} {y : T'.X} {t : ℂˣ}
  {V : ValuationSubring ℂ}

theorem pr_scalar_invariance (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem sub_fin_succ (inverse_determinant_scalar : germ_bijection_existence) (C : D.galois_descent_data_approximation_admissibility) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) : ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex), Is o 1 C M m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := inverse_determinant_scalar D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => M) one_pos fun _ =>
    ⟨⟨1, one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩, M0, block_matrix_type⟩
  ⟨T, o, h 0⟩
theorem cone_measure_le_p (lv : F.theta_abelian_variety_heights) (is : Is o 1 C M m) (g : fast_growing_structure o (power_equivalence_condition D r M) Δ) : m.Γ ≤ Δ := fun a h => (g a).2 (by
  have e : ∀ a ∈ m.Γ, ∃ γ ∈ D.tag_of M, o.mat a = map_int_to_rat γ.1 := fun a h => by simpa using (is.tag_of a).1 h
  obtain ⟨γ, k, e1⟩ := e a h
  obtain ⟨γ', -, e2⟩ := e _ (inv_mem h)
  obtain ⟨d, -, h1, β, h2, h3, h4, -⟩ := (o.inj.2 _).1 ⟨a, rfl⟩
  obtain rfl : β = o.mat a⁻¹ := left_inv_eq_right_inv h3 (by rw [← map_mul, mul_inv_cancel, map_one])
  choose A hA using (((lv D M).1 γ).1 k).2
  refine ⟨⟨0, one_pos, h1, _, h2, h3, h4, fun i j => by simp [e1, e2]⟩, 0, of A, Matrix.ext fun i j => ?_⟩
  simpa [e1, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hA i j))
theorem prime_power_coefficient_property (five_hypotheses_imply_coprime_valuation_property : coprime_valuation_property) {S} (al : matrix_degree_bounded.is_valid_section S) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (is : Is o 1 (S.C D) M m) (hr : r.Prime) :
    group_action_analytic_solution fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, multiplier_structure D D (r ^ j) (o.mat η)) → peirce_condition m v.V Δ := by
  obtain ⟨N, triangular_action_conditions, h⟩ := al D D
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (prime_predicate_of (five_hypotheses_imply_coprime_valuation_property _ _ _ _ o m M0 block_matrix_type is)) (finite_index_pow_mem D.n hr.pos)) (not_dvd triangular_action_conditions)) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a (h p hp c v).2.1 _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem evaluation_property_is (M0 : 0 < M) (is : Is o 1 C M m) (i) : D.smooth_decay_condition fun y => T.ev (o.sec y) (m.z i) := ((o.theta_specialization M 1 _ M0).2
  ⟨1, 1, fun _ => m.z i, fun _ => ⟨m.integer_matrix_one i, fun a γ h e => m.z_in_gamma_invariant i a ((is.tag_of a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩).1.1
variable (L : lifting_condition_integrality_embedding_bounded T T')
theorem lift_to_extended_index (ry : m'.rational_point_def algebraic_closure_Q_in_C y) (submatrix_reindex : m.rational_point_def algebraic_closure_Q_in_C x) (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), m'.rational_point_def algebraic_closure_Q_in_C (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨a, a0⟩ := L.block_to_move_alt y
  obtain ⟨i, i0⟩ := zeta_one_nonzero m x
  have w := L.ev.2 a 1 _ (m.integer_matrix_one i)
  have g : T'.ev y (L.lam a (m.z i)) ≠ 0 := by
    obtain ⟨u, rfl⟩ := h 1
    rw [ev_smul_eq_mul_valuation_integral_closure_galois, one_smul] at i0
    exact w.2 y ▸ mul_ne_zero (pow_ne_zero _ a0) (right_ne_zero_of_mul i0)
  have index_three := Nat.mul_pos L.ev.1 one_pos
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (m.z i) / T'.ev y (L.lam a (m.z i))) index_three
  have s1 : s ∈ algebraic_closure_Q_in_C := mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (e ▸ div_mem (submatrix_reindex i) (proportional_entries_from ry _))).of_pow index_three)
  lift s to ℂˣ using (ne_zero_pow index_three.ne' (e ▸ div_ne_zero i0 g)).isUnit
  obtain ⟨u, rfl⟩ := h s
  refine ⟨s, u, a, fun k => ev_smul_eq_mul_valuation_integral_closure_galois s y k ▸ mul_mem s1 (ry k), mul_right_cancel₀ (right_ne_zero_of_mul (ev_smul_eq_mul_valuation_integral_closure_galois u _ i ▸ i0)) ?_, rfl⟩
  rw [← ev_smul_eq_mul_valuation_integral_closure_galois, ← pow_one (L.s a _), ← w.2, show T'.ev (s • y) _ = _ from w.1 s y, e, div_mul_cancel₀ _ g]
theorem log_ratio_expr (u0 : upper_sub) (G : hypothesis_structure_nonzero_weights m' V p) {I₁ τ} (c : bounded_spectrum_degree m' V y I₁ τ) {a} (e : t.1 = L.s a y) (I : separating_model_data m) {κ : ℂˣ} (hx : t • L.l y = κ • x)
    {W : Submodule ℂ (Fin (T.n + 1) → ℂ)} (hW : ∀ k, (fun b => coeff (.single k 1) (τ (L.lam a (m.z (I b))))) ∈ W) :
    (fun b => T.ev x (m.z (I b))) ∈ W ∧ ∀ (γ : ℂ → T'.X) (β : ℂ → T.X), γ 0 = y → β 0 = x →
      (∀ j f, T'.cyclic_vector_property_cartan_subalgebra_spectral j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) → (∀ i, DifferentiableAt ℂ (fun s => T.ev (β s) (m.z i)) 0) →
      (∀ᶠ s in 𝓝 0, ∃ u : ℂˣ, L.l (γ s) = u • β s) → (fun b => deriv (fun s => T.ev (β s) (m.z (I b))) 0) ∈ W := by
  have k : ∀ γ : ℂ → T'.X, γ 0 = y → (∀ j f, T'.cyclic_vector_property_cartan_subalgebra_spectral j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) →
      (fun b => deriv (fun s => T'.ev (γ s) (L.lam a (m.z (I b)))) 0) ∈ W := fun γ g d => by
    convert W.sum_mem fun k (_ : k ∈ Finset.univ) => W.smul_mem (deriv (fun s => T'.ev (γ s) (m'.z (I₁ k))) 0) (hW k) using 2 with b
    simp only [prime_span_is_prime u0 G c g d (L.lam a _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have w := fun i => L.ev.2 a 1 _ (m.integer_matrix_one i)
  have v : ∀ i, T'.ev y (L.lam a (m.z i)) = κ * T.ev x (m.z i) := fun i => by rw [eval_lam_scalar_eq L e, hx, ev_smul_eq_mul_valuation_integral_closure_galois]
  have d : ∀ j f, T'.cyclic_vector_property_cartan_subalgebra_spectral j f → HasDerivAt (fun s => T'.ev (Units.mk0 _ (Complex.exp_ne_zero s) • y) f) (j * T'.ev y f) 0 := fun j f h => by
    simpa [show ∀ s, T'.ev (s • y) f = _ from (h · y)] using ((Complex.hasDerivAt_exp 0).fun_pow j).mul_const (T'.ev y f)
  have r : (fun b => T.ev x (m.z (I b))) ∈ W := (W.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos L.ev.1 one_pos).ne') κ.ne_zero)).1 (by
    convert k _ (by simp) fun j f h => (d j f h).differentiableAt using 2 with b
    rw [(d _ _ (w _).1).deriv, v, ← mul_assoc]; rfl)
  refine ⟨r, fun γ β g g' d d' ev => ?_⟩
  obtain ⟨i, i0⟩ := zeta_one_nonzero m x
  refine (W.smul_mem_iff (mul_ne_zero κ.ne_zero i0)).1 ?_
  convert W.add_mem (W.smul_mem (T.ev x (m.z i)) (k γ g d)) (W.smul_mem (κ * deriv (fun s => T.ev (β s) (m.z i)) 0 -
    deriv (fun s => T'.ev (γ s) (L.lam a (m.z i))) 0) r) using 1
  funext b
  have := EventuallyEq.deriv_eq (f := fun s => T'.ev (γ s) (L.lam a (m.z i)) * T.ev (β s) (m.z (I b)))
    (f₁ := fun s => T'.ev (γ s) (L.lam a (m.z (I b))) * T.ev (β s) (m.z i)) (ev.mono fun s ⟨u, h⟩ => by simp only [(w _).2, h, ev_smul_eq_mul_valuation_integral_closure_galois]; ring)
  rw [deriv_fun_mul (d _ _ (w _).1) (d' _), deriv_fun_mul (d _ _ (w _).1) (d' _), g, g', v, v] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem conclusion_from_opaque_hypotheses (ch : N.arc_relation_property) (property_N : N.structural_axioms) (galois_span : N.spectral_data_statement) (lv : F.theta_abelian_variety_heights) (tm : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (secondary_main_result_valuation_bound_substitution : subgroup_homomorphism_uniqueness) : main_implication_chain_2_valuation_frobenius_approximation := by
  intro inverse_determinant_scalar implies_prop_c_from transfer_prop_b _ u0 sub inj exists_root_at_places cp coefficient_integrality_and_semilinear_holds main_injectivity_result conclusion_3 M_of extension_transfer_final_result inverse_shift_cancels lie_main_result nat_literal_bound auxiliary_hypotheses_imply_inductive_hypothesis product_property_transfer ext from_valuation_subring_factorization five_hypotheses_imply_coprime_valuation_property S al D c 𝔱 M T o m f_preserves_bound M0 block_matrix_type is
  have := (nat_literal_bound D c 𝔱 f_preserves_bound).2.1.to_subtype
  refine isUnit'_monotone (finite_index_pi (R := fun (U : {U | good_submodule_condition c 𝔱 U}) r _ => finite_span_valuation_bound_valuation_frobenius_approximation (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_) fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_analytic_decomp, φ, z, l⟩ := product_property_transfer D c 𝔱 U f_preserves_bound rk
  obtain ⟨T₁, o₁, m₁, h_sub_fin⟩ := sub_fin_succ inverse_determinant_scalar (S.C D₁) three_pos dvd_rfl
  obtain ⟨ρ⟩ := exists_root_at_places _ _ l.one.1
  obtain ⟨T', m', e, L, can, lp, jet_implies⟩ := from_valuation_subring_factorization _ _ _ _ o m M0 block_matrix_type is _ _ _ _ o₁ m₁ three_pos dvd_rfl h_sub_fin _ z l.p_lifts_to_ring.1
  refine isUnit'_monotone (isUnit'_conj (inverse_shift_cancels _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_sub_fin) (not_dvd three_pos)) fun r _ hr ⟨den, minimum_exponential_sum_implies_zero_derivative⟩ x one_point_to_k submatrix_reindex I => ?_
  have c1 : c = map_to_real_x (φ.map Int.cast) *ᵥ D₁.y₀ + z := map_int_cast_idempotent (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, one_point_to_pair_snd, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.rational_point_def algebraic_closure_Q_in_C y ∧ o₁.pr (e.x y) = D₁.y₀ ∧ t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (lie_main_result _ _ _ _ o₁ m₁ three_pos dvd_rfl h_sub_fin).1 _ (nat_literal_bound _ _ _ l.one.1.1).1
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := lift_to_extended_index L (m' := m') (y := y) (fun i => by rw [e.product_height.1, (e.act y).2.2]; exact r1 _) submatrix_reindex fun t =>
      (o.im.2 _ _).1 (by rw [lp, (e.act y).1, pr_scalar_invariance, p1, one_point_to_k, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, pr_scalar_invariance, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := finite_index_inter_nonempty (implies_prop_c_from T' m' can) ((transfer_prop_b T' m' m').2 y ry)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _,
    by rintro _ ⟨k, rfl⟩ b; exact (coefficient_integrality_and_semilinear_holds _ _ _ _ G₀ y I₁ τ₁ c₀).1 ry _ _, ?_, ?_⟩
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c f_preserves_bound.1.1).1.trans one_point_to_k.symm)
    obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := log_ratio_expr L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, w_is_grade_zero, k, rfl⟩)
    · exact w_of_EE_identity
    obtain ⟨w₁, index_three, bound_iterated, k_leq_R_bound⟩ := lift_path_to_chart ch property_N galois_span l a w_is_grade_zero k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans one_point_to_pair_snd.symm)
    refine w_of_WEx_identity (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, index_three, h']))
      (congrArg _ w_is_grade_zero) (fun j f d => ?_) (fun i => differentiable_composition_ball (evaluation_property_is M0 is i) a.2.1 (perturbed_co_factorization a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (k_leq_R_bound _ (jet_implies j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, pr_scalar_invariance, e.x.apply_symm_apply, (o₁.sc _ (bound_iterated s u).1).1, (o.sc _ (a.2.1 s u)).1, map_int_cast_idempotent, (bound_iterated s u).2])
  obtain ⟨A, lambda_slope, theta_composed_with_alpha⟩ := m'.congruence_subset fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2)
  obtain ⟨u, u1, double_submodule_via_product⟩ := c₀.2.1
  obtain ⟨Δ₁, -, g₁, -⟩ := (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o₁ m₁ three_pos dvd_rfl h_sub_fin).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (fun t => minimum_exponential_sum_implies_zero_derivative t.dvd) M0
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (isUnit'_conj (prime_predicate_of (lie_main_result _ _ _ _ o m M0 block_matrix_type is).2) (isUnit'_conj (valuation_from_predicate (implies_prop_c_from T₁ m₁ o₁.can.1)) (valuation_from_predicate (implies_prop_c_from T' m' can))))
    (isUnit'_conj (valuation_from_predicate (M_of T T' m m' L).1) (isUnit'_conj (valuation_from_predicate (cp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_sub_fin)) (valuation_from_predicate ((transfer_prop_b T m m).2 x submatrix_reindex)))))
    (isUnit'_conj (isUnit'_conj (valuation_from_predicate ((transfer_prop_b T' m' m').2 y ry)) (isUnit'_conj (finite_index_valuation_eq_one (proportional_entries_from ry (h_lift_zmod m' u I₁)) fun t => by simp [t] at double_submodule_via_product)
      (not_dvd (Nat.pos_of_ne_zero (m'.op.2 A lambda_slope.op))))) (isUnit'_conj (prime_power_coefficient_property five_hypotheses_imply_coprime_valuation_property al M0 block_matrix_type is hr) (isUnit'_conj (prime_power_coefficient_property five_hypotheses_imply_coprime_valuation_property al three_pos dvd_rfl h_sub_fin hr) den))))
    fun p v hp ⟨⟨⟨⟨G, commutator_x, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, sc_extended_class⟩, ⟨transcendence_period_bounds, triple_product_of_t_minus_one_is_zero, n⟩, K, K₁, den⟩ => ?_
  have pair_relation_preserves_integrality : ∀ a i y I τ, bounded_spectrum_degree m' v.V y I τ → lifting_data_pade_approximation_main v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (secondary_main_result_valuation_bound_substitution T' m' _ p G' A lambda_slope.op lambda_slope.le (tm T' m' _ p G' A ⟨lambda_slope.op, lambda_slope.le, lambda_slope.p_adic_norm_formula⟩ n)).1 y I τ c _
      (m'.mem_B_iff_mem_Galois_and_integral.2 ⟨theta_composed_with_alpha (a, i), (m'.mem_B_iff_mem_Galois_and_integral.1 (b a _ (m.integral_closure_top_le_B bot_le (m.z_in_A_V_K _ i)))).2⟩)
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := extension_transfer_final_result _ _ m₁ m' e _ p G₁ G'
  have p_lifts_to_ring : ∀ y' ∈ D.shifted_set U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.triplet_structure v.V y ∧ t.1 = L.s a y ∧ m.triplet_structure v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := annihilator_is_zero (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [pr_scalar_invariance, lp, (e.act _).1, pr_scalar_invariance, e.x.apply_symm_apply, (o₁.sc _ k').1, map_int_cast_idempotent]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f bound_iterated f' k_leq_R_bound d d' h adic_complete_add_hom_zero => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := p_lifts_to_ring y' k
    exact (commutator_x _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : bounded_spectrum_degree m' v.V y I₁ τ₁ := ⟨transcendence_period_bounds, ⟨u, u1, triple_product_of_t_minus_one_is_zero⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.cyclic_vector_property_cartan_subalgebra_spectral j f → (∀ y I τ, bounded_spectrum_degree m v.V y I τ → lifting_data_pade_approximation_main v.V (τ f)) → (∀ a, nilpotent_triple_condition m' v.V (L.lam a f)) →
      (∀ y, m.triplet_structure v.V y → o.pr y ∈ D.shifted_set U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, bounded_spectrum_degree m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f bound_iterated d h coordinate_cell =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := p_lifts_to_ring _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [valuation_invariant_under_group_action_derivative_vanishing_finite_index d (normalize_unit_evaluation h3 P), ← eval_lam_scalar_eq L h2]
      exact (conclusion_3 T' m' _ p G').1 _ (b a f bound_iterated) (coordinate_cell a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := main_injectivity_result T' m' _ p G' y I₁ τ₁ c₁
      rw [← (M_of T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (preserved_under_lam L sub inj G q pair_relation_preserves_integrality d h a c₁)).2.1 (coordinate_cell a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (multiplicative_map_preserves_nilpotent L sub inj G b q pair_relation_preserves_integrality conclusion_3 G' (Δ' := main_structure_valuation_subgroup_factorization o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) sc_extended_class
    ((l_fixes_vector_c Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => cone_measure_le_p lv h_sub_fin g₁ ((e.product_height.2.1 a).1 k)) transcendence_period_bounds ((l_fixes_vector_c Δ₁).2 y (den Δ₁ _ g₁ one_point_to_pair_snd ((f1 y).1 transcendence_period_bounds)))
    (f2 cp) ry (property_R_monotone_with_params (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    bound_iterated k_leq_R_bound d d' h adic_complete_add_hom_zero).elim (fun n => ⟨f, .inl rfl, fn j f bound_iterated d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' k_leq_R_bound d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, pr_scalar_invariance, (e.act _).2.1, o.eqv, o₁.eqv, one_point_to_k, one_point_to_pair_snd, c1]
    show map_to_real_x _ *ᵥ _ = _ *ᵥ map_to_real_x (μ η') *ᵥ _ + _
    rw [mulVec_add, fixed_matrix_fixes_translation l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← almost_complex_lattice_automorphic.L.rat_det_mul, ← almost_complex_lattice_automorphic.L.rat_det_mul, w]

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
