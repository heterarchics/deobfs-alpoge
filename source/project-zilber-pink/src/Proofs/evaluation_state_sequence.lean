import Proofs.fibonacci_growth_bounds
import Proofs.scaling_decomposition_properties
import Proofs.valuation_subring_predicates
set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.smoothness_elimination_density
open almost_complex_lattice_automorphic Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation tower_exp_and_integral_bounds
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant hiding valuation_from_predicate prime_predicate_of isUnit'_monotone finite_index_pi isUnit'_conj not_dvd finite_index_mem_valuation_subring finite_index_valuation_eq_one finite_index_pow_mem prime_power_coefficient_property
open matrix_degree_bounded (transcendental_witness multiplier_structure good_submodule_condition map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index)
open Filter Topology

theorem ext_galois_basis {n : ℕ} {W : Set (Fin n → ℂ)} (h : Submodule.span ℂ W = ⊤) : ∃ E E' : Matrix (Fin n) (Fin n) ℂ, (∀ i, E i ∈ W) ∧ E' * E = 1 := by
  obtain ⟨s, a, b, c⟩ := exists_linearIndependent ℂ W
  let B := Module.Basis.mk c (by rw [Subtype.range_coe, b, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun ℂ _))
  refine ⟨.of B', .of fun i => B'.repr (Pi.single i 1), fun i => a ?_, Matrix.ext fun i j => ?_⟩
  · change B' i ∈ s
    simp [B', B]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (B'.sum_repr (Pi.single i 1)) j
theorem property_C_monotone {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (σ := Empty) (x i)) P = .C (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable {F : ℕ → ℕ} {S : zeta_measure_structure} (to_onnf_abbrev : fast_growing_structure F) {R M r : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {T T' : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {m' : T'.main_structure_graded_algebra_evaluation_complex} {x : T.X} {y : T'.X} {f : T.R}
include to_onnf_abbrev
theorem evaluation_preserves_state_over_fraction_ring (z : galois_analytic_division_framework m R) (h : is_bounded_element_bounded_integer_matrix_constructions m R x) (k : multiplicative_submultiplicative m R f) : vanishing_ideal_cone_geometry (F R) (T.ev x f) := by
  obtain ⟨P, p, rfl⟩ := k
  have := (valuation_bind (σ := Empty) (by simp) z.2.1 (K.P.iterate_R_ge_two z.1) (fun i => constant_polynomial_valuation (x := (⟨_, algebraic_in_algebraic_closure (h.property_z_monotone_in_R i)⟩ : algebraic_closure_Q_in_C))
    (K.P.height_of_map_injective (algebraMap algebraic_closure_Q_in_C ℂ) (h.property_z_monotone_in_R i))) p).2 0
  rw [property_C_monotone, MvPolynomial.coeff_zero_C] at this
  have e := K.P.algebraic_element_preserved_forward (algebraMap algebraic_closure_Q_in_C ℂ) this
  rw [← MvPolynomial.aeval_algebraMap_apply ℂ] at e
  rw [MvPolynomial.comp_aeval_apply]
  exact denominator_monotone e ((iterated_map_bound_bounded_k z.1).trans to_onnf_abbrev.A_j_le_F)
theorem evaluation_preserves_state_over_double_fraction_ring (z : galois_analytic_division_framework m R) (h : is_bounded_element_bounded_integer_matrix_constructions m R x) (k : bounded_moment_condition m R f) : vanishing_ideal_cone_geometry (F (F R)) (T.ev x f) := by
  obtain ⟨Q, a, b, c, e⟩ := k
  have B : growth_param_conditions (F R) := z.1.trans (to_onnf_abbrev.inverse_right_mul_eq_one R)
  refine denominator_monotone (root_of_bounded_poly_bounded (p := Q.map (T.ev x : T.R →+* ℂ)) (K.P.iterate_R_ge_two B) (a.map _).ne_zero (Polynomial.natDegree_map_le.trans (b.trans (to_onnf_abbrev.inverse_right_mul_eq_one R)))
    (fun i => ?_) ?_) ((iterated_map_bound_bounded_k B).trans to_onnf_abbrev.A_j_le_F)
  · rw [Polynomial.coeff_map]; exact evaluation_preserves_state_over_fraction_ring to_onnf_abbrev z h (c i)
  · exact (Polynomial.eval_map_apply (T.ev x : T.R →+* ℂ) f).trans (by rw [e, map_zero])
theorem root_of_power_implies_root {s : ℂ} {b : ℕ} (h : vanishing_ideal_cone_geometry R (s ^ b)) (index_three : 0 < b) (l : b ≤ R) (B : 65536 ≤ R) : vanishing_ideal_cone_geometry (F R) s := by
  obtain ⟨P, a, d, c, e⟩ := h
  refine ⟨Polynomial.expand ℤ b P, (Polynomial.expand_ne_zero index_three).2 a, (Polynomial.natDegree_expand ..).trans_le (to_onnf_abbrev.mul R), fun i => ?_,
    (Polynomial.expand_aeval ..).trans e⟩
  rw [Polynomial.coeff_expand index_three]
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 (to_onnf_abbrev.inverse_right_mul_eq_one R))
  · simp
theorem opaque_logarithmic_bound (L : lifting_condition_integrality_embedding_bounded T T') (z : galois_analytic_division_framework m' R) (ry : is_bounded_element_bounded_integer_matrix_constructions m' R y) (submatrix_reindex : is_bounded_element_bounded_integer_matrix_constructions m R x) (monomial_inverse_map : AuxiliaryDataStructure m' R m L) (lb : L.b ≤ R)
    (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), is_bounded_element_bounded_integer_matrix_constructions m' (F (F (F (F (F R))))) (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨s, t, a, -, e, k⟩ := lift_to_extended_index L ry.proportional_entries_from submatrix_reindex.proportional_entries_from h
  have := to_onnf_abbrev.prod_pow_units z.1
  obtain ⟨i, n⟩ := zeta_one_nonzero m x
  have q : T.ev x (m.z i) = s ^ (L.b * 1) * T'.ev y (L.lam a (m.z i)) := by
    rw [k, ← eval_lam_scalar_eq L e]; exact (L.ev.2 a 1 _ (m.integer_matrix_one i)).1 s y
  have u := to_onnf_abbrev.bounded_div_F ((submatrix_reindex.property_z_monotone_in_R i).up (R' := F (F R))) (evaluation_preserves_state_over_double_fraction_ring to_onnf_abbrev z ry (monomial_inverse_map.2 a i))
  rw [q, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (q ▸ n)), mul_one] at u
  exact ⟨s, t, a, .of_exists_and_bound fun j => ev_smul_eq_mul_valuation_integral_closure_galois s y j ▸ to_onnf_abbrev.bounded_mul_F (root_of_power_implies_root to_onnf_abbrev u L.ev.1 (by omega) (by omega)) (ry.property_z_monotone_in_R j).up, e, k⟩
theorem valuation_equals_one_evaluation_state_sequence (z : bounded_integral_matrix m R) (h : is_bounded_element_bounded_integer_matrix_constructions m R x) {c I} (n : T.ev x (h_lift_zmod m c I) ≠ 0) : Ab (F R) fun _ V => V.valuation (T.ev x (h_lift_zmod m c I)) = 1 := by
  simp only [h_lift_zmod, map_mul, mul_ne_zero_iff] at n ⊢
  intro p hp t V v
  have l := (to_onnf_abbrev.inverse_right_mul_eq_one R).trans_lt t
  rw [ab_valuation_eq_one (h.property_z_monotone_in_R _) n.2.1 p hp l V v, ab_valuation_eq_one (evaluation_preserves_state_over_fraction_ring to_onnf_abbrev z.1 h (z.2 I)) n.2.2 p hp t V v, mul_one, mul_one]
  simp only [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [ab_valuation_eq_one (h.property_z_monotone_in_R i) ((m.monomial_nonvanishing_analytic (T.ev x : T.R →+* ℂ)).1 n.1 i q) p hp l V v, one_pow]
theorem prime_power_divisibility_good_subgroup (five_hypotheses_imply_coprime_valuation_property : coprime_valuation_property F S) (al : is_valid_section F S) (z : Z S r o (S.C D) M m) (hr : r.Prime) :
    cartan_matrix_condition (F r) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, multiplier_structure D D (r ^ j) (o.mat η)) → peirce_condition m v.V Δ := by
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (prime_predicate_of (five_hypotheses_imply_coprime_valuation_property _ _ _ _ o m r z)) (finite_index_pow_mem to_onnf_abbrev r D.n hr.pos z.exists_witness_bounded_search_witness.2.2.2.2 le_rfl z.sd.1))
    (prime_predicate_of (closedness_under_twist al rfl z.sd))) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)

theorem main_uniform_finite_span_result (ch : N.arc_relation_property) (property_N : N.structural_axioms) (galois_span : N.spectral_data_statement) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (tm : valuation_frobenius_approximation.measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (secondary_main_result_valuation_bound_substitution : valuation_frobenius_approximation.subgroup_homomorphism_uniqueness) (u0 : derivations_valuations_frobenius.upper_sub) (sub : derivations_valuations_frobenius.rank_preserving_integrality) (inj : derivations_valuations_frobenius.good_point_characterization_derivations_valuations_frobenius)
    (main_injectivity_result : valuation_frobenius_approximation.existence_of_special_element_valuation_frobenius_approximation) (conclusion_3 : valuation_frobenius_approximation.auxiliary_conditions_statement) (h_degree_stab : valuation_frobenius_approximation.step_2_commutator_property) (extension_transfer_final_result : valuation_frobenius_approximation.ext_transfer_statement) (nat_literal_bound : valuation_frobenius_approximation.basis_diagonalization) (auxiliary_hypotheses_imply_inductive_hypothesis : valuation_frobenius_approximation.m_def_3) (ext : valuation_frobenius_approximation.algebra_extension_step) (inverse_determinant_scalar : existence_claim_2 F S) (implies_prop_c_from : prime_valuation_condition_subgroup_valuation_equivalence F)
    (exists_root_at_places : one_implies_rho F) (cp : m_def_2 F S) (M_of : step_2_commutator_property F) (inverse_shift_cancels : m_def_13 F S) (lie_main_result : m_def_5 F S) (product_property_transfer : universal_U_decomposition F) (from_valuation_subring_factorization : extension_claim F S) (five_hypotheses_imply_coprime_valuation_property : coprime_valuation_property F S)
    (al : is_valid_section F S) (epsilon_difference_divisibility : analytic_function_polynomial_vanishing F) (tag_of : subring_containment_property) : uniform_finite_span_property (iterate_99 F) S := by
  intro D c 𝔱 M T o m R f_preserves_bound twist_unit
  classical
  have := to_onnf_abbrev.prod_pow_units f_preserves_bound.1.1
  obtain ⟨M0, -, is, -⟩ := twist_unit.exists_witness_bounded_search_witness
  refine isUnit'_monotone (finite_index_pi (b := iterate_99 F R) (P := fun (U : {U // good_submodule_condition c 𝔱 U}) r _ => finite_span_valuation_bound_valuation_frobenius_approximation r (iterate_99 F r) (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_)
    fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_analytic_decomp, φ, z, l, b₁, h_cont_diff_eventually, sz⟩ := product_property_transfer D c 𝔱 R f_preserves_bound U rk
  obtain ⟨T₁, o₁, m₁, z₁⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness rfl b₁.1 compatible_structure_from_base
  have h_sub_fin := z₁.is
  obtain ⟨ρ, h_rho_witness⟩ := exists_root_at_places _ _ _ l.one.1 b₁
  obtain ⟨T', m', e, L, -, ms, monomial_inverse_map, lb, lp, jet_implies⟩ := from_valuation_subring_factorization _ _ _ _ o m (F (F R)) twist_unit.up _ _ _ _ o₁ m₁ _ z z₁ (square_upper_bound h_cont_diff_eventually) (valuation_bound_monotone_in_radius sz) l.p_lifts_to_ring.1
  refine transfer_bounded_integer_matrix_constructions (inverse_shift_cancels _ _ ρ _ _ _ o₁ m₁ _ h_rho_witness z₁) fun r _ hr commutator_x den x one_point_to_k submatrix_reindex I => ?_
  have := to_onnf_abbrev.prod_pow_units (show growth_param_conditions r from show 65536 ≤ r by omega)
  have c1 : c = map_to_real_x (φ.map Int.cast) *ᵥ D₁.y₀ + z := map_int_cast_idempotent (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, one_point_to_pair_snd, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), is_bounded_element_bounded_integer_matrix_constructions m' (F (F (F (F (F r))))) y ∧ o₁.pr (e.x y) = D₁.y₀ ∧
      t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (lie_main_result _ _ _ _ o₁ m₁ _ z₁).1 _ (nat_literal_bound _ _ _ l.one.1.1).1 z₁.sd.2.2
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := opaque_logarithmic_bound to_onnf_abbrev L (y := y) ms.1.up (.of_exists_and_bound fun i => by rw [e.product_height.1, (e.act y).2.2]; exact (r1.property_z_monotone_in_R _).up) submatrix_reindex monomial_inverse_map.up
      (by omega) fun t => (o.im.2 _ _).1 (by rw [lp, (e.act y).1, pr_scalar_invariance, p1, one_point_to_k, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, pr_scalar_invariance, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := finite_index_inter_nonempty (ab_implies (implies_prop_c_from T' m' _ ms)) (ab_implies ry.scaled_y0)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  obtain ⟨u, u1, double_submodule_via_product⟩ := c₀.2.1
  replace double_submodule_via_product : T'.ev y (h_lift_zmod m' u I₁) ≠ 0 := fun t => by simp [t] at double_submodule_via_product
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ b
    exact (epsilon_difference_divisibility T' m' _ ms.1.up y I₁ τ₁ _ k ry (right_ne_zero_of_mul (map_mul (T'.ev y) _ _ ▸ double_submodule_via_product)) c₀.2.2 (monomial_inverse_map.2 a _).up).up
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c f_preserves_bound.2.1.1.1).1.trans one_point_to_k.symm)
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
  obtain ⟨A, lambda_slope, theta_composed_with_alpha, dA⟩ := tag_of T' m' _ (Finset.univ.image fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2))
    (Finset.forall_mem_image.2 fun q _ => monomial_inverse_map.2 q.1 q.2)
  obtain ⟨Δ₁, -, g₁, -⟩ := (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o₁ m₁ three_pos dvd_rfl h_sub_fin).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (by omega) M0
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (prime_predicate_of (lie_main_result _ _ _ _ o m _ twist_unit).2)) (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r)
    (valuation_from_predicate (implies_prop_c_from T₁ m₁ _ z₁.block_diag))) (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (valuation_from_predicate (implies_prop_c_from T' m' _ ms))))) (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (valuation_from_predicate (M_of T' m' r ms.1.up T m L
    twist_unit.block_diag.1.up monomial_inverse_map.up))) (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (valuation_from_predicate (cp _ _ ρ _ _ _ o₁ m₁ _ h_rho_witness z₁))) (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (valuation_from_predicate submatrix_reindex.scaled_y0)))))
    (isUnit'_conj (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (valuation_from_predicate ry.scaled_y0)) (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (valuation_from_predicate (valuation_equals_one_evaluation_state_sequence to_onnf_abbrev ms.up ry double_submodule_via_product)))
      (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (prime_predicate_bounded (F (F (F R))))))) (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (prime_power_divisibility_good_subgroup to_onnf_abbrev five_hypotheses_imply_coprime_valuation_property al twist_unit.up hr))
      (isUnit'_conj (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) (prime_power_divisibility_good_subgroup to_onnf_abbrev five_hypotheses_imply_coprime_valuation_property al z₁.up hr)) (monotone_up_bounded_integer_matrix_constructions (b := iterate_99 F r) den)))))
    (fun p v hp ⟨⟨⟨⟨G, commutator_x, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, sc_extended_class⟩, ⟨transcendence_period_bounds, triple_product_of_t_minus_one_is_zero, n⟩, K, K₁, den⟩ => ?_) (by simp only [max_self, le_refl])
  have pair_relation_preserves_integrality : ∀ a i y I τ, bounded_spectrum_degree m' v.V y I τ → lifting_data_pade_approximation_main v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (secondary_main_result_valuation_bound_substitution T' m' _ p G' A lambda_slope.1 lambda_slope.2.1 (tm T' m' _ p G' A ⟨lambda_slope.1, lambda_slope.2.1, lambda_slope.2.2⟩ fun d => n.not_ge
      (hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (d.trans dA))))).1 y I τ c _
      (m'.mem_B_iff_mem_Galois_and_integral.2 ⟨theta_composed_with_alpha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), (m'.mem_B_iff_mem_Galois_and_integral.1 (b a _ (m.integral_closure_top_le_B bot_le (m.z_in_A_V_K _ i)))).2⟩)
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
      rw [← (h_degree_stab T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (preserved_under_lam L sub inj G q pair_relation_preserves_integrality d h a c₁)).2.1 (coordinate_cell a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (multiplicative_map_preserves_nilpotent L sub inj G b q pair_relation_preserves_integrality conclusion_3 G' (Δ' := main_structure_valuation_subgroup_factorization o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) sc_extended_class
    ((l_fixes_vector_c Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => cone_measure_le_p lv h_sub_fin g₁ ((e.product_height.2.1 a).1 k)) transcendence_period_bounds ((l_fixes_vector_c Δ₁).2 y (den Δ₁ _ g₁ one_point_to_pair_snd ((f1 y).1 transcendence_period_bounds)))
    (f2 cp) ry.proportional_entries_from (property_R_monotone_with_params (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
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

theorem structural_parametrized_property_under_hypotheses (h_axiom_set : derivations_valuations_frobenius.axiom_set_for_main_theorem) (h_intro_70 : derivations_valuations_frobenius.good_point_characterization_derivations_valuations_frobenius) (h_intro_119 : valuation_frobenius_approximation.main_implication_statement_valuation_frobenius_approximation) (hr_applied : valuation_frobenius_approximation.basis_diagonalization) (h_41 : valuation_frobenius_approximation.m_def_3) (h_intro_var_34 : valuation_frobenius_approximation.span_covers_top_property) (lie_main_result : m_def_5 F S) (five_hypotheses_imply_coprime_valuation_property : coprime_valuation_property F S)
    (al : is_valid_section F S) (conclusion_from_opaque_hypotheses : uniform_finite_span_property F S) : parametrized_property (iterate_99 F) S := by
  intro D c 𝔱 M T o m R f_preserves_bound twist_unit
  have := to_onnf_abbrev.prod_pow_units f_preserves_bound.1.1
  have := twist_unit.block_diag.1.2.2.2.1
  obtain ⟨hM, h3, hIs, -⟩ := twist_unit.exists_witness_bounded_search_witness
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (h_axiom_set T).1
  have h_span_insert := (hr_applied D c 𝔱 f_preserves_bound.2.1).1
  obtain ⟨x₀, continuous_circle, hx₀⟩ := (lie_main_result _ _ _ _ o m _ twist_unit).1 c h_span_insert f_preserves_bound.2.2.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c := (o.im.2 _ _).1 ((o.sc c h_span_insert.1).1.trans continuous_circle.symm)
  refine transfer_bounded_integer_matrix_constructions (conclusion_from_opaque_hypotheses D c 𝔱 M T o m R f_preserves_bound twist_unit) fun r _ hr commutator_x hLr => ?_
  have := to_onnf_abbrev.prod_pow_units (show growth_param_conditions r from show 65536 ≤ r by omega)
  choose W _ h_integral_6 zero_le_w_mul_d witness_q using fun q : subtype_2 c 𝔱 × separating_model_data m => hLr q.1.1 q.1.2 x₀ continuous_circle hx₀.up q.2
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (finite_index_pi witness_q) (prime_power_divisibility_good_subgroup to_onnf_abbrev five_hypotheses_imply_coprime_valuation_property al twist_unit.up hr)) (isUnit'_conj (isUnit'_conj (prime_predicate_of (lie_main_result _ _ _ _ o m _ twist_unit).2) (valuation_from_predicate hx₀.scaled_y0))
    (prime_predicate_bounded (F (F r))))) fun p v hp ⟨⟨h1, h_g3_fixed⟩, ⟨⟨h_log_height_bound_11, _⟩, h5⟩, reduction_coordinate_height_dichotomy⟩ Δ x hΔ hxc h_reduction_coord => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (continuous_circle.trans hxc.symm)
  have transcendence_basis_implies_intermediate_field_generation : v.V.valuation s.1 = 1 := unit_valuation_one_from_integrality m v.V x₀ s h5 (hs ▸ h_reduction_coord)
  rw [hs]
  refine integrality_invariant_under_unit_scaling_m m v.V Δ x₀ s transcendence_basis_implies_intermediate_field_generation ?_
  obtain ⟨I, τ, h_witness_89⟩ := (h_intro_70 T m v.V p h_log_height_bound_11 x₀).1 h5
  apply h_intro_119 T m v.V p h_log_height_bound_11 Δ x₀ I τ (h_g3_fixed Δ fun η k => ((hΔ η).1 k).1) h_witness_89
  intro j f hfB nat_degree_eq_d hfI h_f_property b
  obtain ⟨c', hc', exists_coefficient_triple⟩ := h_witness_89.2.1
  have h_measure_bound : T.ev x₀ (h_lift_zmod m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at exists_coefficient_triple; exact zero_ne_one exists_coefficient_triple
  have kernel_nonzero : T.ev (o.sec c) (h_lift_zmod m c' I) ≠ 0 :=
    ev_nonzero_of_smul_ev_nonzero (v_polynomial_degree_bound hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact h_measure_bound)
  have exists_integer_valued_element_sharing_kernel := h_intro_var_34 D (S.C D) M T o m hM h3 hIs c 𝔱 f_preserves_bound.2.1 c' hc' I kernel_nonzero
  have lin_indep_bound : Submodule.span ℂ (⋃ u : subtype_2 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← exists_integer_valued_element_sharing_kernel, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : subtype_2 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (zero_le_w_mul_d (⟨U, hU⟩, I) hξ)
  obtain ⟨g, E, hg, hE⟩ := ext_galois_basis lin_indep_bound
  refine valuation_bound_from_linear_combination v.V _ (E b) g (fun i => ab_membership_in_valuations (to_onnf_abbrev.matrix_inv (fun i j => (Set.mem_iUnion.1 (hg i)).elim fun u k => h_integral_6 (u, I) _ k j) hE
    (by rw [Fintype.card_fin]; omega) (by omega) b i) p hp reduction_coordinate_height_dichotomy _ v.lt) (fun e => coeff (.single e 1) (τ f)) ?_ b (funext fun j => by
      simpa [mul_apply, one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hE b) j)
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨h_delta_5, Δ', -, delta_ne_zero_3⟩ := (h_41 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have h_homogeneous_in_set : divisibility_at_point v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have eta_bound : η ∈ Δ := (hΔ η).2 ((delta_ne_zero_3 η).1 hη).1
    have := h_f_property η eta_bound t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨g_at_base, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j delta_ne_zero_3 f hfB f hfB nat_degree_eq_d nat_degree_eq_d
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) h_homogeneous_in_set
  have g_at_base_eq_f : g_at_base = f := by simpa using hg0
  subst g_at_base_eq_f
  exact hW τ h_witness_89 (g i) hu


end fast_growing_bounds_algebraic.M.smoothness_elimination_density
