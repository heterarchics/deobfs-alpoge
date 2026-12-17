import Proofs.valuation_subgroup_factorization
import Proofs.valuation_ring_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.B
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex MvPolynomial almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.existence_large_set (aeval_scaled_homogeneous_subring_filter_adjoin)
open almost_complex_lattice_automorphic.cell_lifting_data.T (unit_mul_mem_iff)
open matrix_degree_bounded (multiplier_structure transpose_2 map_int_to_rat le_pow_base_bound transcendental_witness matrix_inverse_data has_good_index shift_le_out multiplicative_submultiplicative tower_10_pow_100)
variable {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} {x x' : T.X}
  {d M N a j p w : ℕ} {A : Subgroup T.G} {v : transcendental_witness p} {i : Fin (C.r 3)} {y y' : vec_2 D'.n ℝ} {F : vec_2 D'.n ℝ → ℂ} {V : ValuationSubring ℂ}

theorem valuation_basis_membership {ι : Type} [Fintype ι] (b : ι → T.R) (fx : ∀ I, b I ∈ T.span_implies m.Γ) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    holds_for_all_large_primes_def fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.triplet_structure V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose N hN using fun c : m.χ => m.max_distance m.op.1 _ (Set.range_subset_iff.2 fx) (symplectic_structure _).one_mem
    (fun x q => let ⟨I, z⟩ := n x; absurd (q _ ⟨I, rfl⟩) z) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (finite_intersection_preserves_property fun I => element_in_adic_extension m (fx I)) (finite_intersection_preserves_property fun c => finite_intersection_preserves_property fun I => element_is_integral m (a c I))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => by_contra fun q => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x)] at this
  have s := fun I => m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) V (m.ev_preserves_valuation_on_integral_closure z) (j ⟨c, k⟩ I)
  exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => by_contra fun r => q ⟨I, (product_valuation_one_factors (s I) (m.ev_preserves_valuation_on_integral_closure z _ (i I))
    ((unit_mul_mem_iff V (mul_mem (s I) (m.ev_preserves_valuation_on_integral_closure z _ (i I)))).2 r)).2⟩).ne this
theorem valuation_holds_for_large_primes (sp : uniform_good_prime_statement) (m : T.main_structure_graded_algebra_evaluation_complex) : holds_for_all_large_primes_def fun p V => derivations_valuations_frobenius.hypothesis_structure_nonzero_weights m V p :=
  let ⟨K, π, s, d, k⟩ := sp T m; predicate_implication_power_series_valuation_galois (k K le_rfl d.1).2 fun _ _ hp _ g => ⟨hp, K, π, s, d, g⟩
theorem homogeneous_element_polynomial_rep {f} (k : f ∈ m.A V ⊤) (dg : T.cyclic_vector_property_cartan_subalgebra_spectral j f) :
    ∃ P : MvPolynomial m.κ V, P.IsHomogeneous j ∧ ∀ x, T.ev x f = aeval (fun i => T.ev x (m.z i)) P := by
  classical
  obtain ⟨P, e⟩ := m.infl_bound_via_A (S := (aeval (R := V) fun i x => T.ev x (m.z i)).range.toSubring.comap (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))
    (fun c q => ⟨.C ⟨c, q⟩, (aeval_C _ _).trans (_root_.funext fun x => ((T.ev x).commutes c).symm)⟩) (fun i => ⟨X i, aeval_X _ _⟩) k
  have q : ∀ x c (r : V), aeval (fun i => T.ev x (m.z i)) (monomial c r) = r * T.ev x (m.monomial_two_var c) := fun x c r => by
    simp [aeval_monomial, main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod]
  refine ⟨_, homogeneousComponent_isHomogeneous j P, fun x => (ev_coeff_decomposition (a := fun c : P.support => (P.coeff c).1) (b := fun c => m.monomial_two_var c) dg
    (fun x => ?_) x).trans ?_⟩
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x (m.monomial_two_var c)]
    simp only [← q, ← map_sum, ← P.as_sum]
    exact (congrFun e x).symm.trans (aeval_pointwise_evaluation _ P x)
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x ((T.indicator_nnreal_module_map_teichmuller (m.monomial_two_var c)).coeff j), homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [graded_map_of_graded_component (m.degree_valuation_property c), Polynomial.coeff_monomial, q]
    split_ifs <;> simp
theorem homogeneous_polynomial_ratio_tower_bound {h : MvPolynomial _ v.V} (k : h.IsHomogeneous j) (i) : shift_le_out v C 3 i fun y => aeval (fun j => C.θ 3 y j / C.θ 3 y i) h :=
  ⟨fun y q => (aeval_algebraMap_apply ℂ (fun l => (⟨_, q.2.2.1 l⟩ : v.V)) h).symm.subst (motive := (· ∈ v.V)) (Subtype.prop _),
    fun y _ n => ⟨j, _, X i ^ j, k.map (algebraMap _ ℂ), isHomogeneous_X_pow i j, by simp [n], fun y _ n => by
      simp only [map_pow, eval_X, ← aeval_scaled_homogeneous_subring_filter_adjoin k, div_mul_cancel₀ _ n, eval_map, ← aeval_def]⟩⟩
namespace main_structure_valuation_subgroup_factorization
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : main_structure_valuation_subgroup_factorization o α C m v w b) (valuation_integral_condition_unconditional : valuation_integral_condition)
include c
theorem top_A (ta : primitive_root_conjugation) : m.frame_structure_pade_approximation_main v.V m.Γ := ta T m _ p c.h_mu_property _ ⟨m.op.1, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  (by rw [Subgroup.relIndex_self]; exact c.h_mu_property.1.not_dvd_one)
theorem preimage_existence_under_main_map (q : multiplicative_submultiplicative v C N j y y') : ∃ x x', scaled_y0 o α x = y ∧ scaled_y0 o α x' = y' :=
  let ⟨_, s, t, _⟩ := q; let ⟨x, e, _⟩ := c.surjectivity_of_evaluation_map s; let ⟨x', e', _⟩ := c.surjectivity_of_evaluation_map t; ⟨x, x', e, e'⟩
include valuation_integral_condition_unconditional
theorem cocycle_ray_open (p0 : 0 < N) (t0 : 3 ∣ N) (extract_witness_from_existential_bounded_field_degree_framework : shift_le_out v C N i F) {S} (l : subgroup_matrix_condition o α S A) (s : ∀ γ ∈ S, γ ∈ D'.tag_of N) (e : OpSubgroupStructure m v.V p A)
    (k : m.triplet_structure v.V x) (q : matrix_inverse_data v C i (scaled_y0 o α x) ∧ v.V.valuation (F (scaled_y0 o α x)) = 1) : ∃ j, ∃ f ∈ m.B v.V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧
      v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.triplet_structure v.V x' → m.rational_point_def algebraic_closure_Q_in_C x' → v.V.valuation (T.ev x' f) = 1 →
        matrix_inverse_data v C i (scaled_y0 o α x') ∧ v.V.valuation (F (scaled_y0 o α x')) = 1 :=
  let ⟨j, f, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ := unit_valuation_F_implies_basis_existence valuation_integral_condition_unconditional e (c.of_Over_pair p0 t0 extract_witness_from_existential_bounded_field_degree_framework l fun γ r _ => inv_closed_in p0 t0 extract_witness_from_existential_bounded_field_degree_framework (s γ r)) k (c.valuation_of_basis_element_is_unit k q.1) q.2
  ⟨j, f, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, fun x' r t u => (iterate_four_eq_compose x' r t u).imp_left (c.pow_shift_and_scaling r)⟩
theorem witt_vector_twist (fr : h_injectivity_bound) (ta : primitive_root_conjugation) (p1 : 0 < M) (t1 : 3 ∣ M) (l₀ : filtration_pair o α M m.Γ) (p0 : 0 < N) (t : M ∣ N)
    (l : subgroup_matrix_condition o α (tower_10_pow_100 v D' N j) A) (etale_and_subring : m.frame_structure_pade_approximation_main v.V A) : (∀ y y', multiplicative_submultiplicative v C M 0 y y' → ∃ γ ∈ D'.tag_of M, multiplicative_submultiplicative v C N j (multiplicative_action_instance γ y) y') ∧
      (∀ y, ∀ γ ∈ D'.tag_of M, multiplicative_submultiplicative v C N j (multiplicative_action_instance γ y) y → γ ∈ tower_10_pow_100 v D' N j) ∧ ∀ y y', multiplicative_submultiplicative v C N j y y' → multiplicative_submultiplicative v C M 0 y y' := by
  have le := bound_le_gamma l₀ t l
  have s0 := c.approximation_iff_scalar_equivalence p1 t1 valuation_integral_condition_unconditional (subgroup_implies_matrix_condition l₀) le_rfl (c.top_A ta)
  have s1 := c.approximation_iff_scalar_equivalence p0 (t1.trans t) valuation_integral_condition_unconditional l le etale_and_subring
  have op := (c.sub_2 p0 l).2.1
  refine ⟨fun y y' q => ?_, fun y γ k q => ?_, fun y y' q => ?_⟩
  · obtain ⟨x, x', rfl, rfl⟩ := c.preimage_existence_under_main_map q
    obtain ⟨s, s', k⟩ := (s0 _ _).1 q
    obtain ⟨B, r, u⟩ := m.mem_filter_decreasing op
    obtain ⟨g, z, k⟩ := (fr T m _ p c.h_mu_property B).2 u _ _ k
    exact ((l₀ g).1 z).imp fun γ => And.imp_right fun e => equivariant_evaluation_under_action e x ▸ (s1 _ _).2 ⟨s, s', T.mapped_G_satisfies_condition g s x ▸ rel_divisor_down r k⟩
  · obtain ⟨-, x, -, rfl⟩ := c.preimage_existence_under_main_map q
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o k
    obtain ⟨s, s', q⟩ := (s1 _ _).1 (equivariant_evaluation_under_action r x ▸ q)
    have z := (l₀ g).2 ⟨γ, k, r⟩
    obtain ⟨n, u⟩ := exists_unit_valuation_basis_element q.1
    have i_two_ge_one := ev_pair_in_near_diagonal q (m.integral_closure_top_le_B le (m.z_in_A_V_K _ n))
    have u' := near_diagonal_valuation_transfer i_two_ge_one u
    have e : (s' * s⁻¹).1 = (T.ev (s • g • x) (m.z n))⁻¹ * T.ev (s' • x) (m.z n) := by
      rw [eq_inv_mul_iff_mul_eq₀ (unit_val_ne_zero u), ev_smul_eq_mul_valuation_integral_closure_galois, ev_smul_eq_mul_valuation_integral_closure_galois, evaluation_group_action_invariant_valuation_subgroup_factorization (m.z_in_gamma_invariant n) z, mul_right_comm, ← Units.val_mul, mul_comm s', mul_inv_cancel_left]
    have := equivalence_scalar_invariance q (t := s' * s⁻¹) (t' := 1) (by
      rw [e, Units.val_one, ← inv_mul_cancel₀ (unit_val_ne_zero u')]; exact mul_mem (near_diagonal_invertible i_two_ge_one u) (diagonal_in_near_diagonal i_two_ge_one.2.1)) (by simp only [e, map_mul, map_inv₀, u, u']; simp)
    rw [mul_smul, inv_smul_smul, one_smul, ← T.mapped_G_satisfies_condition] at this
    obtain ⟨γ', inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := (l g).1 ((fr T m _ p c.h_mu_property A).1 op le etale_and_subring g z _ this)
    exact gamma_injectivity c.hk.choose_spec (iterate_three_eq_compose.symm.trans r) ▸ inv_gamma_mul_eq_one
  · obtain ⟨x, x', rfl, rfl⟩ := c.preimage_existence_under_main_map q
    exact (s0 _ _).2 (((s1 _ _).1 q).imp fun _ => Exists.imp fun _ => rel_divisor_down le)
end main_structure_valuation_subgroup_factorization
section
variable {e : m.κ ≃ (Fin (a + 1) → Fin (C.r 3))} (c : main_structure_valuation_subgroup_factorization o α C m v 0 fun I => m.z (e.symm I))
include c
theorem p_adic_norm_formula (q : matrix_inverse_data v C i y) : ∃ x, scaled_y0 o α x = y ∧ m.triplet_structure v.V x ∧ ∀ I, T.ev x (m.z (e.symm I)) = ∏ l, C.θ 3 y (I l) / C.θ 3 y i := by
  obtain ⟨x, rfl, k⟩ := c.surjectivity_of_evaluation_map q
  have u := c.valuation_of_basis_element_is_unit k q
  exact ⟨(Units.mk0 _ (unit_val_ne_zero u))⁻¹ • x, homogeneous_in_weights _ _, k.lift_mul_invariance (by simp [u]), fun I => by
    rw [ev_smul_eq_mul_valuation_integral_closure_galois, (c.vr x).eq q.2.1 I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (unit_val_ne_zero u)]⟩
theorem truncated_composition_in_kernel (valuation_integral_condition_unconditional : valuation_integral_condition) (ta : primitive_root_conjugation) (l : filtration_pair o α 3 m.Γ) (y y') : multiplicative_submultiplicative v C 3 0 y y' ↔ ∃ i, matrix_inverse_data v C i y ∧ matrix_inverse_data v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1 := by
  refine ⟨Exists.imp fun i q => ⟨q.1, q.2.1, fun j => ?_⟩, fun ⟨i, q, q', r⟩ => ?_⟩
  · have extract_witness_from_existential_bounded_field_degree_framework := homogeneous_polynomial_ratio_tower_bound (v := v) (isHomogeneous_X _ j) i
    simpa only [aeval_X] using q.2.2 _ (by rwa [pow_zero, mul_one]) fun γ k _ => inv_closed_in three_pos dvd_rfl extract_witness_from_existential_bounded_field_degree_framework k.1
  obtain ⟨x, s, k, z⟩ := p_adic_norm_formula c q
  obtain ⟨x', s', k', z'⟩ := p_adic_norm_formula c q'
  obtain ⟨-, _, _, _, -, g⟩ := c.h_mu_property
  refine s ▸ s' ▸ c.good_theta_instance three_pos dvd_rfl valuation_integral_condition_unconditional (subgroup_implies_matrix_condition l) le_rfl (c.top_A ta) ⟨k, k', fun f t => (m.infl_bound_via_A (S := (algebraic_element v.V).comap (perm_cond_apply x x'))
    (fun a u => ?_) (e.symm.surjective.forall.2 fun I => ?_) (g.action_preserves_membership (m.mem_B_iff_mem_Galois_and_integral.1 t).1 (m.mem_B_iff_mem_Galois_and_integral.1 t).2)).2.2⟩ <;>
      change (T.ev x _, T.ev x' _) ∈ algebraic_element v.V
  · rw [AlgHom.commutes, AlgHom.commutes]; exact diagonal_in_near_diagonal u
  · rw [z, z', prod_mk_prod]
    exact prod_mem fun _ _ => ⟨q.2.2.1 _, q'.2.2.1 _, r _⟩
theorem homogeneous_valuation_locus_equivalence {f} (k : f ∈ m.A v.V ⊤) (dg : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : ∃ k h, IsHomogeneous h k ∧ ∀ x, m.triplet_structure v.V x →
    (matrix_degree_bounded.submodule_extension_structure v C h (scaled_y0 o α x) ↔ v.V.valuation (T.ev x f) = 1) := by
  obtain ⟨P, i_two_ge_one, inv_gamma_mul_eq_one⟩ := homogeneous_element_polynomial_rep k dg
  obtain ⟨Q, delta_x_expansion_sum, delta_eq_difference⟩ := p_adic_val v.V (i_two_ge_one.rename_isHomogeneous (f := e))
  refine ⟨_, Q, delta_x_expansion_sum, fun x r => ?_⟩
  have := fun i (q : matrix_inverse_data v C i (scaled_y0 o α x)) => congrArg v.V.valuation (delta_eq_difference (fun l => _ / _) _ _ ((c.vr x).eq q.2.1))
  simp only [aeval_rename, Function.comp_def, e.symm_apply_apply, ← inv_gamma_mul_eq_one, map_mul, map_pow] at this
  exact ⟨fun ⟨i, q, u⟩ => by rw [this i q, u, c.valuation_of_basis_element_is_unit r q, one_pow, one_mul], fun u => (c.exists_approximation_at_index r).imp fun i q => ⟨q, by
    rw [← u, this i q, c.valuation_of_basis_element_is_unit r q, one_pow, mul_one]⟩⟩
end
theorem lie_main_result (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (combined_symplectic_specialization_result : almost_complex_lattice_automorphic.F.product_ideal_membership_ideal_membership_bounds) (coefficient_true_branch : morphism_transfer_property) (valuation_integral_condition_unconditional : valuation_integral_condition) (inverse_determinant_scalar : germ_bijection_existence) (sp : uniform_good_prime_statement) (sr : universal_equivalence_and_implication_subgroup_valuation_equivalence) (bound_iterated : main_conjunction_property_power_series_valuation_galois)
    (fr : h_injectivity_bound) (ta : primitive_root_conjugation) : valuation_frobenius_approximation.m_def_5 := by
  intro D C M T o m p0 t0 is
  obtain ⟨d, h⟩ := from_membership D
  have e : ∀ x, o.pr x = scaled_y0 (D' := D) o 1 x := fun x => (hom_identity_action _).symm
  obtain ⟨T', o', q⟩ := inverse_determinant_scalar D 2 (fun _ => D) (fun _ => C) (fun _ => 1) ![3, M] two_pos
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, three_pos, dvd_rfl⟩, ⟨d, h⟩, p0, t0⟩)
  obtain ⟨m₃, i₃⟩ : ∃ m, Is o' 1 C 3 m := q 0
  obtain ⟨m', i'⟩ : ∃ m, Is o' 1 C M m := q 1
  obtain ⟨A', l', step_function_half, -⟩ := (bound_iterated T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := main_existence_theorem_valuation_subgroup_factorization coefficient_true_branch h i₃
  obtain ⟨A₃, l₃⟩ := exists_subgroup_for_N (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := ev_nonzero_from_zeta h p0 t0 is coefficient_true_branch 3 A₃ three_pos dvd_rfl l₃
  simp only [valuation_frobenius_approximation.opaque_structure_prop, e, Set.mem_setOf_eq]
  refine ⟨fun y k => existence_with_ratio_condition h p0 t0 is k.1 (transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C p0 t0 k), predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (valuation_holds_for_large_primes sp m) (valuation_holds_for_large_primes sp m₃))
    (predicate_conjunction_power_series_valuation_galois (valuation_basis_membership (m := m) b (fun I g k => (dg I).2 g ((l₃ g).2 (((is.tag_of g).1 k).imp fun _ => And.imp_left fun s => transfer_structure_congruence.set_antitone_in_M t0 s)))
      fun x => let ⟨l, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (properties_conjunction (o := o) h x)); ⟨_, ((vr x).spectrum_ncard l).2 n⟩)
      (predicate_conjunction_power_series_valuation_galois ((sr T' m₃ m').1 1) (Q := fun p _ => ¬ p ∣ A'.relIndex m₃.Γ) ⟨_, Nat.pos_of_ne_zero (m₃.op.2 _ step_function_half.op), fun _ _ k _ _ => k⟩)))
    fun p V hp _ ⟨⟨h_mu_property, derivation_valuation_product_estimate⟩, un, iso, nd⟩ lt => ?_⟩
  replace c₃ := c₃ p ⟨V, lt⟩ derivation_valuation_product_estimate
  have c : main_structure_valuation_subgroup_factorization o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, ev_nonzero_from_zeta h p0 t0 is coefficient_true_branch, h_mu_property, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := evaluation_surjective h o' (properties_conjunction (o := o) h x)
    rw [scalar_multiple_iff_theta_condition h p0 t0 is, ← r, ← scalar_multiple_iff_theta_condition h p0 t0 i', ← c₃.pair_relation_preserves_integrality]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨h_mu_property, fun x => (c.pair_relation_preserves_integrality x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l etale_and_subring => ?_⟩
  · obtain ⟨j, f, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ := c.cocycle_ray_open valuation_integral_condition_unconditional three_pos dvd_rfl (homogeneous_polynomial_ratio_tower_bound hP i) (S := D.tag_of M) is.tag_of (fun _ s => transfer_structure_congruence.set_antitone_in_M t0 s)
      ⟨h_mu_property, m.op.1, le_rfl, c.top_A ta⟩ r s
    exact ⟨j, f, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, fun x' r t u => ⟨i, iterate_four_eq_compose x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := main_existence_theorem_valuation_subgroup_factorization coefficient_true_branch h is
    exact ⟨truncated_composition_in_kernel (z p _ h_mu_property) valuation_integral_condition_unconditional ta is.tag_of, fun _ _ => homogeneous_valuation_locus_equivalence (z p _ h_mu_property)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : subgroup_matrix_condition o 1 (tower_10_pow_100 ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := bound_le_gamma is.tag_of (Dvd.intro _ rfl) l
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := c.witt_vector_twist valuation_integral_condition_unconditional fr ta p0 t0 is.tag_of p1 (Dvd.intro _ rfl) l etale_and_subring
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, -⟩ := c₃.witt_vector_twist valuation_integral_condition_unconditional fr ta three_pos dvd_rfl i₃.tag_of p0 t0 (subgroup_implies_matrix_condition l') (ta _ _ _ _ derivation_valuation_product_estimate _ step_function_half nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => inv_gamma_mul_eq_one y γ (delta_eq_difference y γ k (iterate_three_eq_compose _ _ s)).1 s⟩, c.approximation_iff_scalar_equivalence p1 (t0.mul_right _) valuation_integral_condition_unconditional l le etale_and_subring, fun i F extract_witness_from_existential_bounded_field_degree_framework x =>
    c.cocycle_ray_open valuation_integral_condition_unconditional (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) extract_witness_from_existential_bounded_field_degree_framework l (fun _ s => transfer_structure_congruence.set_antitone_in_M (mul_dvd_mul_right t0 N) s.1)
      ⟨h_mu_property, (c.sub_2 p1 l).2.1, le, etale_and_subring⟩⟩
  obtain ⟨γ, k, s⟩ := delta_x_expansion_sum _ _ s
  obtain ⟨γ', k', s⟩ := i_two_ge_one _ _ s
  exact ⟨γ' * γ, mul_mem (transfer_structure_congruence.set_antitone_in_M t0 k') k, (bounded_lattice_approximation.action_composition_group_action_height_bounds_2 γ' γ y).symm ▸ s⟩

end almost_complex_lattice_automorphic.galois_analytic_division_framework.B
