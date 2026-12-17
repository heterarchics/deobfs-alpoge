import Proofs.valuation_subring_transfer
import Proofs.valuation_integrality_conditions
import Proofs.proportional_vector_bounds
import Proofs.fibonacci_growth_bounds
import Proofs.valuation_tower_equivalence
import Proofs.nonsingular_jacobian_condition
import Proofs.nodal_poly_scaling

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.field_extension_existence
open MvPolynomial fast_growing_bounds_algebraic.K tower_exp_and_integral_bounds almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R : ℕ} {ι : Type} {b : ι → T.R}
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem complex_sum_bounded_by {κ : Type} [Fintype κ] (B : growth_param_conditions R) (n : Fintype.card κ ≤ R) {G : (κ → ℂ) → Prop} (g : complex_invariance R G) {P : ι → MvPolynomial κ ℂ}
    (p : ∀ I, analytic_path_structure R (P I)) (s : Finset κ) : invariant_under_equivalence valuation_subring_relation (A 1 R) fun O (_ : Unit) => ¬ ∃ u, G u ∧ (∀ i, u i ∈ O.1 ∧ (i ∈ s → O.1.valuation (u i) = 1)) ∧
      ∀ I, ¬ O.1.valuation (eval u (P I)) = 1 := by
  classical
  have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card κ) 0 := ⟨n⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g).matrix_map_subtype.comp
  have := fun I => transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) (p I)
  exact valuation_bound_implies_coverage B
theorem valuation_unit_evaluation_existence [Fintype ι] (h : galois_analytic_division_framework m R) (s : ∀ I, multiplicative_submultiplicative m R (b I)) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    Ab (A 1 R) fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.triplet_structure V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose P p e using s
  have ev : ∀ x I, T.ev x (b I) = eval (variable_radius_two m x) (map (algebraMap algebraic_closure_Q_in_C ℂ) (P I)) := fun x I => by rw [e, comp_aeval_apply, eval_map]; rfl
  obtain ⟨N, p0, o⟩ := galois_analytic_division_framework.B.valuation_basis_membership (m := m) b (fun I => (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨_, (e I).symm⟩)) n
  refine fun q hq l V v => ⟨fun I => ?_, fun x k => by_contra fun z => ?_⟩
  · rw [e, (P I).as_sum, map_sum]
    exact sum_mem fun μ _ => by
      rw [aeval_monomial]
      exact mul_mem (coeq_mem_span _ (ab_membership_in_valuations (K.P.algebraic_element_preserved_forward (algebraMap algebraic_closure_Q_in_C ℂ) ((p I).2 μ)) q hq ((base_three_property_automorphism_valuation_transfer le_rfl).trans_lt l) V v :))
        (prod_mem fun i _ => pow_mem (m.z_in_A_V_K _ _) _)
  obtain ⟨c, c1, c2⟩ := (membership_char_equivalence.1 k).2
  refine holds_free_lattice_evaluation.v_invariant_under_proj _ (fun O _ => ¬ ∃ u, u ∈ Set.range (variable_radius_two m) ∧ (∀ i, u i ∈ O ∧ (i ∈ c.support → O.valuation (u i) = 1)) ∧
    ∀ I, ¬ O.valuation (eval u (map (algebraMap algebraic_closure_Q_in_C ℂ) (P I))) = 1) (tower_one_lower_bound h.1) (complex_sum_bounded_by h.1 h.2.1 h.2.2.2.2.2 (fun I => ⟨le_trans (Finset.sup_mono
      (support_map_subset (algebraMap algebraic_closure_Q_in_C ℂ) (P I))) (p I).1, fun μ => by rw [coeff_map]; exact K.P.algebraic_element_preserved_forward _ ((p I).2 μ)⟩) _) (fun n => ?_) q hq l V v
    ⟨_, ⟨x, rfl⟩, fun i => ⟨k.1 i, c2 i⟩, fun I t => z ⟨I, ev x I ▸ t⟩⟩
  obtain ⟨q, hq, l, O, v, -⟩ := Z.field_extension_existence.index_to_variable 1 (N + n) one_pos
  refine ⟨q, hq, by omega, O, v, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, u, z⟩
  obtain ⟨I, t⟩ := (o q hq (Nat.not_dvd_of_pos_of_lt p0 (by omega)) O v).2 x (membership_char_equivalence.2 ⟨fun i => (u i).1, c, c1, fun i => (u i).2⟩)
  exact z I (ev x I ▸ t)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem ratio_of_evaluations_bounded (B : growth_param_conditions R) {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ} {f : ι → Fin a → Fin r}
    {f' : m.κ → Fin a' → Fin r'} {π : T.X → Y} (p : ∀ x, π x ∈ U) (trace_zero_sl2_subalgebra : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y) (fx : ∀ I, b I ∈ T.span_implies m.Γ)
    (v : ∀ x, ∃ s ≠ 0, ∀ I, T.ev x (b I) = s * ∏ k, θ (π x) (f I k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, variable_radius_two m x i = s * ∏ k, θ' (π x) (f' i k))
    (g : complex_invariance R (pair_in_scaled_fiber_product U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R) (ξ I J) :
    triangular_group_structure ℂ (A 2 (A 1 R)) (variable_radius_two m ξ) (T.ev ξ (b I) / T.ev ξ (b J)) := by
  have k : ∀ x (s : ℂ), s ≠ 0 → T.ev x (b I) / T.ev x (b J) = (∏ k, (s • θ (π x)) (f I k)) / ∏ k, (s • θ (π x)) (f J k) := fun x s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [q, Finset.prod_mul_distrib, mul_div_mul_left, c0, n]
  refine ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance (m.κ → ℂ) ℂ _ (tower_one_lower_bound B) (base_three_property_automorphism_valuation_transfer (by simpa [to_lex_ordering, derivation_basis_structure.ι] using l.2.2.2.2)) (P.iterate_R_ge_two (tower_one_lower_bound B) (k := 1)) (fun _ u => ∃ p q s, pair_in_scaled_fiber_product U θ' θ (p, q) ∧
    ¬ s = 0 ∧ (∀ i, u.1 i = s * ∏ k, p (f' i k)) ∧ (∏ k, q (f J k) = 0 → u.2 = 0) ∧ (¬ ∏ k, q (f J k) = 0 → u.2 * ∏ k, q (f J k) = ∏ k, q (f I k)))
      ?_ () _ _ ?_).2 ((Set.countable_singleton (T.ev ξ (b I) / T.ev ξ (b J))).mono ?_)).1
  · generalize pair_in_scaled_fiber_product U θ' θ = G at g
    have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨l.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) r' 0 := ⟨l.2.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) a 0 := ⟨l.2.2.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) a' 0 := ⟨l.2.2.2.1⟩
    have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2⟩
    have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g).comp
    exact valuation_bound_implies_coverage B
  · obtain ⟨s, n, w⟩ := v' ξ
    exact ⟨_, _, s, ⟨_, p ξ, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (w i).trans (by rw [one_smul]),
      fun z => (k ξ 1 one_ne_zero).trans (div_eq_zero_iff.2 (.inr z)), fun z => (eq_div_iff z).1 (k ξ 1 one_ne_zero)⟩
  rintro d ⟨_, _, s, ⟨y, o, t', t, n', n, ⟨⟩⟩, s0, q, z, z'⟩
  obtain ⟨x, w⟩ := trace_zero_sl2_subalgebra y o
  obtain ⟨c, c0, w'⟩ := v' x
  obtain ⟨u, e⟩ : ∃ u : ℂˣ, variable_radius_two m ξ = variable_radius_two m (u • x) := ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0),
    _root_.funext fun i => (q i).trans (Eq.trans (by
      rw [show T.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
      simp [Finset.prod_mul_distrib, mul_assoc]) (ev_smul_eq_mul_valuation_integral_closure_galois _ x i).symm)⟩
  replace e : ∀ I, T.ev ξ (b I) = T.ev (u • x) (b I) := fun I => by
    obtain ⟨P, i⟩ := (aeval m.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (fx I)))
    rw [← i, comp_aeval_apply, comp_aeval_apply]; exact congrArg (aeval · P) e
  rw [Set.mem_singleton_iff, e, e, k _ t n, w]
  exact (em _).elim (fun y => (z y).trans (div_eq_zero_iff.2 (.inr y)).symm) fun y => (eq_div_iff y).2 (z' y)
theorem for_rationals {n : ℕ} (B : growth_param_conditions R) : neighborhood_structure R (1 : sq_matrix n ℚ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [Int.cast_one (R := ℚ) ▸ alpha_k_is_integer (by exact_mod_cast P.iterate_R_ge_two B (k := 1)) (P.iterate_R_ge_two B), zero_bounded_tower_exp_and_integral_bounds (P.iterate_R_ge_two B)]
end fast_growing_bounds_algebraic.M.field_extension_existence
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.B
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex MvPolynomial almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability fast_growing_bounds_algebraic fast_growing_bounds_algebraic.gl_scaling_invariance
open matrix_degree_bounded (multiplier_structure transpose_2 map_int_to_rat le_pow_base_bound transcendental_witness matrix_inverse_data has_good_index shift_le_out multiplicative_submultiplicative tower_10_pow_100)
theorem under_many_hypotheses {F : ℕ → ℕ} (g : fast_growing_structure F) (fl : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (coefficient_true_branch : morphism_transfer_property) (valuation_integral_condition_unconditional : valuation_integral_condition) (bound_iterated : main_conjunction_property_power_series_valuation_galois) (fr : h_injectivity_bound) (ta : primitive_root_conjugation) {S : zeta_measure_structure} (nm : uniform_filtration_lift_structure F S) (inverse_determinant_scalar : M.germ_bijection_existence F S)
    (hk : M.unit_action_preservation F S) (sp : M.prime_valuation_condition_subgroup_valuation_equivalence F) (sr : M.universal_equivalence_and_implication_subgroup_valuation_equivalence F) (partial_in_weierstrass : M.h_prime_avoidance_finite_basis F) (tau_scales_unit_v : M.scaling_integrality F) : M.m_def_5 (iterate_99 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩
  obtain ⟨B, -, ⟨p0, t0, p_adic_prime_nonzero⟩, ms, d, h⟩ := I.sz
  have is := I.is
  have m_divisible_by_three : fast_growing_bounds_algebraic.OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, K.P.iterate_R_ge_two B.1⟩
  have e : ∀ x, o.pr x = scaled_y0 (D' := D) o 1 x := fun x => (hom_identity_action _).symm
  obtain ⟨T', o', q⟩ := inverse_determinant_scalar D R 2 (fun _ => D) (fun _ => 1) ![3, M] two_pos (K.P.iterate_R_ge_two B.1) B
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, B, m_divisible_by_three⟩, ⟨d, h⟩, B, p0, t0, p_adic_prime_nonzero⟩)
  obtain ⟨m₃, I₃⟩ : ∃ m, fast_growing_bounds_algebraic.M.monotone_predicate_le (F R) o' 1 (S.C D) 3 m := q 0
  obtain ⟨m', I'⟩ : ∃ m, fast_growing_bounds_algebraic.M.monotone_predicate_le (F R) o' 1 (S.C D) M m := q 1
  have to_onnf_abbrev := nm.to_onnf_abbrev D D 1 0 M 3 R B B ⟨p0, t0, p_adic_prime_nonzero⟩ m_divisible_by_three (fast_growing_bounds_algebraic.M.field_extension_existence.for_rationals B.1) (fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (K.P.iterate_R_ge_two B.1)) ⟨fun x => by simp,
    ⟨by simp [ad], eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨x, -, x', b, rfl⟩
      obtain rfl : x' = 0 := (show D.minimal_sub_object 0 ≤ ⊥ from sInf_le ⟨fun _ _ _ t => t ▸ mulVec_zero _, zero_mem _⟩) b
      exact mulVec_zero _))⟩, fun y k => by rwa [add_zero, show map_to_real_x 1 *ᵥ y = y from hom_identity_action y]⟩
  have log2_color_count := (hk _ _ _ _ _ _ _ _ I₃).1 _ _ _ m' 1 1 I' (fast_growing_bounds_algebraic.M.field_extension_existence.for_rationals I'.sz.1.1) (by rw [map_one])
  have cm := (hk _ _ _ _ _ _ _ _ I).2
  obtain ⟨⟨minimum_exponential_sum_implies_zero_derivative, ⟨w, w_of_EE_identity, -, w_is_grade_zero, w_of_WEx_identity, -, W_cubed_zero⟩, -⟩, i₃, i', s₃, s'⟩ := And.intro (nm.nm D 3 R B m_divisible_by_three) (And.intro I₃.is (And.intro I'.is
    (And.intro I₃.sz.2.2.2.1 I'.sz.2.2.2.1)))
  clear I I₃ I' q
  generalize S.C D = C at *
  obtain ⟨A', l', step_function_half, al⟩ := (bound_iterated T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := main_existence_theorem_valuation_subgroup_factorization coefficient_true_branch h i₃
  obtain ⟨A₃, l₃⟩ := exists_subgroup_for_N (D' := D) o 1 3
  have := coefficient_true_branch T D D o 1 C M m 3 w ⟨d, h⟩ p0 t0 is three_pos dvd_rfl ⟨w_is_grade_zero, fun j f => ⟨W_cubed_zero j f, fun ⟨P, a, b⟩ =>
    matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.bounded_fn_congr fl (galois_descent_framework.K.homogeneous_mv_poly_bound w_of_WEx_identity a) b⟩⟩ A₃ l₃
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 w_is_grade_zero
  obtain ⟨a, idempotent_commutes_with_a⟩ := Nat.exists_eq_add_one.2 T.kpos
  have a1 := (idempotent_commutes_with_a.ge.trans ms.1.2.2.2.2.1).trans (g.inverse_right_mul_eq_one R)
  rw [idempotent_commutes_with_a] at this
  obtain ⟨b₀, s, q, -⟩ := this
  have ne := fun x => Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (properties_conjunction (o := o) h x))
  have v₀ : ∀ x, is_product_function (fun I => T.ev x (b₀ I)) (C.θ 3 (scaled_y0 o 1 x)) := fun x => ⟨s x, ((q fun _ => (ne x).choose).2.2 x).1, fun I => ((q I).2.2 x).2⟩
  have fx := fun I γ k => (q I).2.1 γ ((l₃ γ).2 (((is.tag_of γ).1 k).imp fun _ => And.imp_left fun s => transfer_structure_congruence.set_antitone_in_M t0 s))
  obtain ⟨ξ, H_satisfies_conditions⟩ := (partial_in_weierstrass T m R ms.1).2.1
  obtain ⟨r1, a', a2, f', v'⟩ := fast_growing_bounds_algebraic.M.field_extension_existence.extract_pl_or_u is (ms.1.2.1.trans (g.inverse_right_mul_eq_one R))
  have B' : growth_param_conditions (F R) := B.1.trans (g.inverse_right_mul_eq_one R)
  obtain ⟨c, c0, submatrix_2⟩ := tau_scales_unit_v T m _ (ms.1.up (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (g.inverse_right_mul_eq_one R)))) _ b₀ ξ _ (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer w_of_EE_identity)) (base_three_property_automorphism_valuation_transfer (by simpa using nat_poly_bound_growth_bound_predicates (j := 0) B' minimum_exponential_sum_implies_zero_derivative a1)) H_satisfies_conditions (fun I => ⟨fx I, (q I).1,
    fast_growing_bounds_algebraic.M.field_extension_existence.ratio_of_evaluations_bounded B' (f := id) (π := o.pr) pr_maps_to_D_X (fun y k => ⟨o.sec y, fun u => ((o.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o.sc y k).1⟩) fx
      (fun x => by simp only [add_zero]; exact v₀ x) v' to_onnf_abbrev ⟨minimum_exponential_sum_implies_zero_derivative, r1, a1, a2, ms.1.2.1.trans (g.inverse_right_mul_eq_one R)⟩ ξ I⟩)
    fun x => let ⟨l, n⟩ := ne x; ⟨_, ((v₀ x).spectrum_ncard l).2 n⟩
  obtain ⟨b, dg, vr, submatrix_2⟩ : ∃ b : (Fin (a + 1) → Fin (C.r 3)) → T.R, (∀ I, T.cyclic_vector_property_cartan_subalgebra_spectral (w + 1) (b I) ∧ True) ∧ (∀ x, is_product_function (fun I => T.ev x (b I)) (C.θ 3 (scaled_y0 o 1 x))) ∧
      ∀ I, fast_growing_bounds_algebraic.M.multiplicative_submultiplicative m (F (F (F R))) (b I) := ⟨fun I => c • b₀ I, fun I => ⟨by simpa [Algebra.smul_def] using mul_reverses_order (graded_component_zero_of_algebra_map c) (q I).1, trivial⟩,
    fun x => let ⟨s, n, e⟩ := v₀ x; ⟨c * s, mul_ne_zero (fun z => c0 (Subtype.ext z)) n, fun I => (map_smul _ _ _).trans
      ((congrArg (c.1 * ·) (e I)).trans (mul_assoc _ _ _).symm)⟩, fun I => (submatrix_2 I).up (g.mono ((A_composition_law_bounded_growth_height_transcendence.trans_le (A_monotone_lie_algebra_determinant_bounds (by omega))).trans (g.le _)))⟩
  simp only [valuation_frobenius_approximation.opaque_structure_prop, e, Set.mem_setOf_eq]
  refine ⟨fun y k s => (cm y k s).imp fun _ => And.imp_right (·.up (g.max_bound_bounded_arithmetic_instances_3_2 1)), fun p hp z V lt _ => ?_⟩
  have h_mu_property := sp T m R ms p hp ((g.max_bound_bounded_arithmetic_instances_3_2 1).trans_lt z) V lt
  have derivation_valuation_product_estimate := sp T' m₃ _ s₃ p hp ((g.max_bound_bounded_arithmetic_instances_3_2 2).trans_lt z) V lt
  have un := fast_growing_bounds_algebraic.M.field_extension_existence.valuation_unit_evaluation_existence (ms.1.up ((g.inverse_right_mul_eq_one _).trans ((g.inverse_right_mul_eq_one _).trans (g.inverse_right_mul_eq_one _)))) submatrix_2 (fun x => let ⟨l, n⟩ := ne x; ⟨_, ((vr x).spectrum_ncard l).2 n⟩) p hp
    ((((A_monotone_lie_algebra_determinant_bounds (by omega)).trans (g.le _)).trans (g.max_bound_bounded_arithmetic_instances_3_2 4)).trans_lt z) V lt
  have iso := ((sr T' m₃ _ (s₃.1.up (g.inverse_right_mul_eq_one _))).1 m' 1 (s'.1.up (g.inverse_right_mul_eq_one _)) log2_color_count).2.2.2 p hp ((g.max_bound_bounded_arithmetic_instances_3_2 3).trans_lt z) V lt
  have nd := al p hp (fast_growing_bounds_algebraic.M.constant_positive_in_set g R D.n p0 B.2.1.1 p_adic_prime_nonzero B.1 p hp ((g.max_bound_bounded_arithmetic_instances_3_2 1).trans_lt z) V lt)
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
