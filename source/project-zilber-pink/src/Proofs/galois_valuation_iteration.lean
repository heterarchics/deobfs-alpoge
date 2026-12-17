import Proofs.fibonacci_growth_bounds
import Proofs.valuation_galois_conjugation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli transcendental_witness has_good_index matrix_inverse_data)
variable {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {C : D'.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} {x : T.X} {g g' : T.G} {γ γ' : gl_int D'.n}
theorem iterate_bound_galois_property {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (sp : fast_growing_bounds_algebraic.M.uniform_good_prime_statement ℱ) : fast_growing_bounds_algebraic.M.prime_valuation_condition_subgroup_valuation_equivalence (fast_growing_bounds_algebraic.iterate_99 ℱ) := fun T m R h =>
  let ⟨π, s, _, _, _, _, k⟩ := sp T m R h
  fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (k _ le_rfl).2 (fun _ _ hp _ a => ⟨hp, _, π, s, (k _ le_rfl).1, a.1⟩) (isomorphism_property_F.max_bound_bounded_arithmetic_instances_3_2 2)
theorem state_machine_galois_automorphism_property (S : zeta_measure_structure) : fast_growing_bounds_algebraic.M.m_def_4 S := by
  rintro D C _ T o m R z₀ rfl σ y y' u N A z k p lv l c
  have is := z₀.is
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := main_conjunction_surjectivity_injectivity_galois T D D o 1 C m z₀.sz.2.2.2.2 is
  have mk := z₀.property_under_scaling
  obtain ⟨Φ, property_embedding_monotone_in_R, frobenius_lift_degree_bound_result, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have twist_unit : ∀ {x x'}, T.projector_pair_structure σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.z_in_gamma_invariant i g (l.le a), frobenius_lift_degree_bound_result]
  have key : ∀ x x' v, C.is_Galois_equivariant_pair σ (scaled_y0 (D' := D) o 1 x) (scaled_y0 (D' := D) o 1 x') v → congruent_mod_n (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.projector_pair_structure σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (relation_M_transitive b (relation_M_symmetric c))
    simpa [unit_trivial_if_ev_invariant fun i => (twist_unit q i).trans (e i).symm] using q
  refine ⟨Φ, property_embedding_monotone_in_R, frobenius_lift_degree_bound_result, fun f r g a => ev_eq_implies_f_eq_f fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := pair_surjectivity_mod zero_ring_subsingleton (T := transfer_from_class C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (k_leq_R_bound x').1
  obtain ⟨x, rfl, -⟩ := bound_iterated _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.tag_of _).1 (inv_mem a)
  have integer_matrix_one : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [ev_smul_eq_mul_valuation_integral_closure_galois, ← twist_unit q i]
  rw [← homogeneous_in_weights (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (relation_M_transitive e c) integer_matrix_one _ (m.mem_B_iff_mem_Galois_and_integral.1 (l.lift_matrix_invariance ⊤ a (valuation_top_membership r))).1, rho_ev_commute, rho_ev_commute]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (unit_product_conjugation γ.mul_inv (relation_M_transitive e c)) (fun i => by rw [ev_rho_action_identity (inv_mem a), ev_rho_action_identity (inv_mem a), integer_matrix_one]) f r).symm
  rw [equiv_relation_under_group_action w, equiv_relation_under_group_action w, hom_group_action_equiv, hom_group_action_equiv]
  exact scaling_preserves_relation_representation_galois_scaled_hom ((zero_ring_subsingleton _ (transfer_from_class C) _ _ _ _ n).2.2.1 γ t).2 t
end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli transcendental_witness has_good_index matrix_inverse_data multiplicative_submultiplicative)
theorem main_theorem_with_many_hypotheses_power_series_valuation_galois {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (fr : h_injectivity_bound) (ta : primitive_root_conjugation) (st : equivariance_valuation_approximation) (commutator_x : main_conjunction_property_power_series_valuation_galois) (triple_y_one_one_y_inv : m_def_4) (trace_zero_sl2_subalgebra : local_valuation_existence)
    (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S) (sg : fast_growing_bounds_algebraic.M.prime_valuation_condition_subgroup_valuation_equivalence ℱ) (ite_choice : fast_growing_bounds_algebraic.M.consequences ℱ) (hk : fast_growing_bounds_algebraic.M.unit_action_preservation ℱ S) : fast_growing_bounds_algebraic.M.m_def_12 (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := isomorphism_property_F.prod_pow_units s₀.1
  have := s₀.2.1.1
  obtain ⟨T, o, m, z₀⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness e₀ s₀ fast_growing_bounds_algebraic.M.compatible_structure_from_base
  have is := z₀.is
  obtain ⟨bound_iterated, k_leq_R_bound, -, -, le_two_pow_T⟩ := commutator_x T D D o 1 C m (from_membership D) is
  obtain ⟨ζ, complex_norm_bound, triple_y_one_one_y_inv⟩ := triple_y_one_one_y_inv T D D o 1 C m (from_membership D) is
  obtain ⟨c, cm, cs⟩ := (ite_choice D R s₀).1
  obtain ⟨x₀, q, xs⟩ := (hk _ T D D o 1 3 m z₀.property_downward).2 c cm cs
  obtain rfl : scaled_y0 (D' := D) o 1 x₀ = c := q
  have r₀ := xs.proportional_entries_from
  refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (sg T m _ z₀.block_diag) (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois xs.scaled_y0 (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F R D.n three_pos))) ?_
  rintro p V hp - ⟨h_mu_property, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := trace_zero_sl2_subalgebra D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, one_point_to_k⟩ : ∃ x, scaled_y0 o 1 x = y ∧ m.rational_point_def algebraic_closure_Q_in_C x ∧ m.triplet_structure V x := by
    obtain ⟨x, rfl, r⟩ := bound_iterated y al.1
    obtain ⟨t, a, b⟩ := simultaneous_valuation_condition (r al) (((k_leq_R_bound x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, homogeneous_in_weights t x, b, a⟩
  refine ⟨insert ζ (s ∪ theta_ratio_finset C 3 (scaled_y0 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := existence_galois_fixed_sequence property_N three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have ev_negation_identity := set_closed_under_mul_representation_galois_scaled_hom a3 (set_closed_under_pow q j)
  have h_nonneg_product_2 := set_closed_under_mul_representation_galois_scaled_hom a3 ev_negation_identity
  obtain ⟨A, lv, l, fintype_index⟩ := le_two_pow_T _ ev_negation_identity.1 (Dvd.intro _ rfl)
  have etale_and_subring := ta T m V p h_mu_property A l (fintype_index p hp ev_negation_identity)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_nonneg_product_2).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, property_embedding_monotone_in_R, frobenius_lift_degree_bound_result, co, mv⟩ := triple_y_one_one_y_inv σ _ _ u₀ _ A (f ζ (by simp) complex_norm_bound) k₀ ev_negation_identity.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (transfer_from_class C).tot _ σ _ _ u₀ h_nonneg_product_2.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := two_relations_factor k k'
  obtain ⟨g, hg⟩ := (commutator_x T D D o 1 C m (from_membership D) is).2.2.1 _ _ (set_member_has_divisor b).choose_spec
  have a := (is.tag_of g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (sigma_mu_in_BX hg x ▸ k') (relation_M_transitive c' c₀) fun i => (ev_rho_action_identity a i).trans (f _ (by simp) (ev_is_algebraic_dense_approximation_module_transfer r _)).symm
  have := unit_in_set_implies_coprime (gamma_membership_divisibility_set lv hg ((fr T m V p h_mu_property A).1 l.op l.le etale_and_subring g a x ⟨one_point_to_k.smul a, one_point_to_k, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (ev_is_algebraic_dense_approximation_module_transfer r b) (ev_maps_into_valuation one_point_to_k.1 t)) ((st T m V p h_mu_property A σ Φ x₀ l etale_and_subring property_embedding_monotone_in_R i frobenius_lift_degree_bound_result co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (ev_is_algebraic_dense_approximation_module_transfer r₀ _)).symm) b t).2.2 _ (one_point_to_k.smul a))
    rwa [map_sub (T.ev _), m1 b (m.mem_B_iff_mem_Galois_and_integral.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_derivation_result : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (divisor_index_coprime_equiv (galois_equivariant_pair_implies_approx_sequence k) h_nonneg_product_2.1 h_derivation_result).2 (right_factor_coprime (approx_cong_of_dvd (Dvd.intro_left _ rfl) this) (approx_cong_of_dvd h_derivation_result (relation_M_transitive (relation_M_symmetric (e _ h_nonneg_product_2.1)) (relation_M_transitive c' c₀))))
theorem theorem_with_fewer_hypotheses {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (monomial_to_poly : conjugate_symmetry_step) (sp : fast_growing_bounds_algebraic.M.m_def_10 ℱ S) : fast_growing_bounds_algebraic.M.m_def_6 (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := isomorphism_property_F.prod_pow_units s₀.1
  obtain ⟨q, _, q0, sp⟩ := sp D C R e₀ s₀
  have ev_negation_identity := Nat.mul_pos three_pos q0
  have := isomorphism_property_F.mul (ℱ R) (a := 3) (c := q)
  refine ⟨3 * q, by omega, ev_negation_identity, fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois sp fun p V hp _ sp h s y un => by_contra fun upper_triangular_forces_zero_column => ?_⟩
  obtain ⟨k, _, hk⟩ := pair_action_identity (insert (C.ζ 3) s)
  obtain ⟨π, conditional_select, p0, p1, hπ⟩ := equiv_extension_preserves_injectivity hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, polynomial_data_structure C y → valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, submodule_extension_structure V C (3 * q) (insert (C.ζ 3) s) y → ¬ has_good_index (p := p) ⟨V, h⟩ C y → valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u upper_triangular_forces_zero_column dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => upper_triangular_forces_zero_column ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.div_p_in_V k (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => theta_ratio_preserved_under_sigma three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u upper_triangular_forces_zero_column dp
      obtain ⟨α, b, k, fourier_transform_sum_b_identity, le, make_tuple⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (transfer_property_under_alpha property_N monomial_to_poly k ev_negation_identity (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (divisor_index_coprime_equiv (galois_equivariant_pair_implies_approx_sequence m) (pow_pos ev_negation_identity 2) d).2 (approx_cong_of_dvd d (c 2))) (mt make_tuple upper_triangular_forces_zero_column) fourier_transform_sum_b_identity) 2)
  obtain ⟨j, n, w⟩ := exists_index_with_bounded_ratios V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.Z_F_family y un.1.1
  have dp : valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := valuation_power_decay hp V h (al _ _ un.1 dp) (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k conditional_select) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (property_monotone_finset (Finset.subset_insert _ _) un) upper_triangular_forces_zero_column dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))
end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli transcendental_witness has_good_index matrix_inverse_data multiplicative_submultiplicative chain_and_tails_property mellin_transform_zeta)
variable {T : structure_equiv_lift} {D D' E : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m m' : T.main_structure_graded_algebra_evaluation_complex} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}
theorem theorem_with_all_hypotheses {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (p_lifts_to_ring : trivial_stabilizer_condition) (fr : h_injectivity_bound) (ta : primitive_root_conjugation) (bv : group_element_valuation_transfer_power_series_valuation_galois) (h2 : equivalence_under_conjugation_subgroup_valuation_equivalence) (commutator_x : main_conjunction_property_power_series_valuation_galois)
    (k_leq_R_bound : valuation_equivalence_property) (monomial_to_poly : conjugate_symmetry_step) (trace_zero_sl2_subalgebra : local_valuation_existence) (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.germ_bijection_existence ℱ S) (d1 : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S) (sg : fast_growing_bounds_algebraic.M.prime_valuation_condition_subgroup_valuation_equivalence ℱ) (valuation_prime_not_dvd : fast_growing_bounds_algebraic.M.m_def_12 ℱ S) (dl : fast_growing_bounds_algebraic.M.m_def_6 ℱ S) : fast_growing_bounds_algebraic.M.is_valid_section (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  classical
  intro D D' R s₀ s₁
  have := isomorphism_property_F.prod_pow_units s₀.1
  have := s₀.2.1.1
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ D D' : data_bundle_almost_complex_lattice_automorphic, fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D R → fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D' R → fast_growing_bounds_algebraic.Ab (ℱ (ℱ R)) fun p V => ∀ h d α y, multiplier_structure D D' d α → polynomial_data_structure (S.C D) y → has_good_index (p := p) ⟨V, h⟩ (S.C D) y →
      has_good_index (p := p) ⟨V, h⟩ (S.C D') (transpose_2 α y) := fun D D' s₀ s₁ => by
    have := s₀.2.1.1
    obtain ⟨Q, _, q, k⟩ := dl D' _ R rfl s₁
    refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (valuation_prime_not_dvd D _ R rfl s₀) (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois k (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F (ℱ R) D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have two_pow_le_ack_three := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ theta_ratio_finset (S.C D) (3 * d ^ 2) y)) _ (transfer_property_under_alpha property_N monomial_to_poly e q (Finset.mem_insert_self _ _)
      (property_monotone_finset (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := existence_galois_fixed_sequence property_N two_pow_le_ack_three (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact relation_M_transitive (same_relation_implies_coprime_ratio p_lifts_to_ring n' n two_pow_le_ack_three) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, multiplier_structure D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : transcendental_witness p) {N}, hypothesis_structure_nonzero_weights m v.V p →
      N ∈ admissible_moduli D'.n p → 3 ∣ N → ∃ A, filtration_pair o α N A ∧ m.OpSubgroupStructure A ∧ m.frame_structure_pade_approximation_main v.V A ∧ ∀ x x', multiplicative_submultiplicative v C N 0 (scaled_y0 o α x) (scaled_y0 o α x') ↔
        ∃ s s' : ℂˣ, m.congruent_mod_n v.V A (s • x) (s' • x') := fun h is p v N h_mu_property al t =>
    let ⟨A, a, b, c⟩ := (commutator_x _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ h_mu_property A b (c p h_mu_property.1 al)
    ⟨A, a, b, e, k_leq_R_bound _ _ _ _ _ _ _ h is p v N A h_mu_property al.1 t a e⟩
  have t1 : fast_growing_bounds_algebraic.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ M ∈ admissible_moduli D.n p, chain_and_tails_property (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, z₀⟩ := d1.iterated_power_tower_bounded_height_finiteness rfl s₀ fast_growing_bounds_algebraic.M.compatible_structure_from_base
    have is := z₀.is
    obtain ⟨c1, -, abs_le_one_cases, -⟩ := commutator_x T D D o 1 _ m (from_membership D) is
    refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (sg T m _ z₀.sz.2.2.2.1) (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F R D.n three_pos)) fun p V _ _ ⟨h_mu_property, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (from_membership D) is ⟨V, h⟩ h_mu_property a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.tag_of g).symm
    obtain ⟨A, l, n, etale_and_subring, k⟩ := lv (from_membership D) is ⟨V, h⟩ h_mu_property (set_closed_under_mul_representation_galois_scaled_hom a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, matrix_degree_bounded.le_pow_base_bound (map_int_to_rat γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p h_mu_property A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.tag_of g).1 a
      exact ⟨γ, b, sigma_mu_in_BX e x ▸ (k _ _).2 ⟨s, s', T.mapped_G_satisfies_condition g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := abs_le_one_cases _ _ (set_member_has_divisor a).choose_spec
      have b := (is.tag_of g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((sigma_mu_in_BX e x).symm ▸ sp)
      exact gamma_membership_divisibility_set l e ((fr T m V p h_mu_property A).1 n.op n.le etale_and_subring g b _ (relation_group_action_transfer n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : fast_growing_bounds_algebraic.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → has_good_index (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, _, q, k⟩ := dl D _ R rfl s₀
    exact fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois k (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F (ℱ R) D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := trace_zero_sl2_subalgebra D (S.C D) y p ⟨V, h⟩ (((field_special_element_in_closure D).2.1 y i).2 z) hp; a h s y (u Q b)
  have sum_bounded_by_next_growth : fast_growing_bounds_algebraic.Ab (ℱ (ℱ R)) fun p V => ∀ h d α, multiplier_structure D D' d α → (∀ y, has_good_index (p := p) ⟨V, h⟩ (S.C D) y → has_good_index (p := p) ⟨V, h⟩ (S.C D') (transpose_2 α y)) ∧
      ∀ M ∈ admissible_moduli D.n p, d ∈ admissible_moduli D.n p → ∀ y y', multiplicative_submultiplicative (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        multiplicative_submultiplicative (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (transpose_2 α y) (transpose_2 α y') := by
    by_cases ex : ∃ α d, multiplier_structure D D' d α
    swap
    · exact fast_growing_bounds_algebraic.M.universal_implies_predicate fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : data_bundle_almost_complex_lattice_automorphic, algebraic_structure_data_centralizer_adjoin_approximation E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := inverse_determinant_scalar D R 2 (fun i => (P i).1) (fun i => (P i).2) (fun _ => 3) two_pos (by omega) s₀
      (Fin.forall_fin_two.2 ⟨⟨from_membership D, s₀, fast_growing_bounds_algebraic.M.compatible_structure_from_base⟩, h₀, s₁, fast_growing_bounds_algebraic.M.compatible_structure_from_base⟩)
    obtain ⟨m, z₀⟩ : ∃ m, fast_growing_bounds_algebraic.M.monotone_predicate_le (ℱ R) o 1 (S.C D) 3 m := k 0
    obtain ⟨m', z₁⟩ : ∃ m, fast_growing_bounds_algebraic.M.monotone_predicate_le (ℱ R) o α₀ (S.C D') 3 m := k 1
    clear k P
    have is := z₀.is
    have is' := z₁.is
    obtain ⟨c1, c2, -⟩ := commutator_x T D D o 1 _ m (from_membership D) is
    obtain ⟨-, s2_computable, -⟩ := commutator_x T D D' o α₀ _ m' h₀ is'
    refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (sg T m _ z₀.sz.2.2.2.1) (sg T m' _ z₁.sz.2.2.2.1)) (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (extract_witness_from_existential_bounded_field_degree_framework D D' s₀ s₁) (extract_witness_from_existential_bounded_field_degree_framework D' D s₁ s₀)) (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F R D.n three_pos)))
      fun p V _ _ ⟨⟨h_mu_property, derivation_valuation_product_estimate⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := scaled_hom_has_inverse h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := scaled_hom_has_inverse k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (mul_integral_extension_automorphism_3 k k₀)
    have e1 : α₀ * o.mat g = α * (1 : sq_matrix D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : sq_matrix D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g h_mu_property fun x r a => ((s2_computable _).2.2.2 p ⟨V, h⟩).2 ((equiv_relation_under_group_action e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ derivation_valuation_product_estimate fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((equiv_relation_under_group_action e2 x).symm ▸ f' h d β _ k' ((s2_computable x).2.1 r)
      (((s2_computable x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.triplet_structure V (s • x)) ↔ ∃ s : ℂˣ, m'.triplet_structure V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.mapped_G_satisfies_condition g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.mapped_G_satisfies_condition, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact equiv_relation_under_group_action e1 x ▸ ((s2_computable _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (scaled_hom_implies_lattice_hom k).2.1
    obtain ⟨A, l, n1, etale_and_subring, i_two_ge_one⟩ := lv (from_membership D) is ⟨V, h⟩ h_mu_property (set_closed_under_mul_representation_galois_scaled_hom (set_closed_under_mul_representation_galois_scaled_hom a3 al) (set_closed_under_pow ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', shift_two, -, inv_gamma_mul_eq_one⟩ := lv h₀ is' ⟨V, h⟩ derivation_valuation_product_estimate (n ▸ set_closed_under_mul_representation_galois_scaled_hom a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', degree_triple, et', -⟩ := lv h₀ is' ⟨V, h⟩ derivation_valuation_product_estimate (n ▸ set_closed_under_mul_representation_galois_scaled_hom a3 (set_closed_under_pow ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (i_two_ge_one x x').1 sp
    rw [← equiv_relation_under_group_action e1, ← equiv_relation_under_group_action e1]
    refine (inv_gamma_mul_eq_one _ _).2 ⟨s, s', ?_⟩
    rw [← T.mapped_G_satisfies_condition, ← T.mapped_G_satisfies_condition]
    exact conjugation_preserves_relation_power_series_valuation_galois (h2 T m m' V p g A B o.can.1 h_mu_property derivation_valuation_product_estimate n1.le degree_triple.le etale_and_subring et' (fun a r => shift_two.le (conjugation_from_matrix_factorization e1 k l l' a r))
      (by simpa only [inv_inv] using conjugation_from_matrix_factorization e2 k' l'' is.tag_of) q) (conjugation_from_matrix_factorization e1 k l l') c
  refine fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.ab_iff_val_membership (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois t1 (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois t2 sum_bounded_by_next_growth))) fun p v hp ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ?_
  exact ⟨fun M al => ⟨bound_iterated v.lt M al, fun d ad α y y' k => (card_le_two_pow_T v.lt d α k).2 M al ad y y'⟩, fun d α y k => (card_le_two_pow_T v.lt d α k).1 y, k_leq_R_bound v.lt⟩
end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
