import Proofs.galois_alg_closed_transfer
import Proofs.maximal_subgroup_existence
import Proofs.algebraic_ratio_bounds
import Proofs.galois_orbit_membership_2
import Proofs.analytic_derivations_independence
import Proofs.lie_algebra_closure_action
import Proofs.subgroup_span_decomposition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.prime_ideal_covering_property
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence Set
open matrix_quadratic_form_bounds.F (theta_specialization)
variable {D : data_bundle_almost_complex_lattice_automorphic} {U V W : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ}

def bounded_degree_growth_bounded_degree_galois_centralizer (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∃ c : ℕ, ∀ y k, (S.C D).monotone_predicate_le k y → D.matrix_entrywise_bounded_analytic y → ∃ N, D.bound_predicate y N ∧ N ≤ (finrank ℚ k + 2) ^ c

theorem meet_bound_under_inclusion (h : D.compatible_tau_lie U y) (h' : D.compatible_tau_lie V y) (l : V ≤ U) (m : D.product_height U y ≤ D.product_height V y) : real_span_lie U ⊓ D.pp y ≤ real_span_lie V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 l)) (by rw [finrank_meet_eq_double_dim h, finrank_meet_eq_double_dim h']; omega)).ge.trans inf_le_left
theorem interpolation_le_upper (h : D.compatible_tau_lie U y) (t : D.stewart_theorem_identity V y) (l : V ≤ U) (m : D.product_height U y ≤ D.product_height V y) : V ≤ commutator_set D U V := by
  have p := meet_bound_under_inclusion h t.1 l m
  have i : ∀ v, v ∈ commutator_set D U V ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ v ∈ V := fun v => by simp [commutator_set, Submodule.mem_iInf]
  refine (t.2 (V ⊓ commutator_set D U V) (fun a a1 b bound_iterated => ⟨t.1.2.1 a a1.1 b bound_iterated.1, (i _).2 fun u c => ?_⟩) fun w a =>
    real_span_inf.ge ⟨a.1, toR_mem_span_toR.2 fun φ => (i _).2 fun u c => ?_⟩).trans inf_le_right
  · rw [twisted_discriminant]
    exact add_mem (t.1.2.1 _ ((i a).1 a1.2 u c) b bound_iterated.1) (t.1.2.1 a a1.1 _ ((i b).1 bound_iterated.2 u c))
  · rw [← qlinear_map_matrix_vecMul_commute, ← ad_real_commutes_with_coe]
    have n := ad_real_span_closure h.2.2 _ (h.2.2 u c)
    obtain ⟨a1, w, rfl : ad D.L ℝ y *ᵥ w = _⟩ := a
    have z : ad D.L ℝ (int_to_rat_coe u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ int_to_rat_coe u) *ᵥ y = 0 := by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_add, ad_y_squared_neg_one h.1 (x := ad D.L ℝ y *ᵥ int_to_rat_coe u) ⟨_, rfl⟩, add_neg_cancel, neg_zero]
    have j := twisted_discriminant (L := D.L) (int_to_rat_coe u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ int_to_rat_coe u) y w
    rw [z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_add] at j
    have k := p ⟨sub_implies_lie_sub h.2.1 _ (add_mem (coe_mem_real_span c) n) _ (real_span_mono.2 l a1), _, j.symm⟩
    rw [Lie.commutator_x, ad_additive_adjoint_structure_constants, add_mulVec] at k
    exact toR_mem_span_toR.1 ((add_mem_cancel_right (sub_implies_lie_sub t.1.2.1 _ (p ⟨n, _, rfl⟩) _ a1)).1 k) φ
theorem neighborhood_ordering_transitivity (le_H_plus_one_times_pi : F.gram_matrix_determinant) (h : D.compatible_tau_lie U y) (t : D.stewart_theorem_identity V y) (l : V ≤ U) (m : D.product_height U y ≤ D.product_height V y) (h' : D.compatible_tau_lie U x)
    (t' : D.stewart_theorem_identity W x) (l' : W ≤ U) : W ≤ V := by
  have ir := ad_real_span_pair_closure (L := D.L) (U := U) (V := V) (W := real_span_lie V) fun u a v b =>
    coe_mem_real_span ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (interpolation_le_upper h t l m b) u) a)
  have n : D.compatible_tau_lie V x := ⟨h'.1, t.1.2.1, fun v b => by
    obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D U x h').2.2.1
    have := mem_span_iff_ad_zero.1 a2 _ (coe_mem_real_span (l b))
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (coe_mem_real_span b)⟩
  exact t'.2 V t.1.2.1 ((inf_le_inf_right _ (real_span_mono.2 l')).trans (meet_bound_under_inclusion h' n l ((maximizer_dominates h h'.1).trans (m.trans (maximizer_dominates n h.1)))))
theorem orbit_closure_translation_invariant {Γ : Subgroup (gl_int D.n)} {γ} (g : γ ∈ Γ) (S : Set (vec_2 D.n ℝ)) : jet_universe_contains_special_set Γ (multiplicative_action_instance γ '' S) = jet_universe_contains_special_set Γ S := Subset.antisymm
  (by rintro _ ⟨δ, a, _, ⟨z, b, rfl⟩, rfl⟩; exact ⟨δ * γ, mul_mem a g, z, b, (bounded_lattice_approximation.action_composition_group_action_height_bounds_2 _ _ _).symm⟩)
  (by rintro _ ⟨δ, a, z, b, rfl⟩; exact ⟨δ * γ⁻¹, mul_mem a (inv_mem g), _, ⟨z, b, rfl⟩, by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩)
theorem group_action_closure_membership {Γ : Subgroup (gl_int D.n)} {γ} (g : γ ∈ Γ) {S : Set (vec_2 D.n ℝ)} (h : x ∈ jet_universe_contains_special_set Γ S) : multiplicative_action_instance γ x ∈ jet_universe_contains_special_set Γ S :=
  let ⟨δ, a, z, b, e⟩ := h; ⟨γ * δ, mul_mem g a, z, b, by rw [bounded_lattice_approximation.action_composition_group_action_height_bounds_2, e]⟩
theorem exists_compatible_neighborhood (lv : F.theta_abelian_variety_heights) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (h : D.compatible_tau_lie U y) (a : x ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y)) : ∃ V, D.compatible_tau_lie V x ∧
    jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set V x) = jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y) ∧ (D.stewart_theorem_identity U y → D.stewart_theorem_identity V x) ∧ ∀ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N → D.valuation_divisibility_property_bounded_integer_matrix_constructions V N := by
  obtain ⟨γ, g, z, b, rfl⟩ := a
  have property_N := (((lv D 3).1 γ).1 g).1
  obtain ⟨c1, c2, -⟩ := bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank property_N (maximizer_neighborhood_membership h b)
  refine ⟨_, c1, by rw [← c2, orbit_closure_translation_invariant g, bounded_lattice_approximation.equivalence_of_members b.2], fun t => ?_, fun N => bounded_lattice_approximation.map_preserves_dependence property_N⟩
  have := (action_preserves_subspace_and_rank D D _ U z ((lv D 3).2 γ property_N) (maximizer_neighborhood_membership h b)).2.2.2.2 (((field_descent_valuation_3 D U y).2 t).1 z b)
  rwa [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at this
theorem bounded_property_under_containment {t} (h : D.compatible_tau_lie U y) (a : D.good_sequence_properties V y) (l : U ≤ V) (m : D.product_height V y ≤ D.product_height U y) (p : root_data_structure D U t y) : D.matrix_entrywise_bounded_analytic y := by
  refine (membership_characterization_simultaneous_diagonalization_lie h.1).2 (eq_bot_iff.2 fun w b => neg_eq_zero.1 ?_)
  have c := (p_adic_density_averaging.membership_iff_algebraic_bounds_and_galois_orbit_estimates h.1).2 (p.2 _ p.1 (ad_self_zero _))
  have : ad D.L ℝ y *ᵥ w = 0 := ad_real_span_closure (W := ⊥) (U := U ⊓ D.minimal_sub_object y) (fun z e => p.2 z e.1 (mem_iff_ad_zero.1 c z e.2)) w
    (real_span_inf.ge ⟨meet_bound_under_inclusion (strong_implies_weak_condition a) h l m ⟨real_span_mono.2 (sInf_le a.2) b.1, b.2⟩, b.1⟩)
  rw [← ad_y_squared_neg_one h.1 b.2, this, mulVec_zero]

theorem degree_bounded_approximation (re : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (m0 : galois_analytic_division_framework) (pt : exists_norm_bounding_vector) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (sum_bounded_by_next_growth : irreducible_triple_structure) (opaque_implication_3 : diophantine_approximation_and_covering) (C : D.galois_descent_data_approximation_admissibility) (X : ℕ) :
    ∃ c : ℕ, ∀ y₀ k, C.monotone_predicate_le k y₀ → ∃ γ ∈ D.tag_of 3, ∀ U, D.stewart_theorem_identity U (multiplicative_action_instance γ y₀) → D.valuation_divisibility_property_bounded_integer_matrix_constructions U X → ∃ y₁ ∈ D.shifted_set U (multiplicative_action_instance γ y₀), ∃ t k₁,
      root_data_structure D U t y₁ ∧ C.monotone_predicate_le k₁ y₁ ∧ finrank ℚ k₁ ≤ finrank ℚ k * c := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose A monomial_inverse_map using fun P => monomial_inverse_map D P c c0
  choose κ sum_bounded_by_next_growth using fun P P' => sum_bounded_by_next_growth D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := p_adic_density_averaging.monotone_cyclotomic_field_height_bounds D t
  refine ⟨PP.sup fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P', fun y₀ k hk => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk.1
  replace hk := (opaque_implication_3 D _ k y₀ hk).1 γ hγ
  refine ⟨γ, hγ, fun U sc_inv_lam_pow_c de => ?_⟩
  generalize multiplicative_action_instance γ y₀ = y at *
  obtain ⟨v, boolean_component_weight, predicate_from_base_condition⟩ := monomial_inverse_map P U y X hr sc_inv_lam_pow_c.1 de
  obtain ⟨y₁, w, linear_form_in_ideal⟩ := t1 D t U y X v pt sc_inv_lam_pow_c.1 ⟨de.1, predicate_from_base_condition⟩
  choose Q box_theta_transform hQ using fun P' => sum_bounded_by_next_growth P P' y U X (B * ⌈A P * X ^ 2⌉₊ ^ 2) hr sc_inv_lam_pow_c de
  have tr := hB v ⌈A P * X ^ 2⌉₊ fun p q => by exact_mod_cast (boolean_component_weight p q).trans (Nat.le_ceil _)
  obtain ⟨k₁, i₁, d₁⟩ := (opaque_implication_3 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (opaque_implication_3 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := t2 D _ σ y u U _ y₁ mk sc_inv_lam_pow_c w linear_form_in_ideal
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (a_le_t_minus_invR_times_J_with_Q ▸ tr) r'⟩, _,
      ((m0 D (transfer_from_class C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  exact ⟨y₁, w, _, k₁, linear_form_in_ideal, i₁, d₁.trans (Nat.mul_le_mul_left _ ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun P' _ => box_theta_transform P')).trans (Finset.le_sup 
      (f := fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P') hP)))⟩
theorem infl_bound_via {a b d e : ℕ} (d0 : 0 < d) (c : ℕ) : (a * d ^ e + b) ^ c ≤ (a + b) ^ c * d ^ (e * c) := by
  rw [pow_mul, ← mul_pow, add_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos d0 e)) _) c

def finite_quotient_property (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ V, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization ((S.C D).θ 3)) V → {Q | algebraic_structure_data_centralizer_adjoin_approximation D.is_toric_image_set V Q}.Finite
theorem main_finiteness_result_bounded_degree_galois_centralizer (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (two_pow_le_ack_three : matrix_quadratic_form_bounds.F.gaussian_sum_period_domain) (a0 : finite_set_under_growth_bound) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber)
    (field_descent_valuation_3 : F.field_descent_valuation) (lie_algebra_decomp : F.axiom_dimension_formula) (action_preserves_subspace_and_rank : F.axiom_equivariance) (field_special_element_in_closure : F.special_element_in_closure) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (t0 : F.spec_condition_b) (re : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (al : master_axioms)
    (galois_span : spectral_data_statement) (sc : sl2_decomposition_existence) (w_is_grade_zero : G.irreducible_component_condition) (ge : G.finite_chart_decomposition) (m0 : galois_analytic_division_framework) (pt : exists_norm_bounding_vector) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (sum_bounded_by_next_growth : irreducible_triple_structure) (opaque_implication_3 : diophantine_approximation_and_covering) (implies_four_properties : polynomial_pairing)
    (implies_conjunction_of_properties : polynomial_nor_bound) (S : zeta_measure_structure) (cast_to_complex : bounded_degree_growth_bounded_degree_galois_centralizer S D) : finite_quotient_property S D := fun V v => by
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨s1, s2⟩ := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  replace al := al D 3 _ _ _ three_pos dvd_rfl B
  obtain ⟨𝒰, f, ge⟩ := ge D 3 _ _ _ three_pos dvd_rfl B V v
  have f' := f.biUnion (t := fun U => {W | ∃ y, D.compatible_tau_lie U y ∧ W ≤ U ∧ D.stewart_theorem_identity W y ∧ D.product_height U y ≤ D.product_height W y}) fun U _ =>
    Set.Subsingleton.finite fun W ⟨x, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ W' ⟨y, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ =>
      (neighborhood_ordering_transitivity le_H_plus_one_times_pi bound_iterated card_le_two_pow_T k_leq_R_bound block_matrix_assembly a1 a3 a2).antisymm (neighborhood_ordering_transitivity le_H_plus_one_times_pi a1 a3 a2 a_le_t_minus_invR_times_J_with_Q bound_iterated card_le_two_pow_T k_leq_R_bound)
  choose! X hX using fun (W : nat_le_mul_class D.n) (h : ∃ y, D.compatible_tau_lie W y) => (le_H_plus_one_times_pi D W _ h.choose_spec).1
  choose c pd using degree_bounded_approximation re monomial_inverse_map m0 pt t1 t2 sum_bounded_by_next_growth opaque_implication_3 (S.C D)
  obtain ⟨M, hM⟩ := (f'.image fun W => X W + c (X W)).bddAbove
  obtain ⟨e, fl⟩ := p_adic_density_averaging.pair_action_identity (κ := Fin ((S.C D).r 3)) hζ
  obtain ⟨c₁, cast_to_complex⟩ := cast_to_complex
  obtain ⟨c₂, implies_conjunction_of_properties⟩ := implies_conjunction_of_properties D
  refine a0 _ _ _ _ _ _ _ _ _ B.model (sc S D) (galois_span D _ _ _ B) V v.1
    ⟨((e * M + 2) ^ c₁ + (M + 2)) ^ c₂, 1 * c₁ * c₂, fun Q q d x hx g => ?_⟩
  obtain ⟨U₂, y₂, h_u2_exists, e₂⟩ := (s1 Q).1 q.1.1
  have ws : G.exists_bounded_solution_with_divisibility D 3 Q := ⟨U₂, y₂, strong_implies_weak_condition h_u2_exists, e₂⟩
  obtain ⟨U, u, y, n, i⟩ := ge Q (maximal_subset_satisfies_property n1 (proj_second_component _ _ _ _ _ B.model).1 (w_is_grade_zero D 3 _ _ _ three_pos dvd_rfl B).1 ⟨⟨ws, q.1.2⟩, by
    rintro _ ⟨⟨U, y, n, rfl⟩, t⟩ l
    obtain ⟨z, integer_matrix_one, total_scale⟩ := closure_nonempty_iff.1 ⟨_, (field_special_element_in_closure D).2.2 U₂ y₂ h_u2_exists⟩
    obtain ⟨W, n', e', -⟩ := exists_compatible_neighborhood lv field_descent_valuation_3 action_preserves_subspace_and_rank n (l (e₂.ge (bounded_lattice_approximation.subset_of_saturation _ _ integer_matrix_one)))
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := (lie_algebra_decomp D W z).2 n'
    rw [((field_special_element_in_closure D).2.1 z integer_matrix_one.1).1 total_scale] at matrix_left_inverse
    exact q.2 ⟨(s1 _).2 ⟨_, z, matrix_right_inverse, by rw [← e', ((galois_gl_finite_fiber_3 D W z n').2.1 _ (strong_implies_weak_condition matrix_right_inverse) fun w a =>
      ⟨a.1, real_span_mono.2 le_sup_left a.2⟩).2   (by omega)]⟩, t⟩ l⟩)
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := (field_descent_valuation_3 D U y).1 n
  have modular_e4 : Q = jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set W y) := W_cubed_zero ▸ i.1.2.antisymm (i.2 ⟨ws, subset_rfl⟩)
  have hm : X W + c (X W) ≤ M := hM ⟨W, mem_biUnion u ⟨y, n, w_of_EE_identity, w_of_WEx_identity, ((galois_gl_finite_fiber_3 D U y n).2.1 W w_of_WEx_identity.1 W_cubed_zero.ge).1⟩, rfl⟩
  obtain ⟨d0, k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, seminorm_vanishes_on_j⟩ := fl d _ g
  obtain ⟨γ, hγ, pd⟩ := pd (X W) x k ⟨(automorphic_forms.complex_factorization.separation_iff_pointwise.1 v.1).1 (q.1.2 hx), matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩
  obtain ⟨W', n', e', sc_inv_lam_pow_c, de⟩ := exists_compatible_neighborhood lv field_descent_valuation_3 action_preserves_subspace_and_rank w_of_WEx_identity.1 (group_action_closure_membership hγ (modular_e4.le hx))
  replace sc_inv_lam_pow_c := sc_inv_lam_pow_c w_of_WEx_identity
  replace de := de _ (hX W ⟨y, w_of_WEx_identity.1⟩)
  obtain ⟨y₁, a1, t, k₁, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := pd W' sc_inv_lam_pow_c de
  generalize multiplicative_action_instance γ x = x' at *
  rw [← modular_e4] at e'
  obtain ⟨δ, hδ, block_extract_lower_right⟩ := (derive_transcendence_axioms_from_chain D U₂ y₂ (strong_implies_weak_condition h_u2_exists)).2 3 W' x' n' ((bounded_lattice_approximation.subset_of_saturation _ _).trans (e'.trans e₂).le)
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank (((lv D 3).1 δ).1 hδ).1 (strong_implies_weak_condition h_u2_exists)
  rw [k_leq_R_bound] at block_extract_lower_right
  have le := ((field_descent_valuation_3 D W' x').2 sc_inv_lam_pow_c).2.2 _ _ bound_iterated block_extract_lower_right
  have coset_membership := fun z (a : z ∈ D.shifted_set W' x') => ((lie_algebra_decomp D _ _).1 ⟨bound_iterated.1, bound_iterated.2.1, bounded_lattice_approximation.span_membership_under_map h_u2_exists.2.2⟩).1 z (block_extract_lower_right a)
  have m₃ := fun z (a : z ∈ D.shifted_set W' x') => (((galois_gl_finite_fiber_3 D _ _ bound_iterated).1 z (block_extract_lower_right a)).2.trans card_le_two_pow_T).trans (al _ _ (strong_implies_weak_condition h_u2_exists)).2.symm
  rw [← e₂] at m₃
  obtain ⟨N₁, c1, c2⟩ := cast_to_complex y₁ k₁ a3 (bounded_property_under_containment (maximizer_neighborhood_membership n' a1) (coset_membership _ a1) le (by
    rw [m₃ _ a1, ((galois_gl_finite_fiber_3 D _ _ n').1 _ a1).2, ← (al _ _ n').2, e']) a2)
  obtain ⟨p, p1, -, p2⟩ := gen p2 two_pow_le_ack_three B.model (sc S D) countable_alg_closed q.1.1
  obtain ⟨β, hβ, p₀, two_pow_le_ack_three, rfl⟩ := e'.ge p1
  have e₀ : D.neighborhood_set_construction p₀ = Q := ((s2 p₀ two_pow_le_ack_three.1).1.2 ⟨q.1.1, e'.le (bounded_lattice_approximation.subset_of_saturation _ _ two_pow_le_ack_three)⟩).antisymm (p2.ge.trans
    ((s2 _ ((automorphic_forms.complex_factorization.separation_iff_pointwise.1 v.1).1 (q.1.2 p1))).1.2 ⟨(s2 p₀ two_pow_le_ack_three.1).1.1.1, group_action_closure_membership hβ (s2 p₀ two_pow_le_ack_three.1).1.1.2⟩))
  obtain ⟨N, abs_le_one_cases, main_result_step_three⟩ := implies_conjunction_of_properties W' p₀ y₁ _ N₁ (maximizer_neighborhood_membership n' two_pow_le_ack_three) ((((field_descent_valuation_3 D W' x').2 sc_inv_lam_pow_c).1 p₀ two_pow_le_ack_three).2 _ (projection_satisfies_relation two_pow_le_ack_three.1).2.1
    ((inf_le_inf_right _ (real_span_mono.2 le)).trans (meet_bound_under_inclusion (strong_implies_weak_condition (coset_membership _ two_pow_le_ack_three)) (strong_implies_weak_condition (projection_satisfies_relation two_pow_le_ack_three.1)) (sInf_le (coset_membership _ two_pow_le_ack_three).2)
      (by rw [m₃ _ two_pow_le_ack_three, ← e₀]; exact (s2 p₀ two_pow_le_ack_three.1).2.1.le)))) ((bounded_lattice_approximation.equivalence_of_members two_pow_le_ack_three.2).ge a1) de c1
  refine ⟨N, main_result_step_three.trans (le_trans (Nat.pow_le_pow_left ?_ _) (infl_bound_via d0 c₂)),
    e₀ ▸ ((s2 p₀ two_pow_le_ack_three.1).2.2 N).2 (((implies_four_properties D).2 p₀ two_pow_le_ack_three.1).2 N abs_le_one_cases).2⟩
  have : N₁ ≤ (e * M + 2) ^ c₁ * d ^ (1 * c₁) := c2.trans (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (a_le_t_minus_invR_times_J_with_Q.trans
    ((Nat.mul_le_mul seminorm_vanishes_on_j (show _ ≤ M by omega)).trans_eq (by ring))) 2) _) (infl_bound_via d0 c₁))
  omega

open good_tuple_structure_polynomial_representation_and_determinant_solvers in
theorem tag_of (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (rational_units_to_U_map : matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (lv : F.theta_abelian_variety_heights) (main_bounded_result : approximate_eigenvector_condition) (fintype_index : refined_iterate_covering) (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv)
    (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (sp : good_tuple_structure_polynomial_representation_and_determinant_solvers.tate_curve_property) (snoc_extend : subgroup_order_bound) (S : zeta_measure_structure) (h : ∀ D, finite_quotient_property S D) : def_maximal_existence := by
  suffices k : ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ, galois_scheme_definitions D.L D.y₀ Γ → ∀ V, is_irreducible_component_irreducible_component_dimension_3 D.L D.y₀ Γ V → {Q | algebraic_structure_data_centralizer_adjoin_approximation (schneider_transcendence_height D.L D.y₀ Γ) V Q}.Finite ∧
      ∀ T, schneider_transcendence_height D.L D.y₀ Γ T → T ⊆ V → ∃ Q, algebraic_structure_data_centralizer_adjoin_approximation (schneider_transcendence_height D.L D.y₀ Γ) V Q ∧ T ⊆ Q from
    fun n L J Γ m ar => ⟨snoc_extend n L J Γ m ar, k ⟨n, L, J, m⟩ Γ ar⟩
  intro D Γ ar V v
  obtain ⟨Λ, g1, m_divisible_by_three, le, iterate_B_le_ack_iterate_3, nm, c, c', n0, n', -, sp, e⟩ := normal_basis_exists (D := D) n1 proj_second_component p2 lv main_bounded_result fintype_index ho embed_to_r_vector fr sp
    ((S.C D).base 3 three_pos dvd_rfl).1 ar
  have s : ∀ Q, schneider_transcendence_height D.L D.y₀ Λ Q → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Λ) Q := by
    rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := membership_gives_decomposition (D := D) ⟨b.1, a, b.2⟩
    exact (congrArg (fun W => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Λ) (jet_universe_contains_special_set Λ W)) matrix_left_inverse).mpr (sp U x matrix_right_inverse)
  have s2 : ∀ Q, schneider_transcendence_height D.L D.y₀ Γ Q ↔ ∃ T, schneider_transcendence_height D.L D.y₀ Λ T ∧ Q = matrix_quadratic_form_bounds.F.theta_image_set (fun γ : Γ => multiplicative_action_instance γ.1) ⊤ T := fun Q => by
    simpa only [group_span_via_action (D := D)] using dense_set_propagation (D := D) le Q
  have shift_two := (rational_units_to_U_map _ _ (fun γ : Γ => multiplicative_action_instance γ.1) ⊤ D.X (alternating_form D Λ) (alternating_form D Γ) _ (fun Q => ∃ T, _ ∧ Q = _) n' c'.act c'.box_projection_property c'.cl
    (fun T t γ g => automorphic_forms.complex_factorization.filter_image_preservation c'.act c'.box_projection_property g t) (fun _ => Iff.rfl)
    ⟨fun _ t => t, fun W w => ⟨W, ⟨w, subset_rfl⟩, fun _ t => t.2⟩⟩).1
  refine ⟨finite_maximal_subsets_refinement n1 n' c' s s2 (finite_maximal_subsets_transfer n1 n' c s
    (fun Q => by simpa only [group_span_via_action (D := D)] using dense_set_propagation (D := D) iterate_B_le_ack_iterate_3 Q) n0 ?_ (h D)) (e ▸ v.1), fun T => exists_maximal_extension n1 shift_two fun Q q => ?_⟩
  · rintro _ ⟨U, a, b, rfl⟩ γ
    obtain ⟨U', a', e⟩ := exists_image_cover (D := D) lv (m_divisible_by_three γ.2) a
    exact ⟨U', a', e ▸ b.image _, (image_measure_invariance nm (m_divisible_by_three γ.2) _).trans (congrArg _ e)⟩
  · obtain ⟨T, t, rfl⟩ := (s2 Q).1 q
    exact c'.sub_2 (s T t)
end almost_complex_lattice_automorphic.prime_ideal_covering_property
