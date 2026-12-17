import Proofs.sato_tate_height_bound
import Proofs.algebraic_ratio_bounds
import Proofs.galois_orbit_membership_2

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (scaling_factor_existence)

variable {D : data_bundle_almost_complex_lattice_automorphic} {x y x' y' : vec_2 D.n ℝ} {U b : nat_le_mul_class D.n}

theorem sub_sup_of_sub_le (hb : D.Sub b) (hU : D.Sub U) (c : U ≤ D.exists_commute b) : D.Sub (b ⊔ U) := fun p hp q hq => by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a', ha', z', hz', rfl⟩ := Submodule.mem_sup.1 hq
  rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, mem_iff_ad_zero.1 (c hz') a ha, ad_antisymmetric_simultaneous_diagonalization_lie z a', mem_iff_ad_zero.1 (c hz) a' ha', neg_zero,
    add_zero, zero_add]
  exact Submodule.add_mem_sup (hb a ha a' ha') (hU z hz z' hz')

theorem order_reversal (le_H_plus_one_times_pi : F.gram_matrix_determinant) {t : vec_2 D.n ℤ} (nb : D.compatible_tau_lie b x) (p : root_data_structure D b t x) (hU : U ≤ D.minimal_sub_object x) : D.shift_deriv U ≤ D.exists_commute b := by
  obtain ⟨-, -, ⟨a, ha, hz⟩, implies_E, am, -⟩ := le_H_plus_one_times_pi D b x nb
  have nm := (le_H_plus_one_times_pi D _ x (strong_implies_weak_condition am)).2.2.2.1
  have e : ad D.L ℝ a *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := by
    have h1 : ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := p.2 _ p.1 (ad_self_zero _)
    have h2 := mem_span_iff_ad_zero.1 hz _ (coe_mem_real_span p.1)
    rwa [ad_antisymmetric_simultaneous_diagonalization_lie, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, h1, zero_sub, neg_neg] at h2
  have le : D.minimal_sub_object x ≤ (b ⊓ D.exists_commute (D.minimal_sub_object x)) ⊔ D.exists_commute b := sInf_le ⟨sub_sup_of_sub_le (inter_simultaneous_diagonalization_lie nb nm).2.1 implies_E.2.1 fun z hz =>
      mem_iff_ad_zero.2 fun a ha => mem_iff_ad_zero.1 hz a ha.1, by
    rw [real_span_sup]
    refine Submodule.mem_sup.2 ⟨a, toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 ha φ, (p_adic_density_averaging.membership_iff_algebraic_bounds_and_galois_orbit_estimates nb.1).2 (p.2 _ (toR_mem_span_toR.1 ha φ) ?_)⟩, _, hz,
      add_sub_cancel _ _⟩
    rw [← ad_map_linear_eq, e]; exact funext fun _ => φ.map_zero⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, m', hm', rfl⟩
  obtain ⟨a', ha', z', hz', e'⟩ := Submodule.mem_sup.1 (le (hU hm'))
  obtain ⟨a, ha, z, hz, e⟩ := Submodule.mem_sup.1 (le (hU hm))
  rw [← e', mulVec_add, mem_iff_ad_zero.1 ha'.2 m (hU hm), zero_add, ← e, ad_additive_adjoint_structure_constants, add_mulVec, mem_iff_ad_zero.1 hz' a ha.1, zero_add]
  exact implies_E.2.1 z hz z' hz'

theorem approximate_function (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (M_of : step_2_commutator_property) {t : vec_2 D.n ℤ} {N N' : ℕ} (tb : D.stewart_theorem_identity b y) (lb : b ≤ D.minimal_sub_object y)
    (w : x ∈ D.shifted_set b y) (p : root_data_structure D b t x) (trans_basis_subset : D.stewart_theorem_identity U x) (h_extended_model : U ≤ D.minimal_sub_object x) (ne : U ≠ ⊥) (fourier_transform_sum_b_identity : D.valuation_divisibility_property_bounded_integer_matrix_constructions b N) (entrywise_differentiability_quadratic_form_factorization : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N') :
    D.stewart_theorem_identity (b ⊔ U) y ∧ b ⊔ U ≤ D.minimal_sub_object y ∧ b < b ⊔ U ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions (b ⊔ U) (N * N') := by
  obtain ⟨commutator_defect_with_ab, prime_bound, -⟩ := (field_descent_valuation_3 D b y).2 tb
  replace commutator_defect_with_ab := commutator_defect_with_ab x w
  have c : U ≤ D.exists_commute b := ((field_descent_valuation_3 D U x).2 trans_basis_subset).2.1.ge.trans (order_reversal le_H_plus_one_times_pi commutator_defect_with_ab.1 p h_extended_model)
  have o : ∀ a ∈ b, ∀ z ∈ U, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ z = 0 := fun a ha z hz => by
    have := ((M_of D).2 x w.1).2.2 b prime_bound _ (coe_mem_real_span ha) _ (coe_mem_real_span (c hz))
    rw [fixed_subfield_def, bounded_lattice_approximation.dot_prod_coe_commute] at this
    exact_mod_cast this
  have existence_of_torsion_free_subalgebra : D.stewart_theorem_identity (b ⊔ U) x := ⟨⟨w.1, sub_sup_of_sub_le commutator_defect_with_ab.1.2.1 trans_basis_subset.1.2.1 c, fun q hq => by
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
      rw [coe_add_2, mulVec_add, real_span_sup]
      exact Submodule.add_mem_sup (commutator_defect_with_ab.1.2.2 a ha) (trans_basis_subset.1.2.2 z hz)⟩, fun V s h => sup_le
    (commutator_defect_with_ab.2 V s ((inf_le_inf_right _ (real_span_mono.2 le_sup_left)).trans h))
    (trans_basis_subset.2 V s ((inf_le_inf_right _ (real_span_mono.2 le_sup_right)).trans h))⟩
  refine ⟨((field_descent_valuation_3 D _ x).2 existence_of_torsion_free_subalgebra).1 y ⟨tb.1.1, real_span_mono.2 le_sup_left (neg_sub x y ▸ neg_mem w.2)⟩,
    sup_le lb (h_extended_model.trans (sInf_le ⟨(projection_satisfies_relation tb.1.1).2.1, ?_⟩)), left_lt_sup.2 fun h => ne ?_, mul_pos fourier_transform_sum_b_identity.1 entrywise_differentiability_quadratic_form_factorization.1, fun a => ?_⟩
  · exact sub_add_cancel x y ▸ add_mem (real_span_mono.2 lb w.2) (projection_satisfies_relation tb.1.1).2.2
  · exact le_bot_iff.1 fun z hz => bounded_lattice_approximation.lie_module_property trans_basis_subset.1 hz fun q hq => o z (h hz) q hq
  · obtain ⟨p1, m1, one_le_I_one⟩ := fourier_transform_sum_b_identity.2 a
    obtain ⟨p2, double_poly_map, one_le_two_pow_nat⟩ := entrywise_differentiability_quadratic_form_factorization.2 a
    have e : cast_vec_int_to_rat ((N' : ℤ) • p1 + (N : ℤ) • p2) = (N' : ℚ) • cast_vec_int_to_rat p1 + (N : ℚ) • cast_vec_int_to_rat p2 := by ext i; simp [cast_vec_int_to_rat]
    refine ⟨_, e ▸ Submodule.add_mem_sup (b.smul_mem _ m1) (U.smul_mem _ double_poly_map), fun q hq => ?_⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
    have a1 := one_le_I_one r hr
    have a2 := one_le_two_pow_nat z hz
    have a3 := o _ m1 z hz
    have a_le_t_minus_invR_times_J_with_Q := (dot_product_symmetry _ _).trans (o r hr _ double_poly_map)
    rw [e]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N' : ℚ) * a1 + N * a2 - N' * a3 - N * a_le_t_minus_invR_times_J_with_Q

theorem linear_form_in_ideal (re : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (m0 : galois_analytic_division_framework) (pt : exists_norm_bounding_vector) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (sum_bounded_by_next_growth : irreducible_triple_structure) (C : D.galois_descent_data_approximation_admissibility) :
    ∃ (κ : ℕ) (R : Set (vec_2 D.n ℝ)), (∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, multiplicative_action_instance γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.stewart_theorem_identity U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U X →
      ∃ x ∈ D.shifted_set U y, ∃ t, root_data_structure D U t x ∧ ∃ Q : Finset (vec_2 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.is_Galois_equivariant_pair σ y y u → ∃ x' ∈ Q, ∃ v, C.is_Galois_equivariant_pair σ x x' v := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose E monomial_inverse_map using fun P => monomial_inverse_map D P c c0
  choose κ sum_bounded_by_next_growth using fun P P' => sum_bounded_by_next_growth D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := p_adic_density_averaging.monotone_cyclotomic_field_height_bounds D t
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, E P ≤ A := ⟨PP.sup fun P => ⌈E P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈E P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K, {y | ∃ P ∈ PP, D.approximable_by_witness P c y}, re, fun y ⟨P, hP, hr⟩ U X sc_inv_lam_pow_c de => ?_⟩
  obtain ⟨v, boolean_component_weight, predicate_from_base_condition⟩ := monomial_inverse_map P U y X hr sc_inv_lam_pow_c.1 de
  obtain ⟨y₁, w, linear_form_in_ideal⟩ := t1 D t U y X v pt sc_inv_lam_pow_c.1 ⟨de.1, predicate_from_base_condition⟩
  choose Q box_theta_transform hQ using fun P' => sum_bounded_by_next_growth P P' y U X (B * (A * X ^ 2) ^ 2) hr sc_inv_lam_pow_c de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (boolean_component_weight p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  refine ⟨y₁, w, _, linear_form_in_ideal, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ fun P' h => (box_theta_transform P').trans
    (Nat.pow_le_pow_right (by omega) (hK P hP P' h))).trans (p_adic_density_averaging.nat_exp_growth_bound le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := t2 D _ σ y u U _ y₁ mk sc_inv_lam_pow_c w linear_form_in_ideal
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (a_le_t_minus_invR_times_J_with_Q ▸ tr) r'⟩, _, ((m0 D (transfer_from_class C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem count_lt_r_times_card_bound (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) {γ : gl_int D.n} (hγ : γ ∈ D.tag_of 3) {X : ℝ} : sc_reaches_class D X y y' → sc_reaches_class D X (multiplicative_action_instance γ y) y' := by
  rintro ⟨U, N, sc_inv_lam_pow_c, le, de, hN, δ, hδ, w, hw, rfl⟩
  have property_N := (((lv D 3).1 γ).1 hγ).1
  obtain ⟨-, im, -, cm, t⟩ := action_preserves_subspace_and_rank D D _ U y ((lv D 3).2 γ property_N) sc_inv_lam_pow_c.1
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at im cm t
  exact ⟨_, N, t sc_inv_lam_pow_c, (Submodule.map_mono le).trans cm.ge, bounded_lattice_approximation.map_preserves_dependence property_N de, hN, δ * γ⁻¹, mul_mem hδ (inv_mem hγ), _,
    im.le ⟨w, hw, rfl⟩, by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩

variable {C : D.galois_descent_data_approximation_admissibility} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
theorem theta3_sigma_compatibility (h : σ (C.ζ 3) = C.ζ 3) (m : C.is_Galois_equivariant_pair σ x x' u) : scaling_factor_existence (C.θ 3 x') = fun i => σ (scaling_factor_existence (C.θ 3 x) i) :=
  funext fun _ => (p_adic_density_averaging.normalize_proportional ((C.ex 3 σ three_pos dvd_rfl h).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 _ _).trans
    (map_div₀ σ _ _).symm

theorem theta3_eq_iff_orbit (hx : x ∈ D.X) (hy : y ∈ D.X) : scaling_factor_existence (C.θ 3 y) = scaling_factor_existence (C.θ 3 x) ↔ y ∈ jet_universe_contains_special_set (D.tag_of 3) {x} := by
  have B := (C.base 3 three_pos dvd_rfl).1
  refine ⟨fun h => ?_, fun ⟨γ, hγ, _, e, e'⟩ => funext fun i => p_adic_density_averaging.normalize_proportional ((B.sep x hx y hy).2 ⟨γ, hγ, e ▸ e'⟩) _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne x hx)
  replace hj : C.θ 3 x j ≠ 0 := hj
  have e : ∀ i, C.θ 3 x i / C.θ 3 x j = C.θ 3 y i / C.θ 3 y j := fun i => (congrFun h (i, j)).symm
  have ring_int_embedding : C.θ 3 y j ≠ 0 := fun z => by
    have := e j
    rw [div_self hj, z, div_zero] at this
    exact one_ne_zero this
  obtain ⟨γ, hγ, e'⟩ := (B.sep x hx y hy).1 ⟨C.θ 3 y j / C.θ 3 x j, div_ne_zero ring_int_embedding hj, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ ring_int_embedding]⟩
  exact ⟨γ, hγ, x, rfl, e'⟩

theorem fixed_element_existence (m0 : galois_analytic_division_framework) (h : σ (C.ζ 3) = C.ζ 3) (hx : x ∈ D.X) (hy : y ∈ D.X) (e : scaling_factor_existence (C.θ 3 y) = fun i => σ (scaling_factor_existence (C.θ 3 x) i)) :
    ∃ u, C.is_Galois_equivariant_pair σ x y u := by
  obtain ⟨z, u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 x hx
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (theta3_eq_iff_orbit (C.wf _ _ _ _ m).2.1 hy).1 (e.trans (theta3_sigma_compatibility h m).symm)
  exact ⟨_, ((m0 D (transfer_from_class C) σ _ _ u m).2.2.1 γ hγ).1⟩

theorem valuation_comap_le (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (m0 : galois_analytic_division_framework) (hK : K) (mk_indexed_function : relation_preservation_under_U) {S : zeta_measure_structure} (commutator_defect_with_ab : D.stewart_theorem_identity b x) (hy : y ∈ D.shifted_set b x)
    (h : σ ((S.C D).ζ 3) = (S.C D).ζ 3) (m : (S.C D).is_Galois_equivariant_pair σ x x u) (hy' : y' ∈ D.X)
    (e : scaling_factor_existence ((S.C D).θ 3 y') = fun i => σ (scaling_factor_existence ((S.C D).θ 3 y) i)) : y' ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set b x) := by
  obtain ⟨V, -, action_preserves_C, fr, -, H⟩ := (matrix_conjugate S D σ x x u m).2.2 b commutator_defect_with_ab
  obtain ⟨u', wf, -⟩ := (m0 D (transfer_from_class (S.C D)) σ x x u m).1
  have c := ((hK D u u' wf b b (mk_indexed_function D _ σ x u b m commutator_defect_with_ab)).2.1 b V action_preserves_C).1
  rw [inf_idem] at c
  have le : V ≤ b := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (fr ▸ (hK D u u' wf _ _ c).1))
  obtain ⟨z, hz, v, lifting_with_ring_hom, -⟩ := H y hy
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (theta3_eq_iff_orbit hz.1 hy').1 (e.trans (theta3_sigma_compatibility h lifting_with_ring_hom).symm)
  exact ⟨γ, hγ, _, ⟨hz.1, real_span_mono.2 le hz.2⟩, rfl⟩
end automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
