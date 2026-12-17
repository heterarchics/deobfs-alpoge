import Proofs.weight_character_unipotent
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation)
variable {n l : ℕ} {H : graded_structure n l} {Λ Λ' : lie_algebra_basis_structure l} {ν μ : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : bounded_degree_condition_witness_weighted_valuation p ε K F)
  {g b : sq_matrix n K} {ϱ bound_3 : sq_matrix n F}
variable (H) in
def number_field_discriminant_bounds : Prop := ∀ Λ, ∀ g ∈ G H Λ E.O.toSubring, ((List.range ε).map fun j => g.map (E.τ ^ j : F ≃+* F)).prod = 1 →
  ∃ k ∈ G H Λ E.O.toSubring, ∃ ν, k * g = H.nat_poly_bound_growth_bound_predicates ν E.ζ * k.map E.τ
variable (H) in
def sigma_conjugacy_condition : Prop := ∀ Λ, ∀ g ∈ G H Λ E.W.toSubring, ∃ h ∈ G H Λ E.W.toSubring, h * g = h.map E.σ
theorem sigma_mem_W_iff (a) (h : a ∈ E.W.toSubring) : E.σ a ∈ E.W.toSubring := (E.int _).1 (E.p_adic_main_theorem.1 a ▸ (E.iso _).1.2 ((E.int a).2 h))
theorem algebraic_element (g : sq_matrix n K) : (g.map E.σ).map E.ι = (g.map E.ι).map E.s := Matrix.ext fun _ _ => (E.p_adic_main_theorem.1 _).symm
theorem partition_data (g : sq_matrix n K) : (g.map E.ι).map E.τ = g.map E.ι := Matrix.ext fun _ _ => (E.p_adic_main_theorem.2.2.2.2.2.2.1 _).2 ⟨_, rfl⟩
theorem U_linearity : Units.map (E.s : F →+* F) E.v = 1 * E.v := Units.ext (E.p_adic_main_theorem.2.1.trans (one_mul _).symm)
theorem tau_scales_unit_v : Units.map (E.τ : F →+* F) E.v = E.ζ * E.v := Units.ext E.p_adic_main_theorem.2.2.1
theorem sigma_fixes_uniformizer : Units.map (E.σ : K →+* K) E.ϖ = E.ϖ := Units.ext (show E.σ E.ϖ.1 = _ by rw [E.laurent_quotient_is_power_series.2.2.1, map_natCast])
theorem teichmuller_s_invariant (ν) : (H.nat_poly_bound_growth_bound_predicates ν E.v).map E.s = H.nat_poly_bound_growth_bound_predicates ν E.v := (phi_map_matrix_commutes (E.s : F →+* F) ν _).trans (by rw [U_linearity, one_mul])
theorem teichmuller_tau_scales (ν) : (H.nat_poly_bound_growth_bound_predicates ν E.v).map E.τ = H.nat_poly_bound_growth_bound_predicates ν E.ζ * H.nat_poly_bound_growth_bound_predicates ν E.v := (phi_map_matrix_commutes (E.τ : F →+* F) ν _).trans (by rw [tau_scales_unit_v, group_element_mul])
theorem ideal_fixed_by_sigma (ν) : (H.nat_poly_bound_growth_bound_predicates ν E.ϖ).map E.σ = H.nat_poly_bound_growth_bound_predicates ν E.ϖ := (phi_map_matrix_commutes (E.σ : K →+* K) ν _).trans (by rw [sigma_fixes_uniformizer])
theorem map_commutes_with_weighted_sum : iterated_power_tower_bounded_height_finiteness H ν E (g.map E.σ) = (iterated_power_tower_bounded_height_finiteness H ν E g).map E.s := by simp only [unfolding_x, Matrix.map_mul, teichmuller_s_invariant, algebraic_element]
variable (γ : conjunction_prop_special_vectors_and_weights H E.W.toSubring)
include γ
theorem conjugacy_existence_under_frobenius {c} (u : IsUnit (c.factorial : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : sq_matrix _ O), 2 ≤ q →
    base_change_data c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → Lie.is_good_transform H.L θ → (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ) : sigma_conjugacy_condition H E := fun Λ g a => by
  obtain ⟨M, m, rfl⟩ := differential_order.G_over_A_lifts_to_top γ.d.two a
  have := E.laurent_quotient_is_power_series.1.1
  have := E.exists_compl_x.1
  have := E.exists_compl_x.2.2.1
  obtain ⟨y, one_le_y_x, y2⟩ := h Λ E.W (((E.σ : K →+* K).comp E.W.subtype).codRestrict E.W fun a => sigma_mem_W_iff E _ a.2) p 1
    E.laurent_quotient_is_power_series.2.2.2.2.1.two_le (factorial_unit_implies u) (fun a => (residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.1 _).2 (membership_in_W_from_valuation E (r := ε - 1) (by
      have := ((E.iso _).2.2 ((E.int _).2 a.2)).1
      rw [E.p_adic_main_theorem.1, ← map_pow, ← map_sub, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← _root_.zpow_neg_one] at this
      rwa [map_mul, ← _root_.zpow_neg_one, uniformizer_power_embedding, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, mul_comm,
        show (ε : ℤ) * -1 + (ε - 1) = -1 by ring]) (by omega))) ⟨isUnit_one, one_in_subgroup⟩
    (fun i j f => by rw [show i = j from by_contra fun z => f (one_apply_ne z)]) M m
  rw [mul_one, one_mul] at y2
  exact ⟨_, G_map_ring_hom γ.d.two one_le_y_x, (map_mul _ _ _).symm.trans (congrArg E.W.toSubring.subtype.mapMatrix y2)⟩
theorem primitive_root_conjugacy {c} (u : IsUnit (c.factorial : E.W.toSubring)) (u' : IsUnit (ε : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ),
    base_change_data c (⊤ : Subring O) → IsUnit (e : O) → IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 →
    (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O), ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 →
    ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.nat_poly_bound_growth_bound_predicates ν ζ * k.map τ) : number_field_discriminant_bounds H E := fun Λ g a b => by
  obtain ⟨M, m, rfl⟩ := differential_order.G_over_A_lifts_to_top (isomorphism_property_O E γ).d.two a
  have := E.exists_compl_x.2.1
  have := E.exists_compl_x.2.2.2
  obtain ⟨τ, t1⟩ : ∃ τ : E.O →+* E.O, ∀ a, (τ a).1 = E.τ a :=
    ⟨((E.τ : F →+* F).comp E.O.subtype).codRestrict E.O fun a => (E.iso _).2.1.2 a.2, fun _ => rfl⟩
  have t2 : ∀ (j : ℕ) a, ((τ ^ j) a).1 = (E.τ ^ j : F ≃+* F) a := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ']; exact (t1 _).trans (congrArg _ ih)
  obtain ⟨ζ, integer_matrix_one⟩ : ∃ ζ : E.Oˣ, Units.map (E.O.subtype : E.O →* F) ζ = E.ζ := ⟨⟨⟨_, (zeta_is_unit_special_vectors_and_weights E).1⟩, ⟨_, (zeta_is_unit_special_vectors_and_weights E).2⟩,
    Subtype.ext E.ζ.mul_inv, Subtype.ext E.ζ.inv_mul⟩, rfl⟩
  have total_scale : ζ ^ ε = 1 := Units.map_injective (f := (E.O.subtype : E.O →* F)) Subtype.val_injective (by
    rw [map_pow, integer_matrix_one, map_one, E.p_adic_main_theorem.2.2.2.2.2.1])
  obtain ⟨k, matrix_right_inverse, ν, matrix_left_inverse⟩ := h Λ E.O τ ε ζ (factorial_unit_implies (map_natCast (E_ring_hom_W_to_O E) _ ▸ u.map (E_ring_hom_W_to_O E) :)) (map_natCast (E_ring_hom_W_to_O E) _ ▸ u'.map (E_ring_hom_W_to_O E) :)
    ⟨by rw [← map_pow, ← Units.val_pow_eq_pow_val, total_scale, Units.val_one, map_one], fun i f => E.p_adic_main_theorem.2.2.2.2.2.2.2 i (by
      rw [← map_pow, ← sub_eq_zero, ← map_one (residue E.O), ← map_sub, residue_eq_zero_iff, residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.2.1] at f
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← integer_matrix_one])⟩ total_scale
    (RingHom.ext fun a => Subtype.ext ((t2 ε a).trans (by rw [E.p_adic_main_theorem.2.2.2.2.1]; rfl))) (fun a => (residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.2.1 _).2 (by
      have := ((E.iso _).2.2 a.2).2.1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← t1] at this)) M m
    (map_injective Subtype.val_injective (show E.O.subtype.mapMatrix _ = E.O.subtype.mapMatrix _ by
      rw [map_list_prod, List.map_map, map_one, ← b]
      exact congrArg _ (List.map_congr_left fun j _ => Matrix.ext fun _ _ => t2 j _)))
  refine ⟨_, G_map_ring_hom (isomorphism_property_O E γ).d.two matrix_right_inverse, ν, (map_mul _ _ _).symm.trans ((congrArg E.O.subtype.mapMatrix matrix_left_inverse).trans ?_)⟩
  rw [map_mul, phi_map_matrix_commutes, integer_matrix_one]
  exact congrArg _ (Matrix.ext fun _ _ => t1 _)
theorem param_matrix (ta : number_field_discriminant_bounds H E) (le : Λ' ≤ Λ) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * bound_3 = 1) (a : bound_3 * ϱ.map E.τ ∈ G H Λ' E.O.toSubring) :
    ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ ∃ k ∈ G H Λ' E.O.toSubring, ϱ = g.map E.ι * (H.nat_poly_bound_growth_bound_predicates ν E.v * k) := by
  have c : ∀ N, ((List.range N).map fun j => (bound_3 * ϱ.map E.τ).map (E.τ ^ j : F ≃+* F)).prod = bound_3 * ϱ.map (E.τ ^ N : F ≃+* F) :=
    fun N => by
      induction N with
      | zero => exact (mul_eq_one_comm.1 e).symm
      | succ N ih => rw [List.prod_range_succ, ih, Matrix.map_mul, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting _ e), pow_succ]; rfl
  obtain ⟨k, matrix_right_inverse, ν, matrix_left_inverse⟩ := ta _ _ a (by rw [c, E.p_adic_main_theorem.2.2.2.2.1]; exact mul_eq_one_comm.1 e)
  obtain ⟨η, b⟩ := rational_to_complex_coe γ.d.constant_direction_field (origin_point E) ν
  rw [← sub_add_cancel ν ((ε : ℤ) • η), ← add_apply_2, map_smul_commute, zpow_natCast, E.p_adic_main_theorem.2.2.2.2.2.1, one_in_span, mul_one] at matrix_left_inverse
  generalize ν - (ε : ℤ) • η = ν at b matrix_left_inverse
  obtain ⟨unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := inverse_in_group_G (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights matrix_right_inverse
  obtain ⟨g, hg⟩ := bounded_of_succ E (M := ϱ * (k⁻¹ * H.nat_poly_bound_growth_bound_predicates (-ν) E.v)) (by
    rw [Matrix.map_mul, Matrix.map_mul, teichmuller_tau_scales, ← lift_factorization_existence e (ϱ.map _), ← lift_factorization_existence K_difference_in_span (bound_3 * _), matrix_left_inverse]
    simp only [mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.τ pair_four_eq_neg_2), lift_factorization_existence (mul_inverse_eq_one ν E.ζ)])
  exact ⟨g, main_height_and_denominator_result (unit_inverse_in_group E γ) E.ι (hg ▸ mul_mem h (mul_mem (G_monotone_in_Lambda le (G_monotone_in_A le_top unit_shift_lemma)) (differential_order.torus_in_group_G (mem_T _ _)))), ν, b, k, matrix_right_inverse, by
    simp only [hg, mul_assoc, lift_factorization_existence (H_inv_mul_self ν E.v), K_difference_in_span, mul_one]⟩
theorem lifting_weighted_sum (L : ∀ v ∈ Λ', (ε : ℤ) ∣ v ⬝ᵥ ν) (h : g ∈ G H Λ' ⊤) : ∃ j ∈ G H Λ' (⊤ : Subring K), iterated_power_tower_bounded_height_finiteness H ν E j = g.map E.ι := by
  obtain ⟨j, hj⟩ := bounded_of_succ E (M := H.nat_poly_bound_growth_bound_predicates ν E.v * g.map E.ι * H.nat_poly_bound_growth_bound_predicates (-ν) E.v) (Matrix.ext fun a b => by
    rw [map_apply, diag_conjugation_entrywise, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, map_apply]
    refine (E.p_adic_main_theorem.2.2.2.2.2.2.1 _).2 ((eq_or_ne (g a b) 0).elim (fun z => ⟨0, by simp [z]⟩) fun z => ?_)
    obtain ⟨r, e⟩ := L _ (by_contra fun f => z (G_subset h a b f))
    exact ⟨_, by rw [e, ← uniformizer_power_embedding, ← map_mul]⟩)
  exact ⟨j, main_height_and_denominator_result (unit_inverse_in_group E γ) E.ι (hj ▸ mul_mem (mul_mem (differential_order.torus_in_group_G (mem_T _ _)) (group_preservation_top E γ h)) (differential_order.torus_in_group_G (mem_T _ _))), by
    simp only [unfolding_x, hj, mul_assoc, lift_factorization_existence (H_inv_mul_self ν E.v), H_inv_mul_self, mul_one]⟩
theorem conjugate_in_subring (la : sigma_conjugacy_condition H E) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (h : hensel_lift_structure H Λ E.W.toSubring E.ϖ g 0) (c : iterated_power_tower_bounded_height_finiteness H ν E g ∈ matrix_subring_image E.O.toSubring) :
    ∃ j ∈ G H Λ (⊤ : Subring K), iterated_power_tower_bounded_height_finiteness H ν E j ∈ G H Λ E.O.toSubring ∧ j⁻¹ * g * j.map E.σ ∈ G H Λ E.W.toSubring := by
  have gamma_inv_map := (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights
  obtain ⟨Λ', L⟩ : ∃ Λ' : lie_algebra_basis_structure l, ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν := ⟨Λ ⊓ (AddSubgroup.zmultiples (ε : ℤ)).comap
    (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν), fun v => and_congr_right' Int.mem_zmultiples_iff⟩
  have le : Λ' ≤ Λ := fun v a => ((L v).1 a).1
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := theta_proportionality E γ hν L h c
  obtain ⟨y, one_le_y_x, y2⟩ := la _ k matrix_right_inverse
  obtain ⟨h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := inverse_in_group_G gamma_inv_map one_le_y_x
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := lifting_weighted_sum E γ (ν := ν) (fun v a => ((L v).1 a).2) (G_monotone_in_A le_top h_zero_set_cover)
  replace delta_x_expansion_sum := G_monotone_in_Lambda le delta_x_expansion_sum
  obtain ⟨h_main_implication, commutator_prop_imp, h_exponential_bound⟩ := inverse_in_group_G gamma_inv_map delta_x_expansion_sum
  refine ⟨j, delta_x_expansion_sum, delta_eq_difference ▸ group_preservation_W_to_O E γ (G_monotone_in_Lambda le h_zero_set_cover), pair_compat E γ hν (mul_mem (mul_mem h_main_implication h.lift_zero_mem)
    (group_map_ring_hom_preserves_membership (E.σ : K →+* K) gamma_inv_map.two (fun _ _ => trivial) delta_x_expansion_sum)) ?_⟩
  have := matrix_left_inverse.matrix_conjugate ((subring_membership_equiv E).2 (mem_G_implies_smem γ one_le_y_x)) ((subring_membership_equiv E).2 (mem_G_implies_smem γ (group_map_ring_hom_preserves_membership (E.σ : K →+* K) gamma_inv_map.two (sigma_mem_W_iff E) h_zero_set_cover)))
  rw [← Matrix.map_mul, ← Matrix.map_mul, y2, RingHom.coe_coe, map_one_eq_one_congruence_adic_lifting E.σ def_delta_weighted_term, Matrix.map_one _ E.ι.map_zero E.ι.map_one] at this
  rwa [map_mul, map_mul, map_commutes_with_weighted_sum, delta_eq_difference, ← algebraic_element, left_inv_eq_right_inv (show iterated_power_tower_bounded_height_finiteness H ν E j⁻¹ * y⁻¹.map E.ι = 1 by
    rw [← delta_eq_difference, ← map_mul, h_exponential_bound, map_one]) (map_one_eq_one_congruence_adic_lifting E.ι h_self_of_nhds_2)]
theorem lifting_existence_in_W (ta : number_field_discriminant_bounds H E) (la : sigma_conjugacy_condition H E) (hp : 2 * ε < p) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hb : diophantine_valuation_approximation.parameter_conditions H Λ E.W.toSubring E.ϖ μ b) (bs : b.map E.σ = b) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * bound_3 = 1)
    (d : bound_3 * b.map E.ι * ϱ ∈ T H ⊤) (a : bound_3 * ϱ.map E.s ∈ N H Λ E.O.toSubring) (a' : bound_3 * ϱ.map E.τ ∈ N H Λ E.O.toSubring) :
    ∃ (w : integer_vector_equiv l) (m : ℕ → Fin l → ℤ), spanning_communicator_condition H w (bound_3 * ϱ.map E.τ) ∧ (∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) ∧ m ε = m 0 ∧
      (∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1) ∧ (∃ s ∈ G H Λ E.W.toSubring, ∃ w, spanning_communicator_condition H w s ∧ ∀ v, w v ⬝ᵥ m 0 = v ⬝ᵥ μ) ∧
      ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ (∃ k ∈ G H (weight_ker_subgroup Λ (∑ i ∈ Finset.range ε, m i)) E.O.toSubring,
        ϱ = g.map E.ι * (H.nat_poly_bound_growth_bound_predicates ν E.v * k)) ∧ ∃ y : sq_matrix n K, g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring ∧
        bound_3 * y.map E.ι * ϱ ∈ T H E.O.toSubring ∧ bound_3 * y.map E.ι * ϱ * diagonal_torus_element_root_group_frobenius H (trace_norm_weight E m) = bound_3 * b.map E.ι * ϱ := by
  have σ := γ.d.constant_direction_field
  have gamma_inv_map := (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  have iso_property := isomorphism_property_O E γ
  have φ := monic_polynomial_eval E.laurent_quotient_is_power_series.2.1
  have ψ := monic_polynomial_eval E.laurent_quotient_is_power_series.1
  obtain ⟨w, hw⟩ := normalizer_has_weight iso_property a'
  obtain ⟨w', hw'⟩ := normalizer_has_weight iso_property a
  have o : eval_grid_pair w ^ ε = 1 := weight_one_implies_trivial_character σ fun i => by_contra fun f => one_ne_zero ((one_apply_eq i).symm.trans
    ((matrix_eq_entrywise (show 1 = bound_3 * ϱ.map (E.τ ^ ε : F ≃+* F) by rw [E.p_adic_main_theorem.2.2.2.2.1]; exact (mul_eq_one_comm.1 e).symm) i i).trans
      (A_triple_iterated_Ackermann E.τ e hw ε i i (Ne.symm f))))
  obtain ⟨χ, x1, c0_prime_bound⟩ := Z_F_family (H := H) E.laurent_quotient_is_power_series.2.2.2.2.2 o
  have lv : ∀ {M : sq_matrix n F} {w η}, M ∈ N H Λ E.O.toSubring → spanning_communicator_condition H w M → (∀ v, w v ⬝ᵥ η = v ⬝ᵥ η) → M ∈ G H (weight_ker_subgroup Λ η) E.O.toSubring :=
    fun a b c => group_membership_with_weight_condition iso_property.x iso_property.d a.1 fun i j f => b i j fun z => f (by rw [z, c])
  obtain ⟨g, g_at_base, ν, hν, k, matrix_right_inverse, r⟩ := param_matrix E γ ta (Λ' := weight_ker_subgroup Λ χ) inf_le_left h e (lv a' hw x1)
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := inverse_in_group_G gamma_inv_map g_at_base
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = H.nat_poly_bound_growth_bound_predicates ν E.v * k := ⟨_, rfl⟩
  have h_lift_indep : θ ∈ G H (weight_ker_subgroup Λ χ) ⊤ := hθ ▸ mul_mem (differential_order.torus_in_group_G (mem_T _ _)) (G_monotone_in_A le_top matrix_right_inverse)
  obtain ⟨lift_component, h_alg_indep_2, h_inverse_in_group⟩ := inverse_in_group_G set_matrix_gamma h_lift_indep
  rw [← hθ] at r
  obtain rfl : bound_3 = θ⁻¹ * g⁻¹.map E.ι := left_inv_eq_right_inv (mul_eq_one_comm.1 e) (r ▸ product_of_inverses (map_one_eq_one_congruence_adic_lifting E.ι g2) h_alg_indep_2)
  have f_i_nonzero : ∀ y : sq_matrix n K, θ⁻¹ * g⁻¹.map E.ι * y.map E.ι * ϱ = θ⁻¹ * (g⁻¹ * y * g).map E.ι * θ := fun y => by
    simp only [r, Matrix.map_mul, mul_assoc]
  obtain ⟨μ', t1, t2, sum_bounded_by_next_growth⟩ := filter_mul_step γ ψ c hb g_at_base (η := χ) (main_height_and_denominator_result (unit_inverse_in_group E γ) E.ι (by
    have := mul_mem (mul_mem h_lift_indep (differential_order.torus_in_group_G d)) lift_component
    rwa [f_i_nonzero, mul_assoc θ⁻¹, lift_factorization_existence h_alg_indep_2, mul_assoc _ θ, h_alg_indep_2, mul_one] at this))
  choose D hD using dual_rep w
  have m1 : ∀ i v, w v ⬝ᵥ D^[i + 1] μ' = v ⬝ᵥ D^[i] μ' := fun i v => by rw [Function.iterate_succ_apply', hD]
  have double_poly_map : D^[ε] μ' = D^[0] μ' := by
    have : ∀ i v, (eval_grid_pair w ^ i) v ⬝ᵥ D^[i] μ' = v ⬝ᵥ μ' := fun i v => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]; exact m1 i _
    exact dotProduct_eq _ _ fun v => by rw [dotProduct_comm, dotProduct_comm _ v]; exact (o ▸ this ε v :)
  have ad_J_is_idempotent_cubed : ∀ i a, |H.wt a ⬝ᵥ D^[i] μ'| ≤ 1 := fun i => by
    induction i with
    | zero => exact t2
    | succ i ih =>
      intro j
      obtain ⟨j', f, -⟩ := (hw.action_preserves_membership (inverse_in_group_G set_matrix_gamma a'.1).2.1).ex set_matrix_gamma (inverse_in_group_G set_matrix_gamma a'.1).1 j
      rw [← w.apply_symm_apply (H.wt j), m1, ← f]
      exact ih j'
  refine ⟨w, fun i => D^[i] μ', hw, m1, double_poly_map, ad_J_is_idempotent_cubed, sum_bounded_by_next_growth, ?_⟩
  change hensel_lift_structure _ _ _ _ _ ((fun i => D^[i] μ') 0) at t1
  change ∀ i v, _ ⬝ᵥ (fun i => D^[i] μ') (i + 1) = _ ⬝ᵥ (fun i => D^[i] μ') i at m1
  change (fun i => D^[i] μ') ε = (fun i => D^[i] μ') 0 at double_poly_map
  change ∀ i a, |_ ⬝ᵥ (fun i => D^[i] μ') i| ≤ 1 at ad_J_is_idempotent_cubed
  generalize (fun i => D^[i] μ') = m at *
  have galois_division_valuation : ∀ v, w v ⬝ᵥ ∑ i ∈ Finset.range ε, m i = v ⬝ᵥ ∑ i ∈ Finset.range ε, m i := fun v => by
    conv_lhs => rw [← periodic_rewrite m double_poly_map]
    simp only [dotProduct_sum, m1]
  obtain ⟨t, s1, s2, k₀, cancellation_mod_three, existence_bound_nat_param, -⟩ := count_in_set E h_alg_indep_2 (w := w) (by
    rwa [r, Matrix.map_mul, partition_data, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι eta2_over_eta3_cubed)] at hw) γ hν matrix_right_inverse hθ m1 double_poly_map ad_J_is_idempotent_cubed (fun i f => c0_prime_bound _ galois_division_valuation i f.2) hp
  obtain ⟨iterated_ack_right_bound, e6_weight_finset, e7_weight_finset⟩ := inverse_in_group_G gamma_inv_map s1
  have opaque_implication_3 : hensel_lift_structure H (weight_ker_subgroup Λ χ) E.W.toSubring E.ϖ (g⁻¹ * b * g * t⁻¹) 0 := add_neg_cancel (m 0) ▸ t1.mul (hensel_lift_structure.action_preserves_membership gamma_inv_map (by
    have := ((hensel_lift_structure.G existence_bound_nat_param).class_mul_same_e (.nat_poly_bound_growth_bound_predicates (ϖ := E.ϖ) (m 0))).congruence_mul_left (.G (inverse_in_group_G gamma_inv_map cancellation_mod_three).1)
    rwa [mul_assoc _ (H.nat_poly_bound_growth_bound_predicates (-m 0) _), H_inv_mul_self, mul_one, mul_assoc, (inverse_in_group_G gamma_inv_map cancellation_mod_three).2.1, mul_one] at this) e6_weight_finset)
  have f1 : θ⁻¹ * (g⁻¹ * b * g * t⁻¹).map E.ι * θ * diagonal_torus_element_root_group_frobenius H (trace_norm_weight E m) = θ⁻¹ * g⁻¹.map E.ι * b.map E.ι * ϱ := by
    rw [f_i_nonzero, mul_assoc _ θ, ← mul_one (θ * _), ← h_inverse_in_group, ← mul_assoc (θ * _), ← s2, ← mul_assoc, mul_assoc θ⁻¹, ← Matrix.map_mul,
      mul_assoc _ t⁻¹, e7_weight_finset, mul_one]
  generalize g⁻¹ * b * g * t⁻¹ = y at opaque_implication_3 f1
  obtain ⟨η, u, u1, double_submodule_via_product⟩ := T_top_decomposition φ d
  have i_two_ge_one := inv_sq iso_property φ (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zeta_is_unit_special_vectors_and_weights E) (tau_scales_unit_v E) e (partition_data E b) a'.1 hw u1 double_submodule_via_product
  have inv_gamma_mul_eq_one := inv_sq iso_property φ (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (U_linearity E) e ((algebraic_element E b).symm.trans (by rw [bs])) a.1 hw' u1 double_submodule_via_product
  obtain ⟨u', triple_product_of_t_minus_one_is_zero, u4⟩ : ∃ u' ∈ T H E.O.toSubring, θ⁻¹ * y.map E.ι * θ = u' * H.nat_poly_bound_growth_bound_predicates (η - ∑ i ∈ Finset.range ε, m i) E.v := by
    refine ⟨_, mul_mem u1 (mem_torus_iff_diagonal.2 ⟨fun s => (∏ i ∈ Finset.range ε, (-E.ζ ^ i) ^ m i s)⁻¹, fun s => inv_mem (prod_mem fun i _ =>
      zpow_mem (show -E.ζ ^ i ∈ E.O.toSubring.toSubmonoid.units from ⟨E.O.toSubring.neg_mem (pow_mem (zeta_is_unit_special_vectors_and_weights E) i).1,
        E.O.toSubring.neg_mem (pow_mem (zeta_is_unit_special_vectors_and_weights E) i).2⟩) _), rfl⟩),
      (IsUnit.of_mul_eq_one _ (diagonal_inv (H := H) (trace_norm_weight E m))).mul_right_cancel ?_⟩
    rw [f1, double_submodule_via_product, diagonal_of_coroot, diagonal_of_coroot, mul_assoc, mul_assoc, diagonal_mul_2, diagonal_mul_2]
    refine congrArg (u * diagonal_torus_element_root_group_frobenius H ·) (funext fun s => ?_)
    simp only [Pi.mul_apply, trace_norm_weight, twist_unit, ← neg_mul, mul_zpow, Finset.prod_mul_distrib, Pi.sub_apply, Finset.sum_apply]
    rw [mul_left_comm (E.v ^ _), inv_mul_cancel_left, show ∏ i ∈ Finset.range ε, E.v ^ m i s = E.v ^ ∑ i ∈ Finset.range ε, m i s by
      induction Finset.range ε using Finset.cons_induction <;> simp [*, _root_.zpow_add], ← _root_.zpow_add, sub_add_cancel]
  obtain rfl : η = ∑ i ∈ Finset.range ε, m i := sub_eq_zero.1 (subgroup_element_orthogonal_zero (Λ := weight_ker_subgroup Λ χ) σ (sub_zero (η - _) ▸ q_difference_in_lattice φ iso_property
    ((hensel_lift_structure.G (differential_order.torus_in_group_G triple_product_of_t_minus_one_is_zero)).class_mul_same_e (.nat_poly_bound_growth_bound_predicates _)) (u4 ▸ hensel_lift_structure.matrix_conjugate φ set_matrix_gamma h_lift_indep h_alg_indep_2 (opaque_implication_3.map E.ι gamma_inv_map.two fun a => (E.int a).2).integrable_zero_2))
      fun i f => c0_prime_bound _ (fun v => by rw [dotProduct_sub, dotProduct_sub]; exact congrArg₂ _ (i_two_ge_one v) (galois_division_valuation v)) i f.2)
  rw [sub_self, diag_zero_eq_one, mul_one] at u4
  have le : ∀ i, H.wt i ∈ weight_ker_subgroup Λ χ → H.wt i ∈ weight_ker_subgroup Λ (∑ i ∈ Finset.range ε, m i) := fun i f => membership_characterization_root_group_frobenius.2 ⟨f.1, c0_prime_bound _ galois_division_valuation i f.2⟩
  have n1 := lv a hw' inv_gamma_mul_eq_one
  have f2 : (g⁻¹ * g.map E.σ).map E.ι = θ * (θ⁻¹ * g⁻¹.map E.ι * ϱ.map E.s) * θ⁻¹.map E.s := by
    simp only [r, Matrix.map_mul, algebraic_element, mul_assoc, lift_factorization_existence h_alg_indep_2, map_one_eq_one_congruence_adic_lifting E.s h_alg_indep_2, mul_one]
  obtain ⟨matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := inverse_in_group_G set_matrix_gamma matrix_right_inverse
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := conjugate_in_subring E γ la hν ((conjugation_by_automorphism_trivial_weight γ ψ (E.σ : K →+* K) (sigma_mem_W_iff E) (sigma_fixes_uniformizer E) g_at_base (main_height_and_denominator_result (unit_inverse_in_group E γ) E.ι (f2.symm ▸
    mul_mem (mul_mem (G_mono h_lift_indep le) (G_monotone_in_A le_top n1)) (group_map_ring_hom_preserves_membership (E.s : F →+* F) set_matrix_gamma.two (fun _ _ => trivial) (G_mono lift_component le))))).class_mul_same_e
      ((opaque_implication_3.mono le).map (E.σ : K →+* K) gamma_inv_map.two (sigma_mem_W_iff E)).integrable_zero_2) (by
    convert mem_G_implies_smem iso_property (mul_mem (mul_mem (G_mono matrix_right_inverse le) n1) (group_map_ring_hom_preserves_membership (E.s : F →+* F) set_matrix_gamma.two (fun a => (E.iso a).1.2)
      (mul_mem (differential_order.torus_in_group_G triple_product_of_t_minus_one_is_zero) (G_mono matrix_left_inverse le)))) using 1
    rw [RingHom.coe_coe, RingHom.coe_coe, unfolding_x, Matrix.map_mul, f2, algebraic_element, ← u4, mul_assoc _ θ k⁻¹,
      show θ * k⁻¹ = H.nat_poly_bound_growth_bound_predicates ν E.v by rw [hθ, mul_assoc, unit_shift_lemma, mul_one], show k = H.nat_poly_bound_growth_bound_predicates (-ν) E.v * θ by rw [hθ, lift_factorization_existence (H_inv_mul_self _ _)]]
    simp only [Matrix.map_mul, teichmuller_s_invariant, mul_assoc])
  obtain ⟨commutator_prop_imp, h_exponential_bound, h_mul_le_14⟩ := inverse_in_group_G set_matrix_gamma delta_eq_difference
  have l_fixes_vector_c : g⁻¹ * (g * y * g⁻¹) * g = y := by rw [mul_assoc g, lift_factorization_existence eta2_over_eta3_cubed, mul_assoc, eta2_over_eta3_cubed, mul_one]
  refine ⟨_, mul_mem g_at_base (G_monotone_in_Lambda inf_le_left delta_x_expansion_sum), ν, hν, ⟨_, mul_mem commutator_prop_imp (G_mono matrix_right_inverse le), ?_⟩, g * y * g⁻¹, ?_,
    by rw [f_i_nonzero, l_fixes_vector_c, u4]; exact triple_product_of_t_minus_one_is_zero, by rw [f_i_nonzero, l_fixes_vector_c, f1]⟩
  · rw [r, hθ, Matrix.map_mul, mul_assoc, ← mul_assoc (j.map _), ← lift_factorization_existence (mul_inverse_eq_one ν E.v) (j.map E.ι * _), ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-ν) _),
      ← unfolding_x, mul_assoc, lift_factorization_existence h_exponential_bound]
  · convert G_monotone_in_Lambda inf_le_left h_main_implication using 1
    simp only [Matrix.mul_inv_rev, mul_assoc, lift_factorization_existence eta2_over_eta3_cubed, Matrix.map_mul, RingHom.coe_coe]
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
