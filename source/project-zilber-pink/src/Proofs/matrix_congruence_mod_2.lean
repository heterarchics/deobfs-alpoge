import Proofs.graded_hopf_torus_diag
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation poly_q)
variable {n l : ℕ} {H : graded_structure n l} {Λ Λ' : lie_algebra_basis_structure l} {ν μ ρ q : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {M M' N N' : sq_matrix n R} {v : Rˣ}
def matrix_subring_image (A : Subring R) : Subring (sq_matrix n R) := (A.subtype.mapMatrix : sq_matrix n A →+* sq_matrix n R).range
theorem mem_matrix_iff_entrywise : M ∈ matrix_subring_image A ↔ ∀ i j, M i j ∈ A :=
  ⟨fun ⟨M', e⟩ i j => e ▸ (M' i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem smem_smul_mem_smem {a : R} (h : a ∈ A) (k : M ∈ matrix_subring_image A) : a • M ∈ matrix_subring_image A := mem_matrix_iff_entrywise.2 fun i j => mul_mem h (mem_matrix_iff_entrywise.1 k i j)
theorem mem_G_implies_smem (γ : conjunction_prop_special_vectors_and_weights H A) (h : M ∈ G H Λ A) : M ∈ matrix_subring_image A := mem_matrix_iff_entrywise.2 (differential_order.G_entries_in_A γ.d.two h)
variable (A v) in
def transfer_structure_embedding_tower_proportionality (M N : sq_matrix n R) : Prop := v⁻¹.1 • (M - N) ∈ matrix_subring_image A
theorem transfer_structure_embedding_tower_proportionality.rfl : transfer_structure_embedding_tower_proportionality A v M M := by rw [transfer_structure_embedding_tower_proportionality, sub_self, smul_zero]; exact zero_mem _
theorem transfer_structure_embedding_tower_proportionality.mul (h : transfer_structure_embedding_tower_proportionality A v M N) (h' : transfer_structure_embedding_tower_proportionality A v M' N') (a : M' ∈ matrix_subring_image A) (b : N ∈ matrix_subring_image A) : transfer_structure_embedding_tower_proportionality A v (M * M') (N * N') := by
  convert add_mem (mul_mem h a) (mul_mem b h') using 1
  rw [transfer_structure_embedding_tower_proportionality, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
theorem transfer_structure_embedding_tower_proportionality.proj_first_component (h : transfer_structure_embedding_tower_proportionality A v M N) (a : v.1 ∈ A) (b : N ∈ matrix_subring_image A) : M ∈ matrix_subring_image A := by
  simpa [smul_smul] using add_mem (smem_smul_mem_smem a h) b
theorem transfer_structure_embedding_tower_proportionality.matrix_conjugate (h : transfer_structure_embedding_tower_proportionality A v M N) {k k' : sq_matrix n R} (a : k ∈ matrix_subring_image A) (b : k' ∈ matrix_subring_image A) : transfer_structure_embedding_tower_proportionality A v (k * M * k') (k * N * k') := by
  convert mul_mem (mul_mem a h) b using 1
  rw [transfer_structure_embedding_tower_proportionality, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
theorem unit_mul_mem_iff {e : Rˣ} (h : e ∈ A.toSubmonoid.units) {x : R} : x * e ∈ A ↔ x ∈ A :=
  ⟨fun k => Units.mul_inv_cancel_right x e ▸ mul_mem k h.2, fun k => mul_mem k h.1⟩
theorem weight_zero_cross_relation (γ : conjunction_prop_special_vectors_and_weights H A) {i j} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ c ∈ A, ∀ a : Rˣ,
    ∃ s ∈ def_root_group_frobenius H Λ ⊤, x H i a.1 = x H j (c * a⁻¹.1) * s * x H j (c * a⁻¹.1) := by
  have δ := (γ.map A.subtype).d.tohypothesis_structure_nonzero_weights
  have hj := wt_sum_zero_ne_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ.d.matrix_block_embedding j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := unit_factor_two γ.d.tohypothesis_structure_nonzero_weights hm
  obtain ⟨r, r1, r2⟩ := unit_has_inverse_in_subring up
  replace hp := congrArg A.subtype hp
  rw [map_mul, map_ofNat, map_intCast] at hp
  refine ⟨r, r1, fun a => ⟨_, ⟨root_element_product_in_group c (wt_sum_zero_mem_of_mem e h) (-(r * a⁻¹.1)) a.1, _, quadratic_form_identity_root_group_frobenius δ c hp (by
    rw [mul_neg, ← mul_assoc, show A.subtype p * r = 1 from r2, one_mul, neg_mul, a.inv_mul]), _, generator_membership c (wt_sum_zero_mem_of_mem e h),
      fun _ => _root_.rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 (x_mul_neg_x_eq_one δ hj _), mul_one, ← mul_assoc, x_mul_neg_x_eq_one δ hj, one_mul]
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring F} {v : Fˣ} {g : sq_matrix n F}
instance : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
theorem iff_congruent_mod_v : poly_q O v g ↔ transfer_structure_embedding_tower_proportionality O.toSubring v g 1 := by
  simp only [poly_q, transfer_structure_embedding_tower_proportionality, mem_matrix_iff_entrywise, div_eq_inv_mul, Units.val_inv_eq_inv_val]
  rfl
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom (d : discrete_valuation_ring_with_uniformizer O v) (a : O) : a ∈ maximalIdeal O ↔ v⁻¹.1 * a.1 ∈ O := by
  obtain ⟨-, h, e⟩ := d
  rw [e, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, f⟩ => f ▸ (v.inv_mul_cancel_left b.1).symm ▸ b.2, fun k => ⟨⟨_, k⟩, Subtype.ext (v.mul_inv_cancel_left _).symm⟩⟩
theorem drop_first_variable_ring_hom (d : discrete_valuation_ring_with_uniformizer O v) {M : sq_matrix n O.toSubring} :
    (residue O.toSubring).mapMatrix M = 1 ↔ transfer_structure_embedding_tower_proportionality O.toSubring v (O.toSubring.subtype.mapMatrix M) 1 := by
  rw [transfer_structure_embedding_tower_proportionality, ← map_one (residue O.toSubring).mapMatrix, ← map_one O.toSubring.subtype.mapMatrix, ← sub_eq_zero, ← map_sub,
    ← map_sub, mem_matrix_iff_entrywise, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (residue_eq_zero_iff _).trans (residue_zero_iff_valuation_lt_one_etale_ring_hom d _)
theorem decomposition_congruent_to_one (γ : conjunction_prop_special_vectors_and_weights H O.toSubring) (d : discrete_valuation_ring_with_uniformizer O v) (h : g ∈ G H Λ ⊤) (c : transfer_structure_embedding_tower_proportionality O.toSubring v g 1) :
    ∃ a ∈ p_adic_field_data H Λ ⊤ (-1), ∃ t ∈ T H O.toSubring, ∃ a' ∈ p_adic_field_data H Λ ⊤ 1, g = a * t * a' ∧ transfer_structure_embedding_tower_proportionality O.toSubring v a 1 ∧
      transfer_structure_embedding_tower_proportionality O.toSubring v a' 1 := by
  obtain ⟨M, m, rfl⟩ := differential_order.G_over_A_lifts_to_top γ.d.two (γ.d.int h (mem_matrix_iff_entrywise.1 (c.proj_first_component (monic_polynomial_eval d).mem (one_mem _))))
  obtain ⟨M', m', e⟩ := G_has_inverses γ.d.tohypothesis_structure_nonzero_weights m
  rw [← drop_first_variable_ring_hom d] at c
  obtain ⟨a, a1, t, t1, a', a2, rfl⟩ := γ.x.div_nat_map γ.d (residue _) (fun a b => all_ones_satisfies_weight_condition (Λ := ⊤) γ.d.constant_direction_field a b trivial)
    (group_elements_satisfy_homogeneous_degree_bound γ.d.tohypothesis_structure_nonzero_weights m) e (G_subset m) (G_subset m') c
  rw [map_mul, map_mul] at c ⊢
  obtain ⟨f, -, f'⟩ := is_lift_unique (γ.map (residue _)).d (one_mem _) one_in_subgroup (by rw [one_mul, mul_one, good_pair_structure_is_idempotent]) (one_mem _)
    (unit_group_map_ring_hom_preserves_membership _ γ.d.two a1) (T_map_subring _ (fun _ _ => trivial) t1) (unit_group_map_ring_hom_preserves_membership _ γ.d.two a2) (by rw [one_mul, one_mul]; exact c.symm)
  exact ⟨_, unit_group_map_ring_hom_preserves_membership _ γ.d.two a1, _, T_map_subring _ (fun a _ => a.2) t1, _, unit_group_map_ring_hom_preserves_membership _ γ.d.two a2, rfl, (drop_first_variable_ring_hom d).1 f.symm, (drop_first_variable_ring_hom d).1 f'.symm⟩
end
variable (E : bounded_degree_condition_witness_weighted_valuation p ε K F) {a : K} {r : ℤ} {g g' : sq_matrix n K}
def E_ring_hom_W_to_O : E.W.toSubring →+* E.O.toSubring := (E.ι.comp E.W.toSubring.subtype).codRestrict _ fun a => (E.int a).2 a.2
include E in
theorem origin_point : (0 : ℤ) < ε := Int.natCast_pos.2 E.laurent_quotient_is_power_series.2.2.2.2.2
theorem units_map_uniformizer : Units.map E.ι E.ϖ = E.v ^ (ε : ℤ) := Units.ext (by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, E.laurent_quotient_is_power_series.2.2.2.1, ← map_natCast E.ι, ← E.laurent_quotient_is_power_series.2.2.1]; rfl)
theorem uniformizer_power_embedding (s : ℤ) : E.ι (E.ϖ ^ s).1 = (E.v ^ (ε * s)).1 := by
  rw [_root_.zpow_mul, ← units_map_uniformizer, ← map_zpow]; rfl
theorem hilbert_symbol_scaling (q) : (H.nat_poly_bound_growth_bound_predicates q E.ϖ).map E.ι = H.nat_poly_bound_growth_bound_predicates ((ε : ℤ) • q) E.v := (phi_map_matrix_commutes E.ι q _).trans (by rw [units_map_uniformizer, map_smul_commute])
theorem val (h : a ≠ 0) : ∃ s : ℤ, (a ∈ E.W ↔ 0 ≤ s) ∧ ∀ r : ℤ, E.ι a * (E.v ^ r).1 ∈ E.O ↔ 0 ≤ ε * s + r := by
  obtain ⟨s, e, b, f⟩ := (monic_polynomial_eval E.laurent_quotient_is_power_series.1).fac (Units.mk0 a h)
  obtain rfl : a = (E.ϖ ^ s).1 * e := congrArg Units.val f
  refine ⟨s, (unit_mul_mem_iff b).trans ((monic_polynomial_eval E.laurent_quotient_is_power_series.1).pow s), fun r => ?_⟩
  rw [map_mul, mul_right_comm, uniformizer_power_embedding, ← Units.val_mul, ← _root_.zpow_add]
  refine Iff.trans ⟨fun k => ?_, fun k => mul_mem k ((E.int e.1).2 b.1)⟩ ((monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).pow _)
  have := mul_mem k ((E.int e⁻¹.1).2 b.2)
  rwa [mul_assoc, ← map_mul, e.mul_inv, map_one, mul_one] at this
theorem membership_in_W_from_valuation (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : r < ε) : a ∈ E.W := (eq_or_ne a 0).elim (· ▸ zero_mem _) fun z =>
  let ⟨_, b, c⟩ := val E z; b.2 (by_contra fun f => by nlinarith [(c r).1 h, origin_point E])
theorem valuation_descent (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : ¬(ε : ℤ) ∣ r) : E.ι a * (E.v ^ (r - 1)).1 ∈ E.O := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨s, -, c⟩ := val E z
  have : ε * s + r ≠ 0 := fun f => k ⟨-s, by linarith⟩
  exact (c _).2 (by have := (c r).1 h; omega)
theorem subring_membership_equiv : g.map E.ι ∈ matrix_subring_image E.O.toSubring ↔ g ∈ matrix_subring_image E.W.toSubring := by
  rw [mem_matrix_iff_entrywise, mem_matrix_iff_entrywise]
  exact forall₂_congr fun i j => E.int _
variable (H ν) in
def iterated_power_tower_bounded_height_finiteness : sq_matrix n K →* sq_matrix n F where
  toFun g := H.nat_poly_bound_growth_bound_predicates (-ν) E.v * g.map E.ι * H.nat_poly_bound_growth_bound_predicates ν E.v
  map_one' := by rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, H_inv_mul_self]
  map_mul' a b := by simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (H.nat_poly_bound_growth_bound_predicates ν E.v), mul_inverse_eq_one, one_mul]
theorem unfolding_x : iterated_power_tower_bounded_height_finiteness H ν E g = H.nat_poly_bound_growth_bound_predicates (-ν) E.v * g.map E.ι * H.nat_poly_bound_growth_bound_predicates ν E.v := rfl
theorem conjugation_entry_formula (i j) : iterated_power_tower_bounded_height_finiteness H ν E g i j = E.ι (g i j) * (E.v ^ (H.wt i ⬝ᵥ -ν + H.wt j ⬝ᵥ ν)).1 := diag_conjugation_entrywise _ _ _ i j
variable (γ : conjunction_prop_special_vectors_and_weights H E.W.toSubring)
include γ
theorem unit_inverse_in_group : conjunction_prop_special_vectors_and_weights H K := γ.map E.W.toSubring.subtype
theorem isomorphism_property_O : conjunction_prop_special_vectors_and_weights H E.O.toSubring := γ.map (E_ring_hom_W_to_O E)
theorem isomorphism_property_F : conjunction_prop_special_vectors_and_weights H F := (unit_inverse_in_group E γ).map E.ι
theorem group_preservation_top (h : g ∈ G H Λ ⊤) : g.map E.ι ∈ G H Λ ⊤ := group_map_ring_hom_preserves_membership _ (unit_inverse_in_group E γ).d.two (fun _ _ => trivial) h
theorem group_preservation_W_to_O (h : g ∈ G H Λ E.W.toSubring) : g.map E.ι ∈ G H Λ E.O.toSubring := group_map_ring_hom_preserves_membership _ (unit_inverse_in_group E γ).d.two (fun a => (E.int a).2) h
theorem transform_preserves_group_membership (h : g ∈ G H Λ ⊤) : iterated_power_tower_bounded_height_finiteness H ν E g ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (differential_order.torus_in_group_G (mem_T _ _)) (group_preservation_top E γ h)) (differential_order.torus_in_group_G (mem_T _ _))
theorem transform_preserves_unitary_membership {Ψ} (h : g ∈ U H ⊤ Ψ) : iterated_power_tower_bounded_height_finiteness H ν E g ∈ U H ⊤ Ψ := diag_conjugation_preserves_unipotent (unit_group_map_ring_hom_preserves_membership _ (unit_inverse_in_group E γ).d.two h)
theorem transform_of_basis_vector (i) : iterated_power_tower_bounded_height_finiteness H ν E (x H i a) = x H i (E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) := by
  rw [unfolding_x, show (x H i a).map E.ι = _ from map_x_component E.ι (unit_inverse_in_group E γ).d.two i a, group_element_root_vector_commutation, mul_assoc, H_inv_mul_self, mul_one, mul_comm]
variable (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε)
include hν
theorem pair_compat (h : g ∈ G H Λ ⊤) (c : transfer_structure_embedding_tower_proportionality E.O.toSubring E.v (iterated_power_tower_bounded_height_finiteness H ν E g) 1) : g ∈ G H Λ E.W.toSubring := by
  have r : PerfectoidData H Λ 1 := all_ones_satisfies_weight_condition γ.d.constant_direction_field
  obtain ⟨a, a1, t, t1, a', a2, e, c1, c2⟩ := decomposition_congruent_to_one (isomorphism_property_O E γ) E.laurent_quotient_is_power_series.2.1 (transform_preserves_group_membership E γ h) c
  refine γ.d.int h (mem_matrix_iff_entrywise (A := E.W.toSubring).1 ?_)
  obtain ⟨u, b, s, ⟨s1, w, s2, -⟩, u', b', rfl⟩ := (unit_inverse_in_group E γ).d.double_unipotent_decomposition r.neg_2 r h
  rw [map_mul, map_mul] at e
  obtain ⟨rfl, f, rfl⟩ := is_lift_unique (isomorphism_property_F E γ).d (transform_preserves_unitary_membership E γ b) (group_elements_satisfy_homogeneous_degree_bound (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights (transform_preserves_group_membership E γ s1)) (by
    have := spanning_communicator_condition.eval_shift_hom (w := w) (g := iterated_power_tower_bounded_height_finiteness H ν E s) (fun i j f => by rw [conjugation_entry_formula, s2 i j f, map_zero, zero_mul]) 0
    rwa [map_zero] at this) (transform_preserves_unitary_membership E γ b') a1 (torus_mem_top t1) a2 e
  have k : ∀ {ρ u}, u ∈ p_adic_field_data H Λ ⊤ ρ → transfer_structure_embedding_tower_proportionality E.O.toSubring E.v (iterated_power_tower_bounded_height_finiteness H ν E u) 1 → u ∈ matrix_subring_image E.W.toSubring := fun b c =>
    mem_matrix_iff_entrywise.2 (γ.d.graded_element_entries_in_A b fun i j z => by
      obtain rfl | d := eq_or_ne i j
      · exact (diagonal_entries_are_one (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights b i).symm ▸ one_mem _
      have := mem_matrix_iff_entrywise.1 c i j
      rw [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne d, sub_zero, conjugation_entry_formula, smul_eq_mul, mul_comm, mul_assoc,
        ← Units.val_mul, ← _root_.zpow_sub_one] at this
      exact membership_in_W_from_valuation E this (by rw [z, zero_dotProduct, dotProduct_neg]; have := abs_le.1 (hν i); omega))
  refine mul_mem (mul_mem (k b c1) ((subring_membership_equiv E).1 ?_)) (k b' c2)
  rw [show s.map E.ι = t by
    rw [← mul_one t, ← mul_inverse_eq_one ν E.v, ← mul_assoc, T_H_A_commutative (torus_mem_top t1) (mem_T _ _), ← f, unfolding_x]
    simp only [mul_assoc, mul_inverse_eq_one, mul_one]
    rw [← mul_assoc, mul_inverse_eq_one, one_mul]]
  exact mem_G_implies_smem (isomorphism_property_O E γ) (differential_order.torus_in_group_G (Λ := Λ) t1)
theorem theta_proportionality (L : ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν) (h : hensel_lift_structure H Λ E.W.toSubring E.ϖ g 0)
    (c : iterated_power_tower_bounded_height_finiteness H ν E g ∈ matrix_subring_image E.O.toSubring) : ∃ k ∈ G H Λ' E.W.toSubring, transfer_structure_embedding_tower_proportionality E.O.toSubring E.v (iterated_power_tower_bounded_height_finiteness H ν E g) (k.map E.ι) := by
  have σ := γ.d.constant_direction_field
  have gamma_inv_map := (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  have φ := monic_polynomial_eval E.laurent_quotient_is_power_series.2.1
  have ci : ∀ {k}, k ∈ G H Λ' E.W.toSubring → k.map E.ι ∈ matrix_subring_image E.O.toSubring := fun a => (subring_membership_equiv E).2 (mem_G_implies_smem γ a)
  let J : Submonoid (sq_matrix n K) :=
    { carrier := {g | ∃ k ∈ G H Λ' E.W.toSubring, transfer_structure_embedding_tower_proportionality E.O.toSubring E.v (iterated_power_tower_bounded_height_finiteness H ν E g) (k.map E.ι)}
      one_mem' := ⟨1, one_mem _, by rw [map_one, Matrix.map_one _ E.ι.map_zero E.ι.map_one]; exact .rfl⟩
      mul_mem' := fun ⟨k, a, b⟩ ⟨k', a', b'⟩ => ⟨_, mul_mem a a', by
        rw [map_mul, Matrix.map_mul]
        exact b.mul b' (b'.proj_first_component φ.mem (ci a')) (ci a)⟩ }
  have h_mem_24 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1 ∈ E.O → x H i a ∈ J := fun i a i0 i_two_ge_one b => by
    by_cases d : (ε : ℤ) ∣ H.wt i ⬝ᵥ -ν
    · obtain ⟨s, e⟩ := id d
      rw [e, ← uniformizer_power_embedding, ← map_mul] at b
      refine ⟨_, differential_order.root_elem_in_group_G i0 ((L _).2 ⟨i_two_ge_one, by rwa [dotProduct_neg, dvd_neg] at d⟩) ((E.int _).1 b), ?_⟩
      rw [transform_of_basis_vector E γ, e, ← uniformizer_power_embedding, ← map_mul, ← map_x_component E.ι gamma_inv_map.two]
      exact .rfl
    refine ⟨1, one_mem _, ?_⟩
    rw [transform_of_basis_vector E γ, Matrix.map_one _ E.ι.map_zero E.ι.map_one]
    refine map_x_component E.O.toSubring.subtype (isomorphism_property_O E γ).d.two i ⟨_, b⟩ ▸ (drop_first_variable_ring_hom E.laurent_quotient_is_power_series.2.1).1 ?_
    rw [map_x_component _ (isomorphism_property_O E γ).d.two, (residue_eq_zero_iff (R := E.O.toSubring) _).2 ((residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.2.1 _).2 (by
      have := valuation_descent E b d
      rwa [_root_.zpow_sub_one, Units.val_mul, ← mul_assoc, mul_comm] at this)), x_at_zero_is_one]
  obtain ⟨u, u1, _, ⟨s, s0, j, delta_x_expansion_sum, delta_eq_difference, rfl⟩, rfl⟩ := diophantine_union gamma_inv_map σ (Z := {z | ∃ s ∈ def_root_group_frobenius H Λ ⊤, ∃ j ∈ J, j ∈ U H ⊤ Λ ∧ z = s * j}) (by
    rintro i j hi matrix_right_inverse e a _ ⟨s, ⟨s1, w, s2⟩, y, one_le_y_x, y2, rfl⟩
    obtain ⟨i', c, e1, p1, p2, two_pow_le_ack_three⟩ := s2.1.pass gamma_inv_map s1 hi matrix_right_inverse
    obtain ⟨j', -, e2, q_bracket_bound, pm_identity, -⟩ := s2.1.pass gamma_inv_map s1 (wt_sum_zero_ne_zero e hi) (wt_sum_zero_mem_of_mem e matrix_right_inverse)
    have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
    rw [← mul_assoc, two_pow_le_ack_three]
    generalize c * a = a
    by_cases f : E.ι a * (E.v ^ (H.wt i' ⬝ᵥ -ν)).1 ∈ E.O
    · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, mul_mem (h_mem_24 _ _ p1 p2 f) one_le_y_x, mul_mem (differential_order.root_elem_in_unipotent p1 p2 trivial) y2, rfl⟩, by
        rw [x_at_zero_is_one, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => f (by simp [z])
    obtain ⟨c, c1, c2⟩ := weight_zero_cross_relation γ p1 p2 e'
    obtain ⟨s', r1, r2⟩ := c2 a
    refine ⟨s j j' * (c * a⁻¹.1), _, ⟨_, def_root_group_frobenius.mul ⟨s1, w, s2⟩ r1, _, mul_mem (h_mem_24 j' (c * a⁻¹.1) q_bracket_bound pm_identity ?_) one_le_y_x,
      mul_mem (differential_order.root_elem_in_unipotent q_bracket_bound pm_identity trivial) y2, rfl⟩, ?_⟩
    · rw [map_mul, mul_assoc, weight_dot_product_negation e', _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        ← mul_inv]
      exact mul_mem ((E.int c).2 c1) ((E.O.mem_or_inv_mem _).resolve_left f)
    · rw [r2]
      simp only [← mul_assoc, s2.1.conj (group_elements_satisfy_homogeneous_degree_bound gamma_inv_map s1) q_bracket_bound (show H.wt j = w (H.wt j') by rw [e2, w.apply_symm_apply])])
    (all_ones_satisfies_weight_condition σ) ⟨1, def_root_group_frobenius.tor (one_mem _), 1, one_mem _, one_mem _, (one_mul _).symm⟩ (by
      rintro t _ ⟨s, a, u, b, c, rfl⟩
      exact ⟨_, def_root_group_frobenius.mul (def_root_group_frobenius.tor (diagonal_in_full_torus t)) a, u, b, c, (mul_assoc _ _ _).symm⟩) h.lift_zero_mem
  obtain ⟨q, s, s1, w, s2, rfl⟩ := element_in_group_decomposition (monic_polynomial_eval E.laurent_quotient_is_power_series.1) γ s0
  obtain ⟨μ, hμ⟩ := dual_rep w ν
  have hq := q_difference_in_lattice (monic_polynomial_eval E.laurent_quotient_is_power_series.1) γ ((hensel_lift_structure.p_adic_field_data u1).class_mul_same_e (((hensel_lift_structure.nat_poly_bound_growth_bound_predicates q).congruence_mul_left (.G s1)).congruence_mul_left (.U delta_eq_difference))) h
  have e1 : iterated_power_tower_bounded_height_finiteness H ν E (H.nat_poly_bound_growth_bound_predicates q E.ϖ * s) = H.nat_poly_bound_growth_bound_predicates (-ν + (ε : ℤ) • q + μ) E.v * s.map E.ι := by
    rw [unfolding_x, Matrix.map_mul, hilbert_symbol_scaling, ← mul_assoc, add_apply_2, mul_assoc, spanning_communicator_condition.nat_poly_bound_growth_bound_predicates (w := w) (g := s.map E.ι)
      (fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero) hμ, ← mul_assoc, add_apply_2]
  obtain ⟨y, one_le_y_x, y2⟩ := G_has_inverses set_matrix_gamma (mul_mem (group_preservation_W_to_O E γ s1) ((isomorphism_property_O E γ).d.int (transform_preserves_group_membership (ν := ν) E γ (U_le_G delta_eq_difference))
    (mem_matrix_iff_entrywise.1 (delta_x_expansion_sum.elim fun _ a => a.2.proj_first_component φ.mem (ci a.1)))))
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := (isomorphism_property_O E γ).d.factorization_membership (transform_preserves_unitary_membership (ν := ν) E γ u1) (mem_T (-ν + (ε : ℤ) • q + μ) E.v) (mem_matrix_iff_entrywise.1 (by
    have := mul_mem c (mem_G_implies_smem (isomorphism_property_O E γ) one_le_y_x)
    rwa [map_mul, map_mul, e1, mul_assoc (H.nat_poly_bound_growth_bound_predicates _ _), ← mul_assoc, mul_assoc _ _ y, y2, mul_one] at this))
  have e2 := eq_smul_up_at_zero φ σ fun i => by
    have := differential_order.G_entries_in_A (isomorphism_property_O E γ).d.two (differential_order.torus_in_group_G (Λ := Λ) k_leq_R_bound) i i
    rwa [graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_apply_eq] at this
  obtain ⟨s', cancellation_mod_three, existence_bound_nat_param⟩ := G_has_inverses gamma_inv_map s1
  obtain ⟨ω, one_le_I_one, one_le_two_pow_nat⟩ := approximation_extension_special_vectors_and_weights (Λ' := Λ') σ (origin_point E) (sub_zero q ▸ hq) (fun i a => ⟨hν i, fun b => (L _).2 ⟨a, b⟩⟩) (μ := μ) (fun i _ => by
    obtain ⟨i', e, -⟩ := (s2.action_preserves_membership existence_bound_nat_param).ex gamma_inv_map cancellation_mod_three i
    rw [← w.apply_symm_apply (H.wt i), hμ, ← e]
    exact hν i') (by rw [eq_neg_of_add_eq_zero_right e2]; abel)
  obtain ⟨k, matrix_right_inverse, w', matrix_left_inverse, unit_shift_lemma⟩ := subgroup_element_extension γ.x one_le_I_one
  obtain ⟨k', pair_four_eq_neg_2, K_difference_in_span⟩ := G_has_inverses gamma_inv_map matrix_right_inverse
  refine (mul_mem ?_ (mul_mem ⟨s, ?_, by rw [e1, e2, diag_zero_eq_one, one_mul]; exact .rfl⟩ delta_x_expansion_sum) : _ ∈ J)
  · obtain ⟨s, nd, -, hs⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ 1 0)
    obtain ⟨a, ⟨a0, rfl⟩, -⟩ := gamma_inv_map.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs ((graded_piece_characterization gamma_inv_map).1 u1)
    refine filtration_element_in_submonoid fun i c => h_mem_24 i _ (filtration_element_nonzero_algebraic_group_decomposition ((hs i).1 c)) ((hs i).1 c).1 (membership_transfer_from_F_entries set_matrix_gamma (isomorphism_property_O E γ).d.tohypothesis_structure_nonzero_weights nd hs
      (a := fun i => E.ι (a i) * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) (fun i c => by rw [a0 i c, map_zero, zero_mul]) ?_ i)
    have := differential_order.G_entries_in_A (isomorphism_property_O E γ).d.two (differential_order.mem_G_of_mem_G_prime bound_iterated)
    simpa only [algebraic_group_decomposition.F, map_list_prod, List.map_map, Function.comp_def, transform_of_basis_vector E γ] using this
  · rw [← one_mul s, ← mul_eq_one_comm.1 K_difference_in_span, mul_assoc]
    exact mul_mem pair_four_eq_neg_2 (G_mono (group_membership_with_weight_condition γ.x γ.d (ν := ν) (mul_mem (G_mono matrix_right_inverse fun i a => ((L _).1 a).1) s1) fun a b f =>
      matrix_left_inverse.mul s2 a b fun z => f (by rw [z, AddEquiv.trans_apply, unit_shift_lemma, one_le_two_pow_nat, hμ])) fun i a =>
        (L _).2 ⟨a.1, (membership_characterization_root_group_frobenius.1 a).2 ▸ dvd_zero _⟩)
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
