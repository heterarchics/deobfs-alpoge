import Proofs.fibonacci_growth_bounds
import Proofs.discriminant_ideal_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.bounded_integral_element_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.dense_subfield_structure_def almost_complex_lattice_automorphic.dense_subfield_structure_def.bounded_integral_element_bounds fast_growing_bounds_algebraic.K.bounded_integral_element_bounds NumberField Polynomial Module IntermediateField
variable {b l : ℕ} {F : ℕ → ℕ}

instance cyclotomic_field_is_number_field_instance (b : ℕ) : NumberField (adjoin_set_from_b b) := {}
theorem cyclotomic_field_is_normal_extension (b : ℕ) : Normal ℚ (adjoin_set_from_b b) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
  rw [IntermediateField.minpoly_eq]
  exact splits_of_mem_adjoin ℚ ℂ (fun z h => ⟨(algebraic_from_coplurality h).isIntegral, splits_of_splits (IsAlgClosed.splits _) fun r m =>
    subset_adjoin _ _ (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (aeval_map_algebraMap ℚ r P).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans k.2.2.2)) (aeval_eq_zero_of_mem_rootSet m))⟩)⟩) x.2⟩
instance cyclotomic_field_is_galois_instance (b : ℕ) : @IsGalois ℚ _ (adjoin_set_from_b b) _ DivisionRing.toRatAlgebra := @IsGalois.mk ℚ _ (adjoin_set_from_b b) _ DivisionRing.toRatAlgebra _ (cyclotomic_field_is_normal_extension b)
theorem exists_primitive_root_in_cyclotomic (p_adic_prime_nonzero : l ≠ 0) (h : l ≤ b) : ∃ ζ : adjoin_set_from_b b, IsPrimitiveRoot ζ l :=
  have r := Complex.isPrimitiveRoot_exp l p_adic_prime_nonzero
  ⟨⟨_, algebraic_in_bounded_set ⟨X ^ l - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero p_adic_prime_nonzero) 1, natDegree_X_pow_sub_C.le, fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C, abs_le]; split_ifs <;> omega, by simp [r.1]⟩ h⟩,
    .of_map_of_injective (f := (adjoin_set_from_b b).val) r Subtype.val_injective⟩
theorem cyclotomic_field_totally_complex (h : 4 ≤ b) : IsTotallyComplex (adjoin_set_from_b b) := (exists_primitive_root_in_cyclotomic four_ne_zero h).elim fun _ r =>
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) r)
theorem cyclotomic_field_divisibility_conditions (h : 4 ≤ b) : K.bounded_integral_element_bounds.OpSubgroupStructure b 6 (finrank ℚ (adjoin_set_from_b b)) ∧ K.bounded_integral_element_bounds.OpSubgroupStructure b 151 (graded_alg_hom_iterated (adjoin_set_from_b b)) := by
  have := (index_type_constructor K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality h (root_set_finite_in_char_zero b).toFinset fun z => (root_set_finite_in_char_zero b).mem_toFinset.1).2
  rw [Set.Finite.coe_toFinset] at this
  obtain ⟨d, _, -, M, -, m, -, -, -, -, -, -, D, -⟩ := this
  have t : K.bounded_integral_element_bounds.OpSubgroupStructure b 0 2 := ⟨h, le_trans (by omega) h⟩
  exact ⟨d, (((t.pow d).mul m).mono (by omega)).of_exists_and_bound (Nat.mul_le_mul_left _ (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le D)))⟩
theorem membership_transfer_mod_N {i j c x : ℕ} (h : K.bounded_integral_element_bounds.OpSubgroupStructure b j c) (k : K.bounded_integral_element_bounds.OpSubgroupStructure c i x) : K.bounded_integral_element_bounds.OpSubgroupStructure b (i + j) x := ⟨h.1, k.2.trans (by
  rw [Function.iterate_add_apply]
  exact Monotone.iterate (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)) i h.2)⟩

theorem map_complement (e : ℕ) : e ≠ 0 → ∀ b k, 4 ≤ b → e ≤ b → ∃ b', K.bounded_integral_element_bounds.OpSubgroupStructure b (700 * e) b' ∧ ∃ i φ, monic_weighted_homogeneous_structure (morphism_compatibility_structure (adjoin_set_from_b b) b) (morphism_compatibility_structure (adjoin_set_from_b b') b') k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ b k h _ => ⟨b, .mono (k := 0) ⟨h, le_rfl⟩ (by omega), k, _, relation_subset_identity subset_rfl⟩
  | prime_mul l e p ih =>
    intro z b k h le
    have e0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul z)
    have lb := (Nat.le_mul_of_pos_right l e0).trans le
    have prime_bound := (Nat.le_mul_of_pos_left e p.pos).trans le
    obtain ⟨ζ, r⟩ := exists_primitive_root_in_cyclotomic p.ne_zero lb
    have := cyclotomic_field_totally_complex h
    obtain ⟨d, m⟩ := cyclotomic_field_divisibility_conditions h
    have o : K.bounded_integral_element_bounds.OpSubgroupStructure b 0 b := ⟨h, le_rfl⟩
    have t := ((o.add m).add (d.mul (o.of_exists_and_bound lb))).add ((((((m.mul (o.add m).bounded_factorial_instance).add (o.of_exists_and_bound (b := 1) (by omega))).pow (o.of_exists_and_bound lb)).pow d)).mul (d.pow d))
    generalize hc : b + graded_alg_hom_iterated (adjoin_set_from_b b) + _ + _ = c at t
    obtain ⟨i, φ, double_poly_map⟩ := galois_extension_via_primitive_root (K := adjoin_set_from_b c) (n := b + graded_alg_hom_iterated (adjoin_set_from_b b)) (k := k) (inclusion (bounded_set_monotone_bounded_integer_matrix_constructions (by omega))).toRingHom p r (by omega) (by omega)
      fun γ w => by
        obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq ((γ : adjoin_set_from_b b) : ℂ) p.pos
        obtain ⟨m1, double_poly_map⟩ := base_case_zero_index γ.isIntegral_coe (Nat.one_le_pow _ _ (Nat.succ_pos _)) w
        refine ⟨⟨ρ, algebraic_in_bounded_set ⟨expand ℤ l (minpoly ℤ (γ : adjoin_set_from_b b)), (expand_ne_zero p.pos).2 (minpoly.ne_zero γ.isIntegral_coe),
          (natDegree_expand _ _).trans_le ((Nat.mul_le_mul_right l m1).trans (hc ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))), fun j => ?_, by
            rw [expand_aeval, q]
            exact (aeval_algHom_apply ((adjoin_set_from_b b).val.restrictScalars ℤ) _ _).trans (by rw [minpoly.aeval, map_zero])⟩ le_rfl⟩, Subtype.ext q⟩
        rw [coeff_expand p.pos]
        split_ifs
        exacts [(double_poly_map _).trans (Int.ofNat_le.2 (hc ▸ Nat.le_add_left _ _)), Int.natCast_nonneg c]
    obtain ⟨b', t', j, χ, ad_J_is_idempotent_cubed⟩ := ih e0.ne' c i (by omega) (by omega)
    exact ⟨b', (membership_transfer_mod_N t t').mono (by have := Nat.mul_le_mul_right e p.two_le; omega), j, _, by
      simpa only [mul_one, one_mul, mul_comm e] using (((relation_subset_identity (factorial_places_monotone (by omega))).comp double_poly_map).comp (relation_subset_identity (factorial_places_monotone (by omega)))).comp ad_J_is_idempotent_cubed⟩

theorem zero_t (g : fast_growing_structure F) : real_ranking_asymptotic F := by
  intro R L _ _ m tower_one_lower_bound le z right_mul_end p q lt V _ h s w equiv_gamma_in_lie_algebra nat_poly_bound_growth_bound_predicates
  have tower_one_lower_bound : 65536 ≤ R := tower_one_lower_bound
  obtain ⟨e, e0, e1, k⟩ := asymptotic_relation_real_one_dim L z
  obtain ⟨k, hk⟩ := k (R + e) (by omega)
  obtain ⟨i, φ, m1⟩ := ext1 (K := adjoin_set_from_b (R + e)) (n := R + e) (k := k) (inclusion (le.trans (bounded_set_monotone_bounded_integer_matrix_constructions (by omega)))).toRingHom
  obtain ⟨b, t, j, χ, double_poly_map⟩ := map_complement e e0 (R + e) i (by omega) (by omega)
  obtain ⟨d, n⟩ := cyclotomic_field_divisibility_conditions (b := R) (by omega)
  obtain ⟨d', n'⟩ := ring_hom_degree_and_discriminant_bound (inclusion le).toRingHom
  have o : K.bounded_integral_element_bounds.OpSubgroupStructure R 0 R := ⟨by omega, le_rfl⟩
  have x := (((o.of_exists_and_bound right_mul_end).pow (d.of_exists_and_bound d')).mul ((o.of_exists_and_bound (b := 2) (by omega)).pow ((n.of_exists_and_bound n').bounded_factorial_instance.pow (d.of_exists_and_bound d')))).of_exists_and_bound e1
  have y := (o.add ((o.of_exists_and_bound (b := 1401) (by omega)).mul x)).fin (by omega)
  have u : b ≤ F R := ((membership_transfer_mod_N (b := ack 6 R) (j := 0) ⟨by omega, show R + e ≤ ack 6 R by omega⟩ t).fin (by omega)).trans (g.A_j_le_F (j := 2))
  exact hk _ b j _ p (mul_one e ▸ m1.comp double_poly_map) q (u.trans_lt lt) (big_o_degree_bound (adjoin_set_from_b b).val.toRingHom q ⟨V, h⟩ fun a => valuation_subring_monotone_bounded_integer_matrix_constructions s u a a.2)
    ⟨w, equiv_gamma_in_lie_algebra.isPrime, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le nat_poly_bound_growth_bound_predicates)))⟩ nat_poly_bound_growth_bound_predicates

theorem tor (g : fast_growing_structure F) (nat_literal_bound : basis_diagonalization F) : existence_x (iterate_99 F) := by
  intro D c 𝔱 m R f_preserves_bound z right_mul_end p q lt V h _ s
  obtain ⟨e, al, he⟩ := nat_literal_bound D c 𝔱 R f_preserves_bound
  have ch := g.prod_pow_units f_preserves_bound.1.1
  have n := f_preserves_bound.1.2.1.1
  have := cyclotomic_field_totally_complex (b := F R) (by omega)
  let j := (adjoin_set_from_b (F R)).val.toRingHom
  have ii : ∀ {a} {x : adjoin_set_from_b (F R)}, vanishing_ideal_cone_geometry a x → IsIntegral ℤ (a.factorial * x) := fun k =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (K.P.algebraic_element_preserved_forward j k)).2.2.2.2.1
  have bounded_of_succ : ∀ {x : adjoin_set_from_b (F R)}, vanishing_ideal_cone_geometry (F R) x.1 → vanishing_ideal_cone_geometry (F R) x := fun k => k.imp fun P k =>
    ⟨k.1, k.2.1, k.2.2.1, j.injective ((aeval_algHom_apply j.toIntAlgHom _ P).symm.trans (k.2.2.2.trans (map_zero j).symm))⟩
  have one_le_y_x := g.bounded_factorial_instance (F (F (F R))) le_rfl
  have y2 := g.mul _ one_le_y_x one_le_y_x
  have h_zero_set_cover := g.mul _ (show m ≤ _ by omega) y2
  refine tor_eigenvector_unique f_preserves_bound.2.1 z e he j (.of fun a i => ⟨e i a, algebraic_in_bounded_set (al i a)⟩) (fun _ => rfl) (F (F (F R))).factorial (fun u a i b => ?_) q _
    (galois_element_construction_ideal_factorization_and_discriminant_bounds j q h (fun v => zero_t g _ (adjoin_set_from_b (F R)) _ (show 65536 ≤ _ by omega) (bounded_set_monotone_bounded_integer_matrix_constructions (by omega)) (by positivity) h_zero_set_cover p q (by omega) V h h
      (valuation_subring_monotone_bounded_integer_matrix_constructions s (by omega)) _ v.isMaximal) (fun a => valuation_subring_monotone_bounded_integer_matrix_constructions s (by omega) a a.2) fun σ o => ?_)
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact ii (g.bounded_mul_F ((bounded_of_succ (al i a)).up (by omega)) (g.matrix_inv (fun a i => bounded_of_succ (al i a)) (Matrix.nonsing_inv_mul _ u) (by simp; omega) (by omega) i b))
  · obtain ⟨x, a, k⟩ : ∃ x : adjoin_set_from_b (F R), vanishing_ideal_cone_geometry (F R) x ∧ σ x ≠ x := by_contra fun k => o (AlgEquiv.coe_algHom_injective
      (adjoin_algHom_ext ℚ fun x a => by_contra fun w => k ⟨⟨x, subset_adjoin _ _ a⟩, bounded_of_succ a, w⟩))
    refine ⟨⟨_, ii a⟩, ?_⟩
    change V.valuation (j (σ (_ * x) - _ * x)) = 1
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast, map_mul, ab_valuation_eq_one (b := F (F R)) (Int.cast_natCast (R := ℂ) _ ▸ tower_exp_and_integral_bounds.alpha_k_is_integer (by
      rw [Nat.abs_cast]; exact Int.ofNat_le.2 (g.bounded_factorial_instance _ le_rfl)) (by omega)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) p q (by omega) V h, one_mul]
    exact ab_valuation_eq_one (K.P.algebraic_element_preserved_forward j (g.bounded_sub_F (K.P.algebraic_element_preserved_forward (σ : adjoin_set_from_b (F R) →+* adjoin_set_from_b (F R)) a) a)) ((map_ne_zero j).2 (sub_ne_zero.2 k)) p q (by omega) V h

end fast_growing_bounds_algebraic.M.bounded_integral_element_bounds
