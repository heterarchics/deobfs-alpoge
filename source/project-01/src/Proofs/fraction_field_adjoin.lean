module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.integral_over_ideal

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def fraction_field_subfield_of_adjoin : IntermediateField ℚ K where
  carrier := {z | ∃ a b : MvPolynomial (γ ⊕ ι) ℤ, ring_hom_from_pq c x b ≠ 0 ∧ ring_hom_from_pq c x b * z = ring_hom_from_pq c x a}
  mul_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (ring_hom_from_pq c x b' * z') * h + ring_hom_from_pq c x a * h'
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination ring_hom_from_pq c x b' * h + ring_hom_from_pq c x b * h'
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.num : MvPolynomial (γ ⊕ ι) ℤ), (r.den : MvPolynomial (γ ⊕ ι) ℤ), ?_, ?_⟩
    · rw [map_natCast]
      exact Nat.cast_ne_zero.2 r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast, Rat.cast_def]
      have : (r.den : K) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      field_simp
  inv_mem' := by
    rintro z ⟨a, b, hb, h⟩
    by_cases hz : z = 0
    · exact ⟨0, 1, by simp, by simp [hz]⟩
    · have ha : ring_hom_from_pq c x a ≠ 0 := by rw [← h]; exact mul_ne_zero hb hz
      refine ⟨b, a, ha, ?_⟩
      rw [← h]
      field_simp

theorem mem_fraction_subfield_iff {z : K} :
    z ∈ fraction_field_subfield_of_adjoin c x ↔ ∃ a b, ring_hom_from_pq c x b ≠ 0 ∧ ring_hom_from_pq c x b * z = ring_hom_from_pq c x a :=
  Iff.rfl

theorem adjoin_elements_are_fractions {z : K} (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) :
    ∃ a b, ring_hom_from_pq c x b ≠ 0 ∧ ring_hom_from_pq c x b * z = ring_hom_from_pq c x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) ≤ fraction_field_subfield_of_adjoin c x := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (mem_fraction_subfield_iff c x).2 ⟨MvPolynomial.X i, 1, by simp, by simp [ring_hom_from_pq]⟩
  exact (mem_fraction_subfield_iff c x).1 (hle hz)

theorem poly_image_in_adjoin (b : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x b ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) := by
  induction b using MvPolynomial.induction_on with
  | C n => simp [ring_hom_from_pq]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have hi : ring_hom_from_pq c x (MvPolynomial.X i) = Sum.elim c x i := by simp [ring_hom_from_pq]
    exact mul_mem hp (hi ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

theorem clear_denominators_number_field (p : Polynomial K)
    (hp : ∀ k, ∃ a b, ring_hom_from_pq c x b ≠ 0 ∧ ring_hom_from_pq c x b * p.coeff k = ring_hom_from_pq c x a) :
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ring_hom_from_pq c x q ≠ 0 ∧
      a.map (ring_hom_from_pq c x) = Polynomial.C (ring_hom_from_pq c x q) * p := by
  have key : ∀ s : Finset ℕ, ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ring_hom_from_pq c x q ≠ 0 ∧
        a.map (ring_hom_from_pq c x) = Polynomial.C (ring_hom_from_pq c x q) * ∑ i ∈ s, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨q, a, hq, ha⟩ := ih
      obtain ⟨eval_multivariate_polynomial_galois_valuation_descent, commutator_maps_B_to_L, hbj, hj'⟩ := hp j
      refine ⟨q * commutator_maps_B_to_L, Polynomial.C commutator_maps_B_to_L * a + Polynomial.C (q * eval_multivariate_polynomial_galois_valuation_descent) * Polynomial.X ^ j,
        by rw [map_mul]; exact mul_ne_zero hq hbj, ?_⟩
      rw [Finset.sum_insert hj]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ha,
        map_mul]
      rw [← hj']
      simp only [map_mul]
      ring
  obtain ⟨q, a, hq, ha⟩ := key p.support
  exact ⟨q, a, hq, by rw [ha, ← p.as_sum_support_C_mul_X_pow]⟩

omit [CharZero K] in
theorem eval_homomorphism_commutes (t : K) (b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x t b = (b.map (ring_hom_from_pq c x)).eval t := by
  unfold poly_eval_via_split_hom
  rw [Polynomial.eval_map]

theorem existence_separable_polynomial_instance : existence_separable_polynomial_polynomial_eliminability := by
  intro K _ _ γ ι c x hfin
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) with hL
  have := hfin
  have complex_sign_to_zmod2 : ∀ z : L, ∃ a b, ring_hom_from_pq c x b ≠ 0 ∧ ring_hom_from_pq c x b * (z : K) = ring_hom_from_pq c x a :=
    fun z => adjoin_elements_are_fractions c x z.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have h_all_integral : IsIntegral L α := IsIntegral.of_finite L α
  have h_nat_degree_bound_3 : (minpoly L α).Monic := minpoly.monic h_all_integral
  set lift_affine_point := (minpoly L α).map (algebraMap L K) with minpoly_nat_degree_ne_zero
  have monic_lift : lift_affine_point.Monic := h_nat_degree_bound_3.map _
  obtain ⟨q, a, hq, ha⟩ := clear_denominators_number_field c x lift_affine_point (fun k => by rw [minpoly_nat_degree_ne_zero, Polynomial.coeff_map]; exact complex_sign_to_zmod2 _)
  set d := ring_hom_from_pq c x q with hd
  set θ := d * α with hθ
  have hlift : lift_affine_point.scaleRoots d ∈ Polynomial.lifts (ring_hom_from_pq c x) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i lift_affine_point.natDegree with hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, lift_affine_point.natDegree - i = j + 1 := ⟨lift_affine_point.natDegree - i - 1, by omega⟩
      refine ⟨a.coeff i * q ^ j, ?_⟩
      rw [hj, map_mul, map_pow, ← Polynomial.coeff_map, ha, Polynomial.coeff_C_mul, pow_succ, ← hd]
      ring
    · rcases hi.eq_or_lt with hi | hi
      · refine ⟨1, ?_⟩
        rw [← hi, Nat.sub_self, pow_zero, mul_one, monic_lift.coeff_natDegree, map_one]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  have monic_scale_roots : (lift_affine_point.scaleRoots d).Monic := (Polynomial.monic_scaleRoots_iff d).2 monic_lift
  obtain ⟨W, h_lift_deg, w_integral_x, h_last_11⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift monic_scale_roots
  have h_mapped_monic_2 : W.Monic := h_last_11
  have bounded_integral_power_and_root : poly_eval_via_split_hom c x θ W = 0 := by
    rw [eval_homomorphism_commutes, h_lift_deg]
    have h := Polynomial.scaleRoots_eval₂_mul (p := lift_affine_point) (RingHom.id K) α d
    simp only [RingHom.id_apply] at h
    change Polynomial.eval (d * α) (lift_affine_point.scaleRoots d) = 0
    rw [show Polynomial.eval (d * α) (lift_affine_point.scaleRoots d) = Polynomial.eval₂ (RingHom.id K) (d * α) (lift_affine_point.scaleRoots d)
      from rfl, h]
    rw [show Polynomial.eval₂ (RingHom.id K) α lift_affine_point = lift_affine_point.eval α from rfl, minpoly_nat_degree_ne_zero, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have tower_degree_lower_bound : d⁻¹ ∈ L := inv_mem (poly_image_in_adjoin c x q)
  have h_adjoin_top_5 : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have moller_character_formula : d ≠ 0 := hq
    have h_alpha_single : α = algebraMap L K ⟨d⁻¹, tower_degree_lower_bound⟩ * θ := by
      change α = d⁻¹ * (d * α)
      field_simp
    rw [h_alpha_single]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self L θ)
  have h_y_prop : IsIntegral L θ := IsIntegral.of_finite L θ
  have total_coeff_degree : (minpoly L θ).natDegree = (minpoly L α).natDegree := by
    rw [← IntermediateField.adjoin.finrank h_y_prop, ← IntermediateField.adjoin.finrank h_all_integral, h_adjoin_top_5, hα]
  have degree_eq_d1 : W.degree = (minpoly L θ).degree := by
    rw [w_integral_x, Polynomial.degree_scaleRoots, minpoly_nat_degree_ne_zero, Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero h_all_integral), Polynomial.degree_eq_natDegree (minpoly.ne_zero h_y_prop),
      total_coeff_degree]
  have exists_orthogonal_nilpotent_element : separable_polynomial_condition c x θ W := by
    intro b hb h_index_2 k
    have hbl : b.map (ring_hom_from_pq c x) ∈ Polynomial.lifts (algebraMap L K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, poly_image_in_adjoin c x _⟩, rfl⟩
    obtain ⟨bL, hbL⟩ := (Polynomial.mem_lifts _).1 hbl
    rw [← Polynomial.coeff_map, ← hbL]
    by_cases h0 : bL = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have aeval_theta_zero : Polynomial.aeval θ bL = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hbL, ← eval_homomorphism_commutes, h_index_2]
      have hle := minpoly.degree_le_of_ne_zero L θ h0 aeval_theta_zero
      have h1 : bL.degree ≤ b.degree := by
        rw [← Polynomial.degree_map bL (algebraMap L K), hbL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle.trans_lt (h1.trans_lt (hb.trans_eq degree_eq_d1)))
  refine ⟨θ, W, h_mapped_monic_2, bounded_integral_power_and_root, ?_, exists_orthogonal_nilpotent_element, ?_⟩
  ·
    intro fderiv_of_smooth_map_differentiable
    have hN : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        have h1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero h_mapped_monic_2 h
        rw [h1, eval_homomorphism_commutes, Polynomial.map_one, Polynomial.eval_one] at bounded_integral_power_and_root
        exact one_ne_zero bounded_integral_power_and_root
      · exact h
    have hlt : (Polynomial.derivative W).degree < W.degree := Polynomial.degree_derivative_lt h_mapped_monic_2.ne_zero
    have h := exists_orthogonal_nilpotent_element _ hlt fderiv_of_smooth_map_differentiable (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, h_mapped_monic_2.coeff_natDegree] at h
    rw [map_mul, map_one, one_mul, map_add, map_natCast, map_one] at h
    have kernel_nonzero : ((W.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (W.natDegree - 1)
    exact kernel_nonzero h
  ·
    intro y
    have hy : y ∈ IntermediateField.adjoin L {θ} := by rw [h_adjoin_top_5]; exact IntermediateField.mem_top
    have hy' : y ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_y_prop.isAlgebraic]
      exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy'
    obtain ⟨q', a', hq', ha'⟩ := clear_denominators_number_field c x (p.map (algebraMap L K))
      (fun k => by rw [Polynomial.coeff_map]; exact complex_sign_to_zmod2 _)
    refine ⟨q', a', hq', ?_⟩
    rw [eval_homomorphism_commutes, ha', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def]

end bounded_height_framework_2.V.integral_over_ideal
