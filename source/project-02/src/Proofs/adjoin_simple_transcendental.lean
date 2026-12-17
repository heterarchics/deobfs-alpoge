import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace eighth_power_solvability

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}

@[reducible] def simple_adjoin_algebra_instance (x : K) : Algebra k[X] k⟮x⟯ :=
  (aeval (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯)).toRingHom.toAlgebra

attribute [local instance] simple_adjoin_algebra_instance

theorem algebraMap_poly_eq_aeval_adjoin_simple (p : k[X]) :
    algebraMap k[X] k⟮x⟯ p = aeval (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯) p := rfl

theorem algebraMap_poly_eq_aeval (p : k[X]) : ((algebraMap k[X] k⟮x⟯ p : k⟮x⟯) : K) = aeval x p := by
  change k⟮x⟯.val (aeval _ p) = _
  rw [← aeval_algHom_apply]
  rfl

theorem aeval_fin_bot_in_adjoin (p : k[X]) : aeval x p ∈ k⟮x⟯ := by
  rw [← algebraMap_poly_eq_aeval]
  exact SetLike.coe_mem _

theorem algebraMap_poly_injective_of_transcedental (hx : Transcendental k x) :
    Function.Injective (algebraMap k[X] k⟮x⟯) := fun p q h => by
  apply transcendental_iff_injective.mp hx
  have := congrArg (fun z : k⟮x⟯ => (z : K)) h
  simpa only [algebraMap_poly_eq_aeval] using this

theorem ring_is_fraction_ring (hx : Transcendental k x) : IsFractionRing k[X] k⟮x⟯ := by
  have : FaithfulSMul k[X] k⟮x⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact algebraMap_poly_injective_of_transcedental hx
  refine IsFractionRing.of_field (R := k[X]) (K := k⟮x⟯) fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff (F := k) (α := x) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by rw [IntermediateField.coe_div, algebraMap_poly_eq_aeval, algebraMap_poly_eq_aeval, h])⟩

theorem separable_poly_not_square {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree) (r : k[X]) : r ^ 2 ≠ G := by
  intro h
  have hu : IsUnit r := hG.squarefree r ⟨1, by rw [mul_one, ← sq, h]⟩
  have wronskian_valuation_bounds : IsUnit G := h ▸ hu.pow 2
  exact absurd (natDegree_eq_zero_of_isUnit wronskian_valuation_bounds) hd.ne'

theorem sqrt_separable_not_in_adjoin (hx : Transcendental k x) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree)
    {y : K} (hy : y ^ 2 = aeval x G) : y ∉ k⟮x⟯ := by
  intro hm
  have := ring_is_fraction_ring hx
  have h2 : (⟨y, hm⟩ : k⟮x⟯) ^ 2 = algebraMap k[X] k⟮x⟯ G :=
    Subtype.ext (by rw [algebraMap_poly_eq_aeval, ← hy]; rfl)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := k[X])
    two_pos (h2 ▸ isIntegral_algebraMap)
  apply separable_poly_not_square hG hd r
  apply algebraMap_poly_injective_of_transcedental hx
  rw [map_pow, hr, h2]

theorem sqrt_poly_value_is_integral {G : k[X]} {y : K} (hy : y ^ 2 = aeval x G) : IsIntegral k⟮x⟯ y :=
  ⟨X ^ 2 - C (algebraMap k[X] k⟮x⟯ G), monic_X_pow_sub_C _ two_ne_zero, by
    simp [IntermediateField.algebraMap_apply, algebraMap_poly_eq_aeval, hy]⟩

theorem z_integral_minpoly_degree (hx : Transcendental k x) {G : k[X]} (hG : G.Separable)
    (hd : 0 < G.natDegree) {y : K} (hy : y ^ 2 = aeval x G) :
    (minpoly k⟮x⟯ y).natDegree = 2 := by
  have hi := sqrt_poly_value_is_integral (x := x) hy
  have h1 : (minpoly k⟮x⟯ y).natDegree ≠ 1 := fun h => sqrt_separable_not_in_adjoin hx hG hd hy (by
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
    rw [← hc]
    exact c.2)
  have h0 := minpoly.natDegree_pos hi
  have hq := monic_X_pow_sub_C (algebraMap k[X] k⟮x⟯ G) two_ne_zero
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ 2 := by
    calc _ ≤ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd _ _ (by
            simp [IntermediateField.algebraMap_apply, algebraMap_poly_eq_aeval, hy])) hq.ne_zero
      _ = 2 := natDegree_X_pow_sub_C
  omega

theorem adjoin_theta_is_top {y : K} (h : adjoin k {x, y} = ⊤) : k⟮x⟯⟮y⟯ = ⊤ := by
  have := adjoin_simple_adjoin_simple (F := k) (α := x) y
  rw [h] at this
  exact IntermediateField.restrictScalars_eq_top_iff.mp this

theorem finrank_eq_span_dim (hx : Transcendental k x) {G : k[X]} (hG : G.Separable)
    (hd : 0 < G.natDegree) {y : K} (hy : y ^ 2 = aeval x G) (h : adjoin k {x, y} = ⊤) :
    finrank k⟮x⟯ K = 2 := by
  rw [← IntermediateField.finrank_top', ← adjoin_theta_is_top h,
    IntermediateField.adjoin.finrank (sqrt_poly_value_is_integral hy), z_integral_minpoly_degree hx hG hd hy]

theorem exists_decomposition_a_plus_b_y {G : k[X]} {y : K} (hy : y ^ 2 = aeval x G) (htop : k⟮x⟯⟮y⟯ = ⊤)
    (f : K) : ∃ a b : k⟮x⟯, f = a + b * y := by
  have hi := sqrt_poly_value_is_integral (x := x) hy
  have hf : f ∈ (k⟮x⟯⟮y⟯).toSubalgebra := by rw [htop]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := hf
  have hq : (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have zero_character_bounded_denominator : aeval y (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)) = 0 := by
    simp [IntermediateField.algebraMap_apply, algebraMap_poly_eq_aeval, hy]
  have total_coeff_degree : (P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt P hq (by
      intro h
      have h' := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at h'
      omega)
    rw [natDegree_X_pow_sub_C] at this
    omega
  refine ⟨(P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).coeff 0,
    (P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).coeff 1, ?_⟩
  change aeval y P = _
  conv_lhs => rw [← aeval_modByMonic_eq_self_of_root zero_character_bounded_denominator, eq_X_add_C_of_natDegree_le_one total_coeff_degree]
  simp [IntermediateField.algebraMap_apply, add_comm]

theorem algebraic_independent_cons (hx : Transcendental k x) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree)
    {y : K} (hy : y ^ 2 = aeval x G) (p q : k[X]) (h : aeval x p + aeval x q * y = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (transcendental_iff.mp hx q h0)
    apply sqrt_separable_not_in_adjoin hx hG hd hy
    have hy' : y = -aeval x p / aeval x q := by
      rw [eq_div_iff hq']
      linear_combination h
    rw [hy']
    exact div_mem (neg_mem (aeval_fin_bot_in_adjoin p)) (aeval_fin_bot_in_adjoin q)
  subst hq
  exact ⟨transcendental_iff.mp hx p (by simpa using h), rfl⟩

theorem valuation_closure_element (hx : Transcendental k x) {y : K} (f : K)
    (hrep : ∃ a b : k⟮x⟯, f = a + b * y) :
    ∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y := by
  have := ring_is_fraction_ring hx
  obtain ⟨a, b, rfl⟩ := hrep
  obtain ⟨r1, s1, hs1, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) a
  obtain ⟨r2, s2, pfaffian_as_determinant_of_submatrix, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) b
  have h1 : s1 ≠ 0 := nonZeroDivisors.ne_zero hs1
  have h2 : s2 ≠ 0 := nonZeroDivisors.ne_zero pfaffian_as_determinant_of_submatrix
  have e1 : aeval x s1 ≠ 0 := fun h => h1 (transcendental_iff.mp hx _ h)
  have e2 : aeval x s2 ≠ 0 := fun h => h2 (transcendental_iff.mp hx _ h)
  refine ⟨r1 * s2, r2 * s1, s1 * s2, mul_ne_zero h1 h2, ?_⟩
  simp only [IntermediateField.coe_div, algebraMap_poly_eq_aeval, map_mul]
  field_simp

theorem integral_element_decomposition_simple_adjoin_transcendental [Algebra k[X] K] [IsScalarTower k[X] k⟮x⟯ K] (hx : Transcendental k x)
    (h2 : (2 : k) ≠ 0) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree) {y : K}
    (hy : y ^ 2 = aeval x G) (htop : k⟮x⟯⟮y⟯ = ⊤) (f : K) (hf : IsIntegral k[X] f) :
    ∃ p q : k[X], f = aeval x p + aeval x q * y := by
  have := ring_is_fraction_ring hx
  obtain ⟨a, b, rfl⟩ := exists_decomposition_a_plus_b_y hy htop f
  by_cases hb : b = 0
  · subst hb
    have ha : IsIntegral k[X] a :=
      (isIntegral_algebraMap_iff (A := k⟮x⟯) (B := K)).mp (by simpa using hf)
    obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
    exact ⟨p, 0, by simp [algebraMap_poly_eq_aeval]⟩
  have h_derivative_bound_5 : (b : K) ≠ 0 := by exact_mod_cast hb
  have h_le_add : ((algebraMap k[X] k⟮x⟯ G : k⟮x⟯) : K) = aeval x G := algebraMap_poly_eq_aeval G
  have h_witness_exists_3 : (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)).Monic := by
    monicity!
  have hq_exists : (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)).natDegree
      = 2 := by
    compute_degree!
  have hQf : aeval ((a : K) + b * y)
      (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)) = 0 := by
    have c_lt_two_pow : ((2 : k⟮x⟯) : K) = 2 := map_ofNat (algebraMap k⟮x⟯ K) 2
    have hsub : ∀ u v : k⟮x⟯, ((u - v : k⟮x⟯) : K) = u - v := map_sub (algebraMap k⟮x⟯ K)
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply, h_le_add, c_lt_two_pow]
    linear_combination (b : K) ^ 2 * hy
  have hfi : IsIntegral k⟮x⟯ ((a : K) + b * y) := ⟨_, h_witness_exists_3, hQf⟩
  have exists_orthogonal_nilpotent_element : minpoly k⟮x⟯ ((a : K) + b * y)
      = X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hfi) h_witness_exists_3
      (minpoly.dvd _ _ hQf) ?_).symm
    rw [hq_exists]
    have h0 := minpoly.natDegree_pos hfi
    have h1 : (minpoly k⟮x⟯ ((a : K) + b * y)).natDegree ≠ 1 := by
      intro h
      obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
      apply sqrt_separable_not_in_adjoin hx hG hd hy
      have hy' : y = (((c - a) / b : k⟮x⟯) : K) := by
        have hsub : ((c - a : k⟮x⟯) : K) = c - a := map_sub (algebraMap k⟮x⟯ K) c a
        rw [IntermediateField.algebraMap_apply] at hc
        rw [IntermediateField.coe_div, hsub, eq_div_iff h_derivative_bound_5, hc]
        ring
      rw [hy']
      exact SetLike.coe_mem _
    omega
  have is_unit_preserved_under_ring_map := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hf
  rw [exists_orthogonal_nilpotent_element] at is_unit_preserved_under_ring_map
  have c1 := congrArg (fun P => P.coeff 1) is_unit_preserved_under_ring_map
  have c0 := congrArg (fun P => P.coeff 0) is_unit_preserved_under_ring_map
  simp only [coeff_map, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at c1 c0
  norm_num at c1 c0
  generalize minpoly k[X] ((a : K) + b * y) = m at c1 c0
  have h_pow_le_n : (2 : k⟮x⟯) ≠ 0 := by
    have := (algebraMap k k⟮x⟯).injective.ne h2
    rwa [map_ofNat, map_zero] at this
  have ha : algebraMap k[X] k⟮x⟯ (C (-(2 : k)⁻¹) * m.coeff 1) = a := by
    rw [map_mul, ← c1, algebraMap_poly_eq_aeval_adjoin_simple, aeval_C, map_neg, map_inv₀, map_ofNat]
    field_simp
  have hbg : b ^ 2 * algebraMap k[X] k⟮x⟯ G
      = algebraMap k[X] k⟮x⟯ ((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) := by
    rw [map_sub, map_pow, ha, ← c0]
    ring
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := k[X])
    (x := b * algebraMap k[X] k⟮x⟯ G) two_pos (by
      rw [show (b * algebraMap k[X] k⟮x⟯ G) ^ 2 = algebraMap k[X] k⟮x⟯
          (((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) * G) by rw [map_mul, ← hbg]; ring]
      exact isIntegral_algebraMap)
  have power_series_homogenized_eval : c ^ 2 = ((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) * G :=
    algebraMap_poly_injective_of_transcedental hx (by rw [map_pow, hc, map_mul, ← hbg]; ring)
  obtain ⟨t, rfl⟩ : G ∣ c := (hG.squarefree.dvd_pow_iff_dvd two_ne_zero).mp
    ⟨_, by rw [power_series_homogenized_eval, mul_comm]⟩
  have h_min_spec : algebraMap k[X] k⟮x⟯ G ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap k[X] k⟮x⟯), (algebraMap_poly_injective_of_transcedental hx).eq_iff]
    rintro rfl
    simp at hd
  have hbt : b = algebraMap k[X] k⟮x⟯ t := by
    rw [map_mul] at hc
    exact mul_right_cancel₀ h_min_spec (by rw [← hc]; ring)
  refine ⟨C (-(2 : k)⁻¹) * m.coeff 1, t, ?_⟩
  rw [← algebraMap_poly_eq_aeval, ← algebraMap_poly_eq_aeval t, ha, ← hbt]

end

end eighth_power_solvability

theorem eighth_power_solvability : sub_equiv_mapped_inductive := by
  intro k K _ _ _ G x y h2 hG hd hxy
  obtain ⟨hx, hy, htop⟩ := hxy
  let _ : Algebra k[X] k⟮x⟯ := eighth_power_solvability.simple_adjoin_algebra_instance x
  let _ : Algebra k[X] K := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮x⟯ K := IsScalarTower.of_algebraMap_eq fun p =>
    (eighth_power_solvability.algebraMap_poly_eq_aeval p).symm
  have h_in_ideal_prod := eighth_power_solvability.adjoin_theta_is_top htop
  refine ⟨eighth_power_solvability.finrank_eq_span_dim hx hG hd hy htop, eighth_power_solvability.algebraic_independent_cons hx hG hd hy,
    fun f => ⟨eighth_power_solvability.valuation_closure_element hx f (eighth_power_solvability.exists_decomposition_a_plus_b_y hy h_in_ideal_prod f),
      ⟨fun hf => ?_, ?_⟩⟩⟩
  · have hinj : Function.Injective (aeval x : k[X] →ₐ[k] K) :=
      transcendental_iff_injective.mp hx
    let e : k[X] ≃ₐ[k] Algebra.adjoin k {x} := (AlgEquiv.ofInjective _ hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k x).symm)
    have he : ∀ a : Algebra.adjoin k {x}, aeval x (e.symm a) = (a : K) := fun a => by
      conv_rhs => rw [← e.apply_symm_apply a]
      rfl
    have hf' : IsIntegral k[X] f := IsIntegral.map_of_comp_eq e.symm.toAlgHom.toRingHom
      (RingHom.id K) (RingHom.ext fun a => he a) hf
    exact eighth_power_solvability.integral_element_decomposition_simple_adjoin_transcendental hx h2 hG hd hy h_in_ideal_prod f hf'
  · rintro ⟨p, q, rfl⟩
    have hA : ∀ r : k[X], IsIntegral (Algebra.adjoin k {x}) (aeval x r) := fun r =>
      isIntegral_algebraMap (x := (⟨aeval x r, by apply Polynomial.aeval_mem_adjoin_singleton⟩ :
        Algebra.adjoin k {x}))
    have hyA : IsIntegral (Algebra.adjoin k {x}) y :=
      ⟨X ^ 2 - C ⟨aeval x G, by apply Polynomial.aeval_mem_adjoin_singleton⟩,
        monic_X_pow_sub_C _ two_ne_zero, by simp [hy]⟩
    exact (hA p).add ((hA q).mul hyA)

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
