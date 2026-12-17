import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct


namespace scheme_main_theorem

theorem valuation_subring_nonunits_characterization {E : Type*} [Field E] (O : ValuationSubring E) (x : E) :
    x ∈ O.nonunits ↔ x = 0 ∨ x⁻¹ ∉ O := by
  have := O.inv_mem_nonunits_iff (x := x⁻¹)
  rwa [inv_inv, inv_eq_zero] at this

theorem nonunit_complement_is_inverse_in_ring {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (hx : x ∉ O.nonunits) : x⁻¹ ∈ O := by
  rw [valuation_subring_nonunits_characterization] at hx
  simp only [not_or, not_not] at hx
  exact hx.2

theorem coe_mem_valuation_subring {A E : Type*} [CommRing A] [Field E] [Algebra A E] (O : ValuationSubring E)
    (hA : ∀ a : A, algebraMap A E a ∈ O) {z : E} (hz : IsIntegral A z) : z ∈ O := by
  let f : A →+* O := (algebraMap A E).codRestrict O.toSubring hA
  have hf : (algebraMap O E).comp f = algebraMap A E := by ext; rfl
  obtain ⟨p, hp, hpz⟩ := hz
  have : IsIntegral O z := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact hpz⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact y.2

theorem integral_from_positive_and_negative_powers {R S : Type*} [CommRing R] [Field S] [Algebra R S] {x y : S}
    (hx : x ≠ 0) (M M' : ℕ) (hM' : 0 < M')
    (hp : y ∈ Submodule.span R ((x ^ ·) '' (Finset.range M : Set ℕ)))
    (hq : y ∈ Submodule.span R ((x⁻¹ ^ ·) '' (Finset.range M' : Set ℕ))) : IsIntegral R y := by
  set N : Submodule R S := Submodule.span R ((x ^ ·) '' (Finset.range (M + M') : Set ℕ))
  have key : ∀ j < M + M', y * x ^ j ∈ N := by
    intro j hj
    by_cases h_j_invariant : j < M'
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        rw [← pow_add]
        exact Submodule.subset_span ⟨i + j, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        have : x⁻¹ ^ i * x ^ j = x ^ (j - i) := by
          rw [pow_sub₀ _ hx (by omega), inv_pow, mul_comm]
        rw [this]
        exact Submodule.subset_span ⟨j - i, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
  have hN : ∀ n ∈ N, y • n ∈ N := by
    intro n hn
    refine Submodule.span_induction (p := fun z _ => y • z ∈ N) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      rw [smul_eq_mul]; exact key j hj
    · simp
    · intro a b _ _ ha hb; rw [smul_add]; exact N.add_mem ha hb
    · intro r a _ ha; rw [smul_comm]; exact N.smul_mem r ha
  refine isIntegral_of_smul_mem_submodule N ?_ ?_ y hN
  · intro h
    have h1 : (1 : S) ∈ N := Submodule.subset_span ⟨0, by simp; omega, by simp⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · exact Submodule.fg_span ((Finset.range _).finite_toSet.image _)

theorem finite_sum_val_coefficients_in_span {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (s : Finset ℕ) (a : ℕ → F) (g : ℕ → E) (S : Set E)
    (ha : ∀ i ∈ s, a i ∈ A) (hg : ∀ i ∈ s, g i ∈ S) :
    ∑ i ∈ s, a i • g i ∈ Submodule.span A S := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have : a i • g i = (⟨a i, ha i hi⟩ : A) • g i := by
    rw [← algebraMap_smul F (⟨a i, ha i hi⟩ : A) (g i)]; rfl
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hg i hi))

theorem exists_integral_multiple_nonunit {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (O : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) {x : E} (h_x_ne_zero : x ∈ O) (hx0 : x ≠ 0)
    (halg : IsAlgebraic F x) :
    ∃ s t : E, IsIntegral A s ∧ IsIntegral A t ∧ s ∉ O.nonunits ∧ t = s * x := by
  have hlt : ∀ c : F, A.valuation c < 1 → O.valuation (algebraMap F E c) < 1 := by
    intro c hc
    rw [← ValuationSubring.mem_nonunits_iff, valuation_subring_nonunits_characterization]
    rw [← ValuationSubring.mem_nonunits_iff, valuation_subring_nonunits_characterization] at hc
    rcases hc with rfl | hc
    · simp
    · right; rw [← map_inv₀, hO]; exact hc
  have house_one_le_one_house_function_and_theta_polynomials : ∀ c : F, A.valuation c = 1 → O.valuation (algebraMap F E c) = 1 := by
    intro c hc
    have h1 : c ∈ A := (A.valuation_le_one_iff c).mp hc.le
    have h2 : c ∉ A.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff, hc]; exact lt_irrefl 1
    rw [valuation_subring_nonunits_characterization] at h2
    simp only [not_or, not_not] at h2
    apply le_antisymm ((O.valuation_le_one_iff _).mpr ((hO c).mpr h1))
    have : algebraMap F E c ∉ O.nonunits := by
      rw [valuation_subring_nonunits_characterization]; simp only [not_or, not_not]
      exact ⟨by simpa using h2.1, by rw [← map_inv₀, hO]; exact h2.2⟩
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at this
    exact this
  obtain ⟨f, rational_in_zmultiples_implies_zero, hfx⟩ := halg
  set n := f.natDegree
  have hsum : ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hfx; exact hfx
  obtain ⟨k, hk, h_conclusion⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => A.valuation (f.coeff i)) ⟨n, by simp⟩
  have h_pair_elim : f.coeff k ≠ 0 := by
    intro h
    have := h_conclusion n (by simp)
    simp only [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact rational_in_zmultiples_implies_zero (Polynomial.leadingCoeff_eq_zero.mp this)
  set d : ℕ → F := fun i => f.coeff i / f.coeff k with hd
  have h_moller_cond : ∀ i ∈ Finset.range (n + 1), A.valuation (d i) ≤ 1 := by
    intro i hi
    simp only [hd, map_div₀]
    exact div_le_one_of_le₀ (h_conclusion i hi) zero_le
  have hdk : d k = 1 := div_self h_pair_elim
  have h_sum_im_m_sq : ∑ i ∈ Finset.range (n + 1), d i • x ^ i = 0 := by
    have : ∑ i ∈ Finset.range (n + 1), d i • x ^ i =
        (f.coeff k)⁻¹ • ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; simp only [hd]; ring
    rw [this, hsum, smul_zero]
  set T := (Finset.range (n + 1)).filter (fun i => A.valuation (d i) = 1)
  have h_length_bound_5 : k ∈ T := Finset.mem_filter.mpr ⟨hk, by rw [hdk, map_one]⟩
  set r := T.max' ⟨k, h_length_bound_5⟩
  have two_r_t_eq_rho : r ∈ T := T.max'_mem _
  have hrn : r ≤ n := by
    have := (Finset.mem_filter.mp two_r_t_eq_rho).1; simp only [Finset.mem_range] at this; omega
  have hdr : A.valuation (d r) = 1 := (Finset.mem_filter.mp two_r_t_eq_rho).2
  have hgt : ∀ i ∈ Finset.range (n + 1), r < i → A.valuation (d i) < 1 := by
    intro i hi hri
    refine lt_of_le_of_ne (h_moller_cond i hi) fun h => ?_
    have := T.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩)
    omega
  have h_val_nonneg : ∀ i ∈ Finset.range (n + 1), d i ∈ A := fun i hi =>
    (A.valuation_le_one_iff _).mp (h_moller_cond i hi)
  set u := ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ j with hu
  have hsplit : ∑ i ∈ Finset.range r, d i • x ^ i + x ^ r * u = 0 := by
    rw [← h_sum_im_m_sq, ← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ n + 1),
      Finset.sum_Ico_eq_sum_range, hu, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_add]
  have hxr : x ^ r ≠ 0 := pow_ne_zero _ hx0
  have house_pow_le_pow_house : ∀ i ≤ r, x ^ r * x⁻¹ ^ (r - i) = x ^ i := by
    intro i hi
    have : x ^ r = x ^ i * x ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
  have hu' : u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - i) := by
    apply mul_left_cancel₀ hxr
    have : x ^ r * u = -∑ i ∈ Finset.range r, d i • x ^ i := by linear_combination hsplit
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul_comm, house_pow_le_pow_house i (by simp only [Finset.mem_range] at hi; omega), neg_smul]
  have hw1 : x * u = ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ (j + 1) := by
    rw [hu, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_succ']
  have exists_lift_with_decomposition : x * u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - 1 - i) := by
    rw [hu', Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have : r - i = (r - 1 - i) + 1 := by omega
    rw [mul_smul_comm, this, pow_succ, mul_comm x, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  have neg_a_support_finite : ∀ i ∈ Finset.range r, -d i ∈ A := fun i hi =>
    A.neg_mem _ (h_val_nonneg i (by simp only [Finset.mem_range] at hi ⊢; omega))
  refine ⟨u, x * u, ?_, ?_, ?_, mul_comm _ _⟩
  · refine integral_from_positive_and_negative_powers hx0 (n + 1 - r) (r + 1) (by omega) ?_ ?_
    · exact finite_sum_val_coefficients_in_span A _ _ _ _ (fun j hj => h_val_nonneg _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j, hj, rfl⟩)
    · rw [hu']
      exact finite_sum_val_coefficients_in_span A _ _ _ _ neg_a_support_finite (fun i hi => ⟨r - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · refine integral_from_positive_and_negative_powers hx0 (n + 2 - r) (r + 1) (by omega) ?_ ?_
    · rw [hw1]
      exact finite_sum_val_coefficients_in_span A _ _ _ _ (fun j hj => h_val_nonneg _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j + 1, by
        simp only [Finset.coe_range, Set.mem_Iio]; simp only [Finset.mem_range] at hj; omega,
        rfl⟩)
    · rw [exists_lift_with_decomposition]
      exact finite_sum_val_coefficients_in_span A _ _ _ _ neg_a_support_finite (fun i hi => ⟨r - 1 - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · rw [ValuationSubring.mem_nonunits_iff, not_lt]
    have hnr : n + 1 - r = (n - r) + 1 := by omega
    have h_prod_bound : O.valuation (∑ j ∈ Finset.range (n - r), d (r + (j + 1)) • x ^ (j + 1)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [Algebra.smul_def, map_mul]
      calc O.valuation (algebraMap F E (d (r + (j + 1)))) * O.valuation (x ^ (j + 1))
          ≤ O.valuation (algebraMap F E (d (r + (j + 1)))) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (O.pow_mem h_x_ne_zero _))
        _ < 1 := hlt _ (hgt _ (by simp only [Finset.mem_range]; omega) (by omega))
    have first_map_eq : O.valuation (d (r + 0) • x ^ 0) = 1 := by
      rw [pow_zero, Algebra.smul_def, mul_one, add_zero]; exact house_one_le_one_house_function_and_theta_polynomials _ hdr
    rw [hu, hnr, Finset.sum_range_succ',
      Valuation.map_add_eq_of_lt_right _ (h_prod_bound.trans_eq first_map_eq.symm), first_map_eq]

theorem transfer {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (A : ValuationSubring F) [Algebra A E] [IsScalarTower A F E] (O O' : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (h_comap_bound : ∀ c : F, algebraMap F E c ∈ O' ↔ c ∈ A)
    (σ : E ≃ₐ[F] E) (hσ : ∀ b : E, IsIntegral A b → (b ∈ O'.nonunits ↔ σ b ∈ O.nonunits)) :
    ∀ y ∈ O', σ y ∈ O := by
  have a_in_o : ∀ a : A, algebraMap A E a ∈ O := fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨s, t, hs, ht, transcendence_basis_implies_intermediate_field_generation, rfl⟩ := exists_integral_multiple_nonunit A O' h_comap_bound hy hy0 (Algebra.IsAlgebraic.isAlgebraic y)
  have hs' : IsIntegral A (σ s) := hs.map (σ.toAlgHom.restrictScalars A)
  have ht' : IsIntegral A (σ (s * y)) := ht.map (σ.toAlgHom.restrictScalars A)
  have h_remainder_11 : σ s ∉ O.nonunits := (hσ s hs).not.mp transcendence_basis_implies_intermediate_field_generation
  have hs0 : σ s ≠ 0 := fun h => h_remainder_11 (by rw [h, valuation_subring_nonunits_characterization]; exact Or.inl rfl)
  have : σ y = σ (s * y) * (σ s)⁻¹ := by rw [map_mul]; field_simp
  rw [this]
  exact O.mul_mem _ _ (coe_mem_valuation_subring O a_in_o ht') (nonunit_complement_is_inverse_in_ring O h_remainder_11)

theorem conj {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] (ideal_witness_finite_set_property linear_map_algebraic_identities : ValuationSubring E)
    (h : ∀ c : F, algebraMap F E c ∈ ideal_witness_finite_set_property ↔ algebraMap F E c ∈ linear_map_algebraic_identities) :
    ∃ σ : E ≃ₐ[F] E, ∀ y, y ∈ linear_map_algebraic_identities ↔ σ y ∈ ideal_witness_finite_set_property := by
  let A : ValuationSubring F := ideal_witness_finite_set_property.comap (algebraMap F E)
  let _ : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : ∀ c : F, algebraMap F E c ∈ ideal_witness_finite_set_property ↔ c ∈ A := fun c => Iff.rfl
  have h2 : ∀ c : F, algebraMap F E c ∈ linear_map_algebraic_identities ↔ c ∈ A := fun c => (h c).symm.trans (h1 c)
  let B := integralClosure A E
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A F E B
  let G := B ≃ₐ[A] B
  have : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois' A F E B
  have : Finite G := Finite.of_equiv _ (galRestrict A F E B).toEquiv
  have hmem : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ b : B, algebraMap B E b ∈ O := fun O hO b =>
    coe_mem_valuation_subring O (fun a => by rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2) b.2
  let P : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) → Ideal B :=
    fun O hO => Ideal.comap ((algebraMap B E).codRestrict O.toSubring (hmem O hO))
      (IsLocalRing.maximalIdeal O)
  have hP : ∀ (O : ValuationSubring E) (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (b : B),
      b ∈ P O hO ↔ (b : E) ∈ O.nonunits := by
    intro O hO b
    simp only [P, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff,
      ValuationSubring.mem_nonunits_iff]
    rfl
  have norm_sq_eq_3 : ∀ O : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ c : F, (algebraMap F E c ∈ O.nonunits ↔ c = 0 ∨ c⁻¹ ∉ A) := by
    intro O hO c
    rw [valuation_subring_nonunits_characterization, ← map_inv₀, hO, map_eq_zero]
  have under_eq_p'' : (P ideal_witness_finite_set_property h1).under A = (P linear_map_algebraic_identities h2).under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, hP]
    exact (norm_sq_eq_3 ideal_witness_finite_set_property h1 a).trans (norm_sq_eq_3 linear_map_algebraic_identities h2 a).symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G (P ideal_witness_finite_set_property h1) (P linear_map_algebraic_identities h2) under_eq_p''
  let σ : E ≃ₐ[F] E := (galRestrict A F E B).symm g⁻¹
  have h_succ_embedding : galRestrict A F E B σ = g⁻¹ := (galRestrict A F E B).apply_symm_apply _
  have hσ : ∀ b : E, IsIntegral A b → (b ∈ linear_map_algebraic_identities.nonunits ↔ σ b ∈ ideal_witness_finite_set_property.nonunits) := by
    intro b hb
    let b' : B := ⟨b, hb⟩
    have eval_one_neg_three_sum_twelve : ((g⁻¹ • b' : B) : E) = σ b := by
      have := algebraMap_galRestrict_apply A σ b'
      rw [h_succ_embedding] at this
      exact this
    rw [← eval_one_neg_three_sum_twelve, ← hP ideal_witness_finite_set_property h1, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hg]
    exact (hP linear_map_algebraic_identities h2 b').symm
  refine ⟨σ, fun y => ⟨transfer A ideal_witness_finite_set_property linear_map_algebraic_identities h1 h2 σ hσ y, fun hy => ?_⟩⟩
  have hσ' : ∀ b : E, IsIntegral A b → (b ∈ ideal_witness_finite_set_property.nonunits ↔ σ.symm b ∈ linear_map_algebraic_identities.nonunits) := by
    intro b hb
    have := hσ (σ.symm b) (hb.map (σ.symm.toAlgHom.restrictScalars A))
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have := transfer A linear_map_algebraic_identities ideal_witness_finite_set_property h2 h1 σ.symm hσ' (σ y) hy
  rwa [AlgEquiv.symm_apply_apply] at this

theorem subfield_eq_top_implies_membership {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (K' : Subfield K)
    (hadj : adjoin dual_algebraic_closure_Q (K' : Set K) = ⊤) (S : Subfield K) (h1 : K' ≤ S)
    (h2 : ∀ a : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q K a ∈ S) (x : K) : x ∈ S := by
  have : adjoin dual_algebraic_closure_Q (K' : Set K) ≤ S.toIntermediateField h2 :=
    IntermediateField.adjoin_le_iff.mpr h1
  rw [hadj] at this
  exact this IntermediateField.mem_top

theorem minpoly_maps_splits {K : Type} [Field K] [CharZero K] [Algebra dual_algebraic_closure_Q K] (a : dual_algebraic_closure_Q) :
    ((minpoly ℚ a).map (algebraMap ℚ K)).Splits := by
  have h : ((minpoly ℚ a).map (algebraMap ℚ dual_algebraic_closure_Q)).Splits := IsAlgClosed.splits _
  have := h.map (algebraMap dual_algebraic_closure_Q K)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this

theorem algebraic_number_in_root_set {K : Type} [Field K] [CharZero K] [Algebra dual_algebraic_closure_Q K] (K' : Subfield K)
    (a : dual_algebraic_closure_Q) :
    algebraMap dual_algebraic_closure_Q K a ∈ ((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]

theorem adjoin_eq_top_is_galois (K : Type) [Field K] [CharZero K] [Algebra dual_algebraic_closure_Q K] (K' : Subfield K)
    (hadj : adjoin dual_algebraic_closure_Q (K' : Set K) = ⊤) : IsGalois K' K := by
  let t : dual_algebraic_closure_Q → IntermediateField K' K := fun a =>
    IntermediateField.adjoin K' (((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K)
  have h_splits_2 : ∀ a : dual_algebraic_closure_Q, (((minpoly ℚ a).map (algebraMap ℚ K')).map (algebraMap K' K)).Splits := by
    intro a
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact minpoly_maps_splits a
  have hn : ∀ a, Normal K' (t a) := fun a => by
    have := IntermediateField.adjoin_rootSet_isSplittingField (h_splits_2 a)
    exact Normal.of_isSplittingField ((minpoly ℚ a).map (algebraMap ℚ K'))
  have hN : Normal K' (⨆ a, t a : IntermediateField K' K) := IntermediateField.normal_iSup K' K t
  have htop : (⨆ a, t a : IntermediateField K' K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine subfield_eq_top_implies_membership K' hadj (⨆ a, t a).toSubfield ?_ ?_ x
    · intro y hy
      exact (⨆ a, t a).algebraMap_mem ⟨y, hy⟩
    · intro a
      exact le_iSup t a (IntermediateField.subset_adjoin _ _ (algebraic_number_in_root_set K' a))
  rw [htop] at hN
  have : Normal K' K := Normal.of_algEquiv IntermediateField.topEquiv
  have : Algebra.IsSeparable K' K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsGalois.mk

def finite_normal_property (Q : IntermediateField ℚ dual_algebraic_closure_Q) : Prop := FiniteDimensional ℚ Q ∧ Normal ℚ Q

theorem rational_function (a : dual_algebraic_closure_Q) : ∃ Q, finite_normal_property Q ∧ a ∈ Q := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hs : ((minpoly ℚ a).map (algebraMap ℚ dual_algebraic_closure_Q)).Splits := IsAlgClosed.splits _
  have := IntermediateField.adjoin_rootSet_isSplittingField hs
  refine ⟨IntermediateField.adjoin ℚ ((minpoly ℚ a).rootSet dual_algebraic_closure_Q),
    ⟨Polynomial.IsSplittingField.finiteDimensional _ (minpoly ℚ a),
    Normal.of_isSplittingField (minpoly ℚ a)⟩, IntermediateField.subset_adjoin _ _ ?_⟩
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero hint, minpoly.aeval ℚ a⟩

theorem finite_normal_sup_is_finite_normal {product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence : IntermediateField ℚ dual_algebraic_closure_Q} (h1 : finite_normal_property product_manifold_block_decomposition) (h2 : finite_normal_property matrix_auxiliary_linear_relation_existence) :
    finite_normal_property (product_manifold_block_decomposition ⊔ matrix_auxiliary_linear_relation_existence) := by
  obtain ⟨_, _⟩ := h1
  obtain ⟨_, _⟩ := h2
  exact ⟨inferInstance, inferInstance⟩

def bounded_degree_set (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) : ValuationSubring dual_algebraic_closure_Q where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    calc v a * v b ≤ 1 * 1 := mul_le_mul ha hb (v.nonneg b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (frame_derivative_formula a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    by_cases h : v a ≤ 1
    · exact Or.inl h
    · right
      show v a⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem local_integrality_iff (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) (a : dual_algebraic_closure_Q) :
    a ∈ bounded_degree_set v frame_derivative_formula ↔ v a ≤ 1 := Iff.rfl

theorem support_constraint (K : Type) [Field K] [CharZero K] [Algebra dual_algebraic_closure_Q K] (K' : Subfield K)
    [IsGalois K' K] (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) (kernel_vanishes_on_range_complement : ValuationSubring K)
    (hV0 : ∀ a : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q K a ∈ K' → (algebraMap dual_algebraic_closure_Q K a ∈ kernel_vanishes_on_range_complement ↔ v a ≤ 1))
    (Q : IntermediateField ℚ dual_algebraic_closure_Q) (hQ : finite_normal_property Q) :
    ∃ ρ : K ≃ₐ[K'] K, ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap dual_algebraic_closure_Q K a) ∈ kernel_vanishes_on_range_complement) := by
  obtain ⟨_, _⟩ := hQ
  let alg_hom_map_2 : dual_algebraic_closure_Q →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ dual_algebraic_closure_Q K
  let E : IntermediateField ℚ K := Q.map alg_hom_map_2
  let eqv : Q ≃ₐ[ℚ] E := Q.equivMap alg_hom_map_2
  have : FiniteDimensional ℚ E := LinearEquiv.finiteDimensional eqv.toLinearEquiv
  have : Normal ℚ E := Normal.of_algEquiv eqv
  let res : (K ≃ₐ[K'] K) →* (E ≃ₐ[ℚ] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom ℚ)
  have hres : ∀ ρ (y : E), ((res ρ y : E) : K) = ρ y := fun ρ y =>
    AlgEquiv.restrictNormal_commutes (ρ.restrictScalars ℚ) E y
  let H := res.range
  let weighted_summable_submodule : IntermediateField ℚ E := IntermediateField.fixedField H
  have spectrum_map_composition_2 : ∀ x : weighted_summable_submodule, ((x : E) : K) ∈ K' := by
    intro x
    have hfix : ∀ ρ : K ≃ₐ[K'] K, ρ ((x : E) : K) = ((x : E) : K) := by
      intro ρ
      rw [← hres]
      congr 1
      exact (IntermediateField.mem_fixedField_iff H _).mp x.2 (res ρ) ⟨ρ, rfl⟩
    have := (InfiniteGalois.mem_bot_iff_fixed ((x : E) : K)).mpr hfix
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp this
    rw [← hy]; exact y.2
  have : Algebra.IsSeparable ℚ E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ E := IsGalois.mk
  have : IsGalois weighted_summable_submodule E := IsGalois.tower_top_of_isGalois ℚ weighted_summable_submodule E
  have : FiniteDimensional weighted_summable_submodule E := Module.Finite.right ℚ weighted_summable_submodule E
  let ring_of_integers_equiv_primitive_recursive_computability : E →+* dual_algebraic_closure_Q := Q.val.toRingHom.comp eqv.symm.toRingEquiv.toRingHom
  have h_deriv_eq_sum : ∀ y : E, algebraMap dual_algebraic_closure_Q K (ring_of_integers_equiv_primitive_recursive_computability y) = y := by
    intro y
    obtain ⟨z, rfl⟩ := eqv.surjective y
    have h1 : ring_of_integers_equiv_primitive_recursive_computability (eqv z) = (z : dual_algebraic_closure_Q) := by
      show ((eqv.symm (eqv z) : Q) : dual_algebraic_closure_Q) = z
      rw [AlgEquiv.symm_apply_apply]
    rw [h1]; rfl
  let ideal_witness_finite_set_property : ValuationSubring E := kernel_vanishes_on_range_complement.comap (algebraMap E K)
  let linear_map_algebraic_identities : ValuationSubring E := (bounded_degree_set v frame_derivative_formula).comap ring_of_integers_equiv_primitive_recursive_computability
  have hconj : ∀ c : weighted_summable_submodule, algebraMap weighted_summable_submodule E c ∈ ideal_witness_finite_set_property ↔ algebraMap weighted_summable_submodule E c ∈ linear_map_algebraic_identities := by
    intro c
    show ((c : E) : K) ∈ kernel_vanishes_on_range_complement ↔ ring_of_integers_equiv_primitive_recursive_computability c ∈ bounded_degree_set v frame_derivative_formula
    rw [local_integrality_iff, ← hV0 _ (by rw [h_deriv_eq_sum]; exact spectrum_map_composition_2 c), h_deriv_eq_sum]
  obtain ⟨τ, hτ⟩ := conj ideal_witness_finite_set_property linear_map_algebraic_identities hconj
  let τ' := (IntermediateField.fixingSubgroupEquiv weighted_summable_submodule).symm τ
  have hτ' : ∀ y, (τ'.1 y) = τ y := fun y => by
    have : IntermediateField.fixingSubgroupEquiv weighted_summable_submodule τ' = τ := MulEquiv.apply_symm_apply _ _
    rw [← this]; rfl
  have hH : τ'.1 ∈ H := (IntermediateField.fixingSubgroup_fixedField H).le τ'.2
  obtain ⟨ρ, hρ⟩ := hH
  refine ⟨ρ, fun a ha => ?_⟩
  let y : E := ⟨algebraMap dual_algebraic_closure_Q K a, ⟨a, ha, rfl⟩⟩
  have hy : ring_of_integers_equiv_primitive_recursive_computability y = a := (algebraMap dual_algebraic_closure_Q K).injective (by rw [h_deriv_eq_sum])
  have h2 : y ∈ linear_map_algebraic_identities ↔ v a ≤ 1 := by
    show ring_of_integers_equiv_primitive_recursive_computability y ∈ bounded_degree_set v frame_derivative_formula ↔ _
    rw [hy, local_integrality_iff]
  have h3 : ρ (algebraMap dual_algebraic_closure_Q K a) = ((τ y : E) : K) := by
    rw [← hτ', ← hρ, hres]
  rw [← h2, hτ y, h3]
  rfl

theorem nonunits_of_valuation_subring_are_in_subring {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (h : x ∈ O.nonunits) : x ∈ O :=
  (O.valuation_le_one_iff x).mp ((O.mem_nonunits_iff.mp h).le)

theorem nonunits_of_valuation_subring_closed_under_addition {E : Type*} [Field E] (O : ValuationSubring E) {x y : E}
    (hx : x ∈ O.nonunits) (hy : y ∈ O.nonunits) : x + y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  exact O.valuation.map_add_lt hx hy

theorem unit_times_nonunit_in_valuation_subring_is_nonunit {E : Type*} [Field E] (O : ValuationSubring E) {u x : E}
    (hu : u ∈ O) (hx : x ∈ O.nonunits) : u * x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff u).mpr hu)) hx

theorem zero_is_nonunit_of_valuation_subring {E : Type*} [Field E] (O : ValuationSubring E) : (0 : E) ∈ O.nonunits := by
  rw [valuation_subring_nonunits_characterization]; exact Or.inl rfl

theorem one_not_nonunit_of_valuation_subring {E : Type*} [Field E] (O : ValuationSubring E) : (1 : E) ∉ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_one]; exact lt_irrefl 1

theorem valuation_subring_density_transfer {K : Type*} [Field K] (U : Subring K) (N : Set K) (h_param_bound_4 : ∀ x ∈ N, x ∈ U)
    (h0 : (0 : K) ∈ N) (bound_add_diophantine_approximation_bounds_7 : ∀ x ∈ N, ∀ y ∈ N, x + y ∈ N)
    (hmul : ∀ u ∈ U, ∀ x ∈ N, u * x ∈ N) (h1 : (1 : K) ∉ N) :
    ∃ V : ValuationSubring K, U ≤ V.toSubring ∧ ∀ x ∈ N, x ∈ V.nonunits := by
  let J : Ideal U :=
    { carrier := {x | (x : K) ∈ N}
      add_mem' := fun {a b} ha hb => bound_add_diophantine_approximation_bounds_7 _ ha _ hb
      zero_mem' := h0
      smul_mem' := fun c x hx => hmul _ c.2 _ hx }
  have left_kernel_of_one_minus_eps : J ≠ ⊤ := fun h => h1 (by
    have : (1 : U) ∈ J := h ▸ Submodule.mem_top
    exact this)
  obtain ⟨V, hUV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring J left_kernel_of_one_minus_eps
  exact ⟨V, hUV, fun x hx => hV ⟨⟨x, h_param_bound_4 x hx⟩, hx, rfl⟩⟩

theorem valuation_subring_membership_iff_ring_hom_preimage {F K : Type*} [Field F] [Field K] (φ : F →+* K) (W : ValuationSubring F)
    (V : ValuationSubring K) (h1 : ∀ w ∈ W, φ w ∈ V) (h2 : ∀ w ∈ W.nonunits, φ w ∈ V.nonunits)
    (f : F) : φ f ∈ V ↔ f ∈ W := by
  refine ⟨fun hf => ?_, h1 f⟩
  by_contra h_orthogonal_6
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => h_orthogonal_6 (h ▸ W.zero_mem)
  have : f⁻¹ ∈ W.nonunits := W.inv_mem_nonunits_iff.mpr (Or.inr h_orthogonal_6)
  have h3 := h2 _ this
  rw [map_inv₀, V.inv_mem_nonunits_iff] at h3
  rcases h3 with h3 | h3
  · exact rational_in_zmultiples_implies_zero ((map_eq_zero φ).mp h3)
  · exact h3 hf

theorem nonunit_of_nonarchimedean_valuation_has_value_lt_one (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) {a : dual_algebraic_closure_Q}
    (h : a ∈ (bounded_degree_set v frame_derivative_formula).nonunits) : v a < 1 := by
  rw [valuation_subring_nonunits_characterization, local_integrality_iff] at h
  rcases h with rfl | h
  · simp
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0])
    rw [map_inv₀, not_le] at h
    exact (one_lt_inv₀ (v.pos ha)).mp h

end scheme_main_theorem

theorem scheme_main_theorem : scheme_prop_m_valuation_subring_extension := by
  intro K _ _ K' W v hadj frame_derivative_formula hW
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  have : IsGalois K' K := scheme_main_theorem.adjoin_eq_top_is_galois K K' hadj
  obtain ⟨kernel_vanishes_on_range_complement, h_witness_transfer, h_density_transfer⟩ := scheme_main_theorem.valuation_subring_density_transfer (W.toSubring.map K'.subtype)
    (K'.subtype '' W.nonunits)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, scheme_main_theorem.nonunits_of_valuation_subring_are_in_subring W hw, rfl⟩)
    ⟨0, scheme_main_theorem.zero_is_nonunit_of_valuation_subring W, map_zero _⟩
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a + b, scheme_main_theorem.nonunits_of_valuation_subring_closed_under_addition W ha hb, map_add _ _ _⟩)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨u * b, scheme_main_theorem.unit_times_nonunit_in_valuation_subring_is_nonunit W hu hb, map_mul _ _ _⟩)
    (by
      rintro ⟨w, hw, hw1⟩
      have : w = 1 := K'.subtype_injective (by rw [hw1, map_one])
      exact scheme_main_theorem.one_not_nonunit_of_valuation_subring W (this ▸ hw))
  have kernel_iff_mem_w : ∀ f : K', (f : K) ∈ kernel_vanishes_on_range_complement ↔ f ∈ W :=
    scheme_main_theorem.valuation_subring_membership_iff_ring_hom_preimage K'.subtype W kernel_vanishes_on_range_complement (fun w hw => h_witness_transfer ⟨w, hw, rfl⟩)
      (fun w hw => h_density_transfer _ ⟨w, hw, rfl⟩)
  have hV0 : ∀ a : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q K a ∈ K' → (algebraMap dual_algebraic_closure_Q K a ∈ kernel_vanishes_on_range_complement ↔ v a ≤ 1) :=
    fun a h => (kernel_iff_mem_w ⟨_, h⟩).trans (hW a h)
  let good_function_structure_probabilistic_independence_bounds : IntermediateField ℚ dual_algebraic_closure_Q → (K ≃ₐ[K'] K) → Prop := fun Q ρ =>
    ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap dual_algebraic_closure_Q K a) ∈ kernel_vanishes_on_range_complement)
  let main_inductive_construction : (K → Prop) → K → Prop := fun P x =>
    ∃ Q, scheme_main_theorem.finite_normal_property Q ∧ ∀ ρ, good_function_structure_probabilistic_independence_bounds Q ρ → P (ρ x)
  have two : ∀ (valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms gaussian_sum_period_domain : K → Prop) (x y z : K), main_inductive_construction valuation_subring_matrix_transfer x → main_inductive_construction lie_adjoint_and_bilinear_forms y →
      (∀ ρ : K ≃ₐ[K'] K, valuation_subring_matrix_transfer (ρ x) → lie_adjoint_and_bilinear_forms (ρ y) → gaussian_sum_period_domain (ρ z)) → main_inductive_construction gaussian_sum_period_domain z := by
    rintro valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms gaussian_sum_period_domain x y z ⟨product_manifold_block_decomposition, h_q_plus_one_bound, h1⟩ ⟨matrix_auxiliary_linear_relation_existence, card_lower_bound_3, h2⟩ h
    exact ⟨product_manifold_block_decomposition ⊔ matrix_auxiliary_linear_relation_existence, scheme_main_theorem.finite_normal_sup_is_finite_normal h_q_plus_one_bound card_lower_bound_3, fun ρ hρ =>
      h ρ (h1 ρ fun a ha => hρ a (le_sup_left (a := product_manifold_block_decomposition) ha))
        (h2 ρ fun a ha => hρ a (le_sup_right (a := product_manifold_block_decomposition) ha))⟩
  have one : ∀ (P : K → Prop) (z : K), (∀ ρ : K ≃ₐ[K'] K, P (ρ z)) → main_inductive_construction P z := by
    intro P z h
    obtain ⟨Q, hQ, -⟩ := scheme_main_theorem.rational_function 0
    exact ⟨Q, hQ, fun ρ _ => h ρ⟩
  let U : Subring K :=
    { carrier := {x | main_inductive_construction (· ∈ kernel_vanishes_on_range_complement) x}
      mul_mem' := fun {x y} hx hy => two _ _ _ x y (x * y) hx hy fun ρ h1 h2 => by
        rw [map_mul]; exact kernel_vanishes_on_range_complement.mul_mem _ _ h1 h2
      one_mem' := one _ _ fun ρ => by rw [map_one]; exact kernel_vanishes_on_range_complement.one_mem
      add_mem' := fun {x y} hx hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
        rw [map_add]; exact kernel_vanishes_on_range_complement.add_mem _ _ h1 h2
      zero_mem' := one _ _ fun ρ => by rw [map_zero]; exact kernel_vanishes_on_range_complement.zero_mem
      neg_mem' := fun {x} hx => two _ _ _ x x (-x) hx hx fun ρ h1 _ => by
        rw [map_neg]; exact kernel_vanishes_on_range_complement.neg_mem _ h1 }
  let N : Set K := {x | main_inductive_construction (· ∈ kernel_vanishes_on_range_complement.nonunits) x}
  obtain ⟨V, hUV, strong_approximation⟩ := scheme_main_theorem.valuation_subring_density_transfer U N
    (fun x ⟨Q, hQ, h⟩ => ⟨Q, hQ, fun ρ hρ => scheme_main_theorem.nonunits_of_valuation_subring_are_in_subring kernel_vanishes_on_range_complement (h ρ hρ)⟩)
    (one _ _ fun ρ => by rw [map_zero]; exact scheme_main_theorem.zero_is_nonunit_of_valuation_subring kernel_vanishes_on_range_complement)
    (fun x hx y hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
      rw [map_add]; exact scheme_main_theorem.nonunits_of_valuation_subring_closed_under_addition kernel_vanishes_on_range_complement h1 h2)
    (fun u hu x hx => two _ _ _ u x (u * x) hu hx fun ρ h1 h2 => by
      rw [map_mul]; exact scheme_main_theorem.unit_times_nonunit_in_valuation_subring_is_nonunit kernel_vanishes_on_range_complement h1 h2)
    (by
      rintro ⟨Q, hQ, h⟩
      obtain ⟨ρ, hρ⟩ := scheme_main_theorem.support_constraint K K' v frame_derivative_formula kernel_vanishes_on_range_complement hV0 Q hQ
      have := h ρ hρ
      rw [map_one] at this
      exact scheme_main_theorem.one_not_nonunit_of_valuation_subring kernel_vanishes_on_range_complement this)
  have hWU : ∀ w ∈ W, ((w : K') : K) ∈ U := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact h_witness_transfer ⟨w, hw, rfl⟩
  have h_size_component_2 : ∀ w ∈ W.nonunits, ((w : K') : K) ∈ N := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact h_density_transfer _ ⟨w, hw, rfl⟩
  have h_val_le_one_mem : ∀ a : dual_algebraic_closure_Q, v a ≤ 1 → algebraMap dual_algebraic_closure_Q K a ∈ U := fun a ha => by
    obtain ⟨Q, hQ, h_log_deriv_2⟩ := scheme_main_theorem.rational_function a
    exact ⟨Q, hQ, fun ρ hρ => (hρ a h_log_deriv_2).mp ha⟩
  have h_val_lt_one_mem : ∀ a : dual_algebraic_closure_Q, v a < 1 → algebraMap dual_algebraic_closure_Q K a ∈ N := fun a ha => by
    obtain ⟨Q, hQ, h_log_deriv_2⟩ := scheme_main_theorem.rational_function a
    refine ⟨Q, hQ, fun ρ hρ => ?_⟩
    show ρ (algebraMap dual_algebraic_closure_Q K a) ∈ kernel_vanishes_on_range_complement.nonunits
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact scheme_main_theorem.zero_is_nonunit_of_valuation_subring kernel_vanishes_on_range_complement
    rw [scheme_main_theorem.valuation_subring_nonunits_characterization]
    right
    rw [← map_inv₀, ← map_inv₀]
    intro opaque_X_property_from_group_data
    have h1 := (hρ a⁻¹ (Q.inv_mem h_log_deriv_2)).mpr opaque_X_property_from_group_data
    rw [map_inv₀] at h1
    have h2 : 1 < (v a)⁻¹ := (one_lt_inv₀ (v.pos ha0)).mpr ha
    linarith
  refine ⟨V, fun a => ?_, fun f => ?_⟩
  · exact (scheme_main_theorem.valuation_subring_membership_iff_ring_hom_preimage (algebraMap dual_algebraic_closure_Q K) (scheme_main_theorem.bounded_degree_set v frame_derivative_formula) V
      (fun w hw => hUV (h_val_le_one_mem w hw))
      (fun w hw => strong_approximation _ (h_val_lt_one_mem w (scheme_main_theorem.nonunit_of_nonarchimedean_valuation_has_value_lt_one v frame_derivative_formula hw))) a).trans
      (scheme_main_theorem.local_integrality_iff v frame_derivative_formula a)
  · exact scheme_main_theorem.valuation_subring_membership_iff_ring_hom_preimage K'.subtype W V (fun w hw => hUV (hWU w hw))
      (fun w hw => strong_approximation _ (h_size_component_2 w hw)) f

end bounded_height_framework.scheme_height_bounds.Scheme
