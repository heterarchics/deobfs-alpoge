import Proofs.transcendence_height_bounds_5

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds_2

open MvPolynomial NumberField Module Height V V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation height_bound_conjectures_2.Cone height_bound_conjectures_2.reduction_axioms


namespace valuation_subring_integrality_2

open Polynomial in
theorem integral_closure_under_sigma {K F : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    (R : Subalgebra ℚ K) (A : Subalgebra F K) (a σ : K) (p : R[X]) (hp : p.Monic)
    (ha : p.eval₂ (algebraMap R K) a = 0)
    (hσ : σ ∈ A) (hc : ∀ k, σ * (p.coeff k : K) ∈ A) : IsIntegral A (σ * a) := by
  have total_coeff_degree : (p.map (algebraMap R K)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  have hlift : (p.map (algebraMap R K)).scaleRoots σ ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, Polynomial.coeff_map, total_coeff_degree]
    rcases lt_or_ge k p.natDegree with hk | hk
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
      rw [hj, pow_succ]
      refine ⟨⟨_, A.mul_mem (hc k) (A.pow_mem hσ j)⟩, ?_⟩
      change σ * (p.coeff k : K) * σ ^ j = (p.coeff k : K) * (σ ^ j * σ)
      ring
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]
        have h1 : p.coeff p.natDegree = 1 := hp
        rw [h1, map_one]
        exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact ⟨0, map_zero _⟩
  have h_nat_degree_bound_2 : ((p.map (algebraMap R K)).scaleRoots σ).Monic :=
    (monic_scaleRoots_iff σ).mpr (hp.map _)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift h_nat_degree_bound_2
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  have h2 := scaleRoots_eval₂_mul (p := p.map (algebraMap R K)) (RingHom.id K) a σ
  simp only [RingHom.id_apply] at h2
  rw [Polynomial.eval, h2, ← Polynomial.eval, Polynomial.eval_map, ha, mul_zero]

theorem integral_over_adjoin_implies_integral_over_ring {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (y : K)
    (h : IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)) y) :
    IsIntegral (ring τ) y := by
  have hle : ∀ z ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ), z ∈ ring τ := by
    intro z hz
    have hz' : z ∈ (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)).restrictScalars ℚ :=
      hz
    rw [Algebra.Subalgebra.restrictScalars_adjoin] at hz'
    refine SetLike.le_def.mp (sup_le ?_ le_rfl) hz'
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp w.2
    change (w : K) ∈ ring τ
    rw [← hr]
    exact Subalgebra.algebraMap_mem _ r
  let φ : Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ) →+* ring τ :=
    { toFun := fun z => ⟨z, hle z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simpa using IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl h

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) : A.det ∈ O := by
  have hA : A = O.subtype.mapMatrix (Matrix.of fun a b => (⟨A a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hA, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a b => (⟨A a b, h a b⟩ : O))).2

theorem valuation_aeval_bound_integrality_adjoin_valuation {K : Type} [Field K] {σ : Type} [Fintype σ] (O : ValuationSubring K)
    (y : σ → K) (P : MvPolynomial σ ℤ) (N : ℕ) (hP : P.totalDegree ≤ N) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hy : ∀ i, O.valuation (y i) ≤ B) : O.valuation (aeval y P) ≤ B ^ N := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    simp
  have h2 : O.valuation (∏ i, y i ^ d i) ≤ B ^ N := by
    rw [map_prod]
    calc ∏ i, O.valuation (y i ^ d i) ≤ ∏ i, B ^ d i :=
          Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hy i) _
      _ = B ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ B ^ N := by
          refine pow_le_pow_right' hB ?_
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
  calc _ ≤ 1 * B ^ N := mul_le_mul' h1 h2
    _ = B ^ N := one_mul _

theorem aeval_homogeneous_scaling_valuation_subring_integrality_2 {K : Type} [Field K] {N e : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous e) (c : K) (y : Fin N → K) :
    aeval (fun i => c * y i) P = c ^ e * aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have total_coeff_degree := hP (MvPolynomial.mem_support_iff.mp hd)
  have : ∑ i, d i = e := by
    rw [← total_coeff_degree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [this]
  ring

theorem aeval_nonvanishing {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [map_zero]
  exact hτ (h.trans (map_zero _).symm)

theorem aeval_t_in_adjoin_t {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (y : Fin n → K)
    (p : MvPolynomial (Fin n) F) : aeval y p ∈ Algebra.adjoin F (Set.range y) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

abbrev mk_valuation_data_valuation_subring_integrality_2 {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) : transcendence_cone_data X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := fun i j => X.dual i j
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem discriminant_eq {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) (u : Fin X.n → X.K) :
    X.max_det_abs u = height_bound_conjectures_2.multiplicity_limsup (⇑(mk_valuation_data_valuation_subring_integrality_2 X).D) u := by
  unfold transcendence_data_transcendence_height_bounds_2.max_det_abs height_bound_conjectures_2.multiplicity_limsup
  rw [← Matrix.det_transpose]
  rfl

theorem sequence_term {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) (O : ValuationSubring X.K) :
    ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun k => O.valuation (X.x k))
  have hb1 : 1 ≤ O.valuation (X.x b) := by simpa [X.one] using hb 0
  have corollary_Q : X.x b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact absurd hb1 (not_le.mpr zero_lt_one)
  refine ⟨b, corollary_Q, fun i => (O.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hb i) zero_le

theorem valuation_power_bound_valuation_subring_integrality_2 {K : Type} [Field K] (O : ValuationSubring K) (c f weighted_assignment_eval V : K) (m i : ℕ)
    (hxb : weighted_assignment_eval ≠ 0) (hV : V ≠ 0) (hF : f / (weighted_assignment_eval ^ i * V ^ m) ∈ O) (W : O.ValueGroup)
    (h1 : O.valuation (c * weighted_assignment_eval) ≤ W) (h2 : O.valuation (c * V) ≤ W) :
    O.valuation (c ^ (m + i) * f) ≤ W ^ (m + i) := by
  have : c ^ (m + i) * f = f / (weighted_assignment_eval ^ i * V ^ m) * ((c * weighted_assignment_eval) ^ i * (c * V) ^ m) := by
    field_simp
    ring
  rw [this, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (W ^ i * W ^ m) :=
        mul_le_mul' ((O.valuation_le_one_iff _).mpr hF)
          (mul_le_mul' (pow_le_pow_left' h1 i) (pow_le_pow_left' h2 m))
    _ = W ^ (m + i) := by rw [one_mul, ← pow_add, add_comm]

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem evaluation_divisibility_monotone {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb hg, hz⟩

theorem mulHeightBound_le_6912_pow_totalWeight {G G' : ℕ → ℕ} (h : Lift G G') (g e : ℕ) (he : e ≤ g) :
    G (g + 1) * (e + 2) ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, is_match_at⟩ := h
  have independent_on_Z : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG b)
  have hsq : ∀ b, b * b ≤ G b := fun b => by
    have := hG b
    calc b * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := this
  have tower_growth_result : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans ((Nat.le_add_right _ 2).trans (independent_on_Z _))
  have h_nat_degree_bound_2 : ∀ k a b, a ≤ b → G^[k] a ≤ G^[k] b := fun k => (hmono.iterate k)
  set y := G (G g)
  have h1 : G (g + 1) ≤ y := hmono ((Nat.le_add_right _ 1).trans (by have := independent_on_Z g; omega))
  have h2 : e + 2 ≤ y := by
    have := independent_on_Z g
    have := independent_on_Z (G g)
    have := hmono (show g ≤ G g by omega)
    omega
  have h3 : y * y ≤ G^[3] g := by
    have := hsq y
    simpa [Function.iterate_succ_apply', y] using this
  have h4 : G^[3] g ≤ G^[99] g := by
    have := tower_growth_result 96 (G^[3] g)
    rwa [← Function.iterate_add_apply] at this
  calc G (g + 1) * (e + 2) ≤ y * y := Nat.mul_le_mul h1 h2
    _ ≤ G' g := h3.trans (h4.trans (is_match_at g))

section finite

variable {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) (q : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K))
  (v : Valuation X.K (WithZero (Multiplicative ℤ))) (R q_expansion_image_ball : Subalgebra ℚ X.K)
  (hq : Prime q) (hind : AlgebraicIndependent (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T))
  (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
    ¬ q ∣ b ∧ x * aeval (X.x ∘ X.T) b = aeval (X.x ∘ X.T) a)
  (hB : ∀ x, x ∈ q_expansion_image_ball ↔ IsIntegral R x) (h_special_eigvec : ∀ b ∈ q_expansion_image_ball, v b ≤ 1)
include hq hind hR hB h_special_eigvec

theorem aeval_in_valuation_subring_valuation_subring_integrality_2 (p : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) :
    aeval (X.x ∘ X.T) p ∈ v.valuationSubring ∧
      (¬ q ∣ p → (aeval (X.x ∘ X.T) p)⁻¹ ∈ v.valuationSubring) := by
  have h_subalgebra_le : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_special_eigvec x ((hB x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  refine ⟨(v.mem_valuationSubring_iff _).mpr (h_subalgebra_le _ ((hR _).mpr ⟨p, 1, hq.not_dvd_one, by simp⟩)),
    fun hp => (v.mem_valuationSubring_iff _).mpr (h_subalgebra_le _ ((hR _).mpr ⟨1, p, hp, ?_⟩))⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero q)
  have : aeval (X.x ∘ X.T) p ≠ 0 := fun h => hp0 (hind (h.trans (map_zero _).symm))
  simp [this]

theorem derivative_in_valuation_subring_integral (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (a : X.K) (ha : a ∈ q_expansion_image_ball) : X.D j a ∈ v.valuationSubring := by
  classical
  obtain ⟨p, pm_intertwining_2, hpa⟩ := (hB a).mp ha
  have co_intertwining : ∀ k, ∃ α β : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ q ∣ β ∧ (p.coeff k : X.K) * aeval (X.x ∘ X.T) β = aeval (X.x ∘ X.T) α :=
    fun k => (hR _).mp (p.coeff k).2
  choose α β hβ hαβ using co_intertwining
  set S := ∏ k ∈ Finset.range (p.natDegree + 1), β k with h_s_def_3
  have hS : ¬ q ∣ S := by
    rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hβ k hk
  set A := Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range (X.x ∘ X.T))
  have h_sigma_6 : aeval (X.x ∘ X.T) S ∈ A := aeval_t_in_adjoin_t _ _
  have hc : ∀ k, aeval (X.x ∘ X.T) S * (p.coeff k : X.K) ∈ A := by
    intro k
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · have : aeval (X.x ∘ X.T) S * (p.coeff k : X.K) = aeval (X.x ∘ X.T) (α k) *
          aeval (X.x ∘ X.T) (∏ l ∈ (Finset.range (p.natDegree + 1)).erase k, β l) := by
        rw [← hαβ k, h_s_def_3, ← Finset.mul_prod_erase _ _ hk, map_mul]
        ring
      rw [this]
      exact A.mul_mem (aeval_t_in_adjoin_t _ _)
        (aeval_t_in_adjoin_t _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      simp
  have hint : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S * a) :=
    integral_over_adjoin_implies_integral_over_ring _ _ (integral_closure_under_sigma R A a _ p pm_intertwining_2 hpa h_sigma_6 hc)
  have h_is_integral_5 : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S) :=
    integral_over_adjoin_implies_integral_over_ring _ _ (isIntegral_algebraMap (x := (⟨_, h_sigma_6⟩ : A)))
  have h1 := hD _ hint
  have h2 := hD _ h_is_integral_5
  obtain ⟨-, h_sigma_2⟩ := aeval_in_valuation_subring_valuation_subring_integrality_2 X q v R q_expansion_image_ball hq hind hR hB h_special_eigvec S
  have h_sigma_2 := h_sigma_2 hS
  have h_aeval_integral : a ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr (h_special_eigvec a ha)
  have hS0 : S ≠ 0 := by rintro h; exact hS (h ▸ dvd_zero q)
  have h_sigma_exists_2 : aeval (X.x ∘ X.T) S ≠ 0 := fun h => hS0 (hind (h.trans (map_zero _).symm))
  have : X.D j a = (aeval (X.x ∘ X.T) S)⁻¹ * (X.D j (aeval (X.x ∘ X.T) S * a) -
      a * X.D j (aeval (X.x ∘ X.T) S)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_sigma_2 (sub_mem h1 (mul_mem h_aeval_integral h2))

theorem derivative_in_valuation_subring_unit (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ q_expansion_image_ball, ∃ b ∈ q_expansion_image_ball, v b = 1 ∧ x * b = a)
    (w : X.K) (hw : v w = 1) : X.D j w ∈ v.valuationSubring := by
  obtain ⟨a, ha, b, hb, hvb, hwb⟩ := hunit w hw
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvb
    exact zero_ne_one hvb
  have h_valuation_subring_4 : b⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvb, inv_one]
  have h_w_bound : w ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr hw.le
  have h1 := derivative_in_valuation_subring_integral X q v R q_expansion_image_ball hq hind hR hB h_special_eigvec j hD a ha
  have h2 := derivative_in_valuation_subring_integral X q v R q_expansion_image_ball hq hind hR hB h_special_eigvec j hD b hb
  have : X.D j w = b⁻¹ * (X.D j a - w * X.D j b) := by
    rw [← hwb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_valuation_subring_4 (sub_mem h1 (mul_mem h_w_bound h2))

theorem determinant_of_units_in_valuation_subring
    (hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ q_expansion_image_ball, ∃ b ∈ q_expansion_image_ball, v b = 1 ∧ x * b = a)
    (u : Fin X.n → X.K) (hu : ∀ l, v.valuationSubring.valuation (u l) = 1) :
    height_bound_conjectures_2.multiplicity_limsup (⇑X.D) u ∈ v.valuationSubring := by
  apply det_mem_valuation_subring_intermediate_field_integral_subalgebra
  intro a l
  simp only [Matrix.of_apply]
  have hvu : v (u l) = 1 := by
    have := (v.isEquiv_valuation_valuationSubring.eq_iff (r := u l) (s := 1)).mpr
      (by rw [hu, map_one])
    rwa [map_one] at this
  rw [div_eq_mul_inv]
  refine mul_mem (derivative_in_valuation_subring_unit X q v R q_expansion_image_ball hq hind hR hB h_special_eigvec a (hD a) hunit (u l) hvu) ?_
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvu, inv_one]

end finite

section core

variable {M r : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (ring_int_embedding : Fin r) (E : ℕ)
  (jet_data_structure_analytic_stratification_jets Hc : MvPolynomial (Fin X.n) ℤ)

abbrev den : X.K :=
  aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets * aeval (X.x ∘ X.T) Hc ^ (E + 1) * aeval X.x (B ring_int_embedding)

theorem homogeneous_aeval_factorization_valuation_subring_integrality_2 (hE : (B ring_int_embedding).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    aeval X.x (B ring_int_embedding) = X.x b ^ E * aeval (fun i => X.x i / X.x b) (B ring_int_embedding) := by
  conv_lhs => rw [show X.x = fun i => X.x b * (X.x i / X.x b) from funext fun i => by field_simp]
  exact aeval_homogeneous_scaling_valuation_subring_integrality_2 _ hE _ _

theorem combined_construction (hE : (B ring_int_embedding).IsHomogeneous E) (O : ValuationSubring X.K) (log_height_division_bound : n_residue_valuation_subring X.n O)
    (W : O.ValueGroup) (h_h_le_u : O.valuation (aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets) ≤ W)
    (hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ W)
    (h_s_c_ne_zero : ∀ b u, X.x b ≠ 0 → (∀ k, X.x k / X.x b ∈ O) → X.max_det_abs u ≠ 0 →
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1) → O.valuation (den X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc * X.max_det_abs u) ≤ W ^ (E + 2))
    (m i : ℕ) (f : X.K) (hf : X.bounded_degree_polynomial_family B m i f) :
    O.valuation (den X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc ^ (m + i) * f) ≤ (W ^ (E + 2)) ^ (m + i) := by
  obtain ⟨b, corollary_Q, hbO⟩ := sequence_term X O
  obtain ⟨u, hu0, hF, cone_witt_cond⟩ := hf O b log_height_division_bound corollary_Q hbO
  refine valuation_power_bound_valuation_subring_integrality_2 O _ f (X.x b) (X.max_det_abs u) m i corollary_Q hu0 hF _ ?_ (h_s_c_ne_zero b u corollary_Q hbO hu0 cone_witt_cond)
  have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B ring_int_embedding)) ≤ 1 := by
    have := valuation_aeval_bound_integrality_adjoin_valuation O (fun i => X.x i / X.x b) (B ring_int_embedding) _ le_rfl 1 le_rfl
      (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    rwa [one_pow] at this
  have : den X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc * X.x b = aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ (E + 1) * aeval (fun i => X.x i / X.x b) (B ring_int_embedding) := by
    rw [den, homogeneous_aeval_factorization_valuation_subring_integrality_2 X B ring_int_embedding E hE b corollary_Q]
    ring
  rw [this, map_mul, map_mul, map_pow]
  calc _ ≤ W * W ^ (E + 1) * 1 := mul_le_mul' (mul_le_mul' h_h_le_u (pow_le_pow_left' (hAx b) _)) hβ
    _ = W ^ (E + 2) := by rw [mul_one, ← pow_succ']

theorem den_expanded_form (hE : (B ring_int_embedding).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    den X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc = aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets * aeval (X.x ∘ X.T) Hc *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ E * aeval (fun i => X.x i / X.x b) (B ring_int_embedding) := by
  rw [den, homogeneous_aeval_factorization_valuation_subring_integrality_2 X B ring_int_embedding E hE b hb]
  ring

end core

end valuation_subring_integrality_2

theorem valuation_subring_integrality_2 : lift_transfer_property_a := by
  intro pole divisor G G' hlift h_bound_61 bound clear g M r B e X h_condition_2 hX hB
  obtain ⟨ring_int_embedding, hj0⟩ := hB
  have hM : M ≤ g := by have := h_condition_2.1; omega
  have hind : AlgebraicIndependent ℚ (X.x ∘ X.T) := X.basis.1
  have hn : X.n ≤ M + 1 := by
    have hT : Function.Injective X.T := Function.Injective.of_comp hind.injective
    simpa using Fintype.card_le_of_injective X.T hT
  have h_rat_expansion_2 : has_rational_expansion (g + 1) (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X).τ :=
    ⟨hind, by omega, M + 1, by omega, X.x,
      fun l => valuation_subring_integrality_2.evaluation_divisibility_monotone (hX l) (by omega), X.top⟩
  obtain ⟨jet_data_structure_analytic_stratification_jets, h_jet_property, h_jet_bound, h_h_le_u⟩ := (bound (g + 1) X.n (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X) h_rat_expansion_2).1
  obtain ⟨Hc, h_hc_nonneg, h_c_property, -, h_continuous_on⟩ := clear (g + 1) X.n (by omega)
  have h_ring_int_ne_zero : B ring_int_embedding ≠ 0 := by
    rintro h
    rw [h, map_zero] at hj0
    exact hj0 rfl
  have hE := (h_condition_2.2.1 ring_int_embedding).1
  have h_eval_factorization : e ring_int_embedding ≤ g := by
    rw [← hE.totalDegree h_ring_int_ne_zero]
    exact (h_condition_2.2.1 ring_int_embedding).2.1
  set E := e ring_int_embedding with h_e_def_2
  have h_poly_coeff_nonneg : aeval (X.x ∘ X.T) Hc ≠ 0 := valuation_subring_integrality_2.aeval_nonvanishing hind h_hc_nonneg
  refine ⟨valuation_subring_integrality_2.den X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (valuation_subring_integrality_2.aeval_nonvanishing hind h_jet_property) (pow_ne_zero _ h_poly_coeff_nonneg)) hj0
  intro m i f hf
  refine ⟨?_, ?_⟩
  · by_contra hni
    have h_t_upper : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T) := by
      refine ⟨hind.extendScalars _, fun s hs hsub => X.basis.2 s ?_ hsub⟩
      exact hs.restrictScalars (algebraMap ℚ (⊥ : IntermediateField ℚ X.K)).injective
    have hfg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
      apply IntermediateField.FG.of_restrictScalars (K := ℚ)
      rw [IntermediateField.restrictScalars_top]
      exact (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X).fg
    obtain ⟨q, v, R, q_expansion_image_ball, -, hq, h_weight_cond, h_val_pos, hR, hB1, -, h_special_eigvec, hunit⟩ :=
      pole X.K ⊥ hfg X.n (X.x ∘ X.T) h_t_upper _ (fun h => hni (valuation_subring_integrality_2.integral_over_adjoin_implies_integral_over_ring _ _ h))
    have heq := v.isEquiv_valuation_valuationSubring
    set ι := algebraMap ℚ (⊥ : IntermediateField ℚ X.K) with h_renamed_2
    have iota_sum_eq_j_pow : Function.Surjective ι := fun w =>
      ⟨IntermediateField.botEquiv ℚ X.K w, by
        rw [h_renamed_2, ← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
    have hψ : Function.Bijective (MvPolynomial.map (σ := Fin X.n) ι) :=
      ⟨MvPolynomial.map_injective _ ι.injective, MvPolynomial.map_surjective _ iota_sum_eq_j_pow⟩
    set h_homogeneous_psi := RingEquiv.ofBijective _ hψ
    obtain ⟨q', rfl⟩ := hψ.2 q
    have hq' : Prime q' := (MulEquiv.prime_iff h_homogeneous_psi).mp hq
    have h_aeval_zero_3 : ∀ p : MvPolynomial (Fin X.n) ℚ,
        aeval (X.x ∘ X.T) (MvPolynomial.map ι p) = aeval (X.x ∘ X.T) p := fun p =>
      MvPolynomial.aeval_map_algebraMap _ _ _
    have hnd : ∀ c, ¬ q' ∣ c → ¬ MvPolynomial.map ι q' ∣ MvPolynomial.map ι c := by
      intro c hc h
      apply hc
      have := map_dvd h_homogeneous_psi.symm h
      rwa [show MvPolynomial.map ι q' = h_homogeneous_psi q' from rfl, show MvPolynomial.map ι c = h_homogeneous_psi c from rfl,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    have pm_intertwining_2 := fun p => valuation_subring_integrality_2.aeval_in_valuation_subring_valuation_subring_integrality_2 X _ v R q_expansion_image_ball hq h_t_upper.1 hR hB1 h_special_eigvec p
    set O := v.valuationSubring
    have h_k_bound_6 : ∀ k, (X.x ∘ X.T) k ∈ O := fun k => by simpa using (pm_intertwining_2 (MvPolynomial.X k)).1
    have hcont : rationals_and_elements_in_valuation_subring O (X.x ∘ X.T) := ⟨fun r' => by
      simpa using (pm_intertwining_2 (MvPolynomial.C (ι r'))).1, h_k_bound_6⟩
    have h_residue_nonzero : ∀ c, ¬ q' ∣ c → O.valuation (aeval (X.x ∘ X.T) c) = 1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := pm_intertwining_2 (MvPolynomial.map ι c)
      have h2 := h2 (hnd c hc)
      rw [h_aeval_zero_3] at h1 h2
      rw [← O.valuation_le_one_iff] at h1 h2
      rw [map_inv₀] at h2
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      have hx0 : aeval (X.x ∘ X.T) c ≠ 0 := fun h => hc0 (hind (h.trans (map_zero _).symm))
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)).mp h2)
    have h_prime_zeta_trunc : O.valuation (aeval (X.x ∘ X.T) q') < 1 := by
      rw [← h_aeval_zero_3]
      have := (heq.lt_iff_lt (x := aeval (X.x ∘ X.T) (MvPolynomial.map ι q')) (y := 1)).mp
        (by rwa [map_one])
      rwa [map_one] at this
    obtain ⟨h_diff_on_exists, divisor_witness⟩ := (divisor X.n (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X) O).1 q' hq' hcont h_prime_zeta_trunc h_residue_nonzero
    have h_divisor_prop_2 := (divisor X.n (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X) O).2.2
    have padic_val_bound : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ 1 := fun k =>
      (O.valuation_le_one_iff _).mpr (h_k_bound_6 k)
    have h_valuation_eq_3 : O.valuation (aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets) ≤ 1 := by
      simpa using valuation_subring_integrality_2.valuation_aeval_bound_integrality_adjoin_valuation O _ jet_data_structure_analytic_stratification_jets _ le_rfl 1 le_rfl padic_val_bound
    have hA1 : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ 1 := by
      simpa using valuation_subring_integrality_2.valuation_aeval_bound_integrality_adjoin_valuation O _ Hc _ le_rfl 1 le_rfl padic_val_bound
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ 1 := fun k => by
      simpa using h_continuous_on (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X) O (X.x k)
        (valuation_subring_integrality_2.evaluation_divisibility_monotone (hX k) (by omega)) 1 le_rfl padic_val_bound
    have key := valuation_subring_integrality_2.combined_construction X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc hE O h_diff_on_exists 1 h_valuation_eq_3 hAx ?_ m i f hf
    · rw [one_pow, one_pow, O.valuation_le_one_iff] at key
      exact absurd ((v.mem_valuationSubring_iff _).mp key) (not_le.mpr h_weight_cond)
    intro b u corollary_Q hbO hu0 cone_witt_cond
    rw [one_pow, valuation_subring_integrality_2.discriminant_eq]
    have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B ring_int_embedding)) ≤ 1 := by
      simpa using valuation_subring_integrality_2.valuation_aeval_bound_integrality_adjoin_valuation O (fun i => X.x i / X.x b) (B ring_int_embedding) _ le_rfl 1 le_rfl
        (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    have hden := valuation_subring_integrality_2.den_expanded_form X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc hE b corollary_Q
    rw [hden]
    set A := aeval (X.x ∘ X.T) Hc
    set β := aeval (fun i => X.x i / X.x b) (B ring_int_embedding)
    set V := height_bound_conjectures_2.multiplicity_limsup (⇑(valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X).D) u
    by_cases hdvd : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) jet_data_structure_analytic_stratification_jets
    · obtain ⟨r', hr'⟩ := hdvd
      have h_aeval_factor_2 : aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets = aeval (X.x ∘ X.T) q' * aeval (X.x ∘ X.T) r' := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ, hr', map_mul]
      have h_lower_bound : O.valuation (aeval (X.x ∘ X.T) r') ≤ 1 := by
        rw [O.valuation_le_one_iff, ← h_aeval_zero_3]
        exact (pm_intertwining_2 _).1
      have hqv : O.valuation (aeval (X.x ∘ X.T) q' * V) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (divisor_witness u)
      have : aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets * A * (A * X.x b) ^ E * β * V =
          aeval (X.x ∘ X.T) q' * V * aeval (X.x ∘ X.T) r' * A * (A * X.x b) ^ E * β := by
        rw [h_aeval_factor_2]
        ring
      rw [this, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ 1 * 1 * 1 * 1 ^ E * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hqv h_lower_bound) hA1)
              (pow_le_pow_left' (hAx b) _)) hβ
        _ = 1 := by simp
    · have hu1 : O.valuation (aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets) = 1 := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ]
        exact h_residue_nonzero _ hdvd
      have hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ O := fun j y hy =>
        h_h_le_u O hcont hu1 y hy j
      have hreg := valuation_subring_integrality_2.determinant_of_units_in_valuation_subring X _ v R q_expansion_image_ball hq h_t_upper.1 hR hB1 h_special_eigvec hD hunit
      by_cases hc : ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1
      · have fatou_component : O.valuation V ≤ 1 := (O.valuation_le_one_iff _).mpr (hreg u (cone_witt_cond hc))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow]
        calc _ ≤ 1 * 1 * 1 ^ E * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h_valuation_eq_3 hA1)
                (pow_le_pow_left' (hAx b) _)) hβ) fatou_component
          _ = 1 := by simp
      · push Not at hc
        have beta_lt_pow : O.valuation β < 1 := lt_of_le_of_ne hβ (hc ring_int_embedding)
        have pi_ne_zero_2 : (A * X.x b) ^ E * β ≠ 0 := by
          have : (A * X.x b) ^ E * β = A ^ E * aeval X.x (B ring_int_embedding) := by
            rw [valuation_subring_integrality_2.homogeneous_aeval_factorization_valuation_subring_integrality_2 X B ring_int_embedding E hE b corollary_Q]
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero _ h_poly_coeff_nonneg) hj0
        have h_val_lt_one_10 : O.valuation ((A * X.x b) ^ E * β) < 1 := by
          rw [map_mul, map_pow]
          calc _ ≤ 1 ^ E * O.valuation β := mul_le_mul' (pow_le_pow_left' (hAx b) _) le_rfl
            _ < 1 := by rw [one_pow, one_mul]; exact beta_lt_pow
        obtain ⟨u₀, h_u0_le_u, hle⟩ := h_divisor_prop_2 _ pi_ne_zero_2 h_diff_on_exists h_val_lt_one_10
        have h2 : O.valuation ((A * X.x b) ^ E * β * V) ≤ 1 := by
          refine (hle u).trans ?_
          rw [pow_one]
          exact (O.valuation_le_one_iff _).mpr (hreg u₀ h_u0_le_u)
        have : aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets * A * (A * X.x b) ^ E * β * V =
            aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets * A * ((A * X.x b) ^ E * β * V) := by ring
        rw [this, map_mul, map_mul]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' h_valuation_eq_3 hA1) h2
          _ = 1 := by simp
  · intro l O hO
    obtain ⟨⟨-, hz⟩, h_eval_vanishes, -⟩ := hO 0
    have g_nonzero_tau : (X.x ∘ X.T) l ≠ 0 := by
      intro h
      exact (hind.transcendental l).ne_zero h
    have equiv_witness : 1 < O.valuation ((X.x ∘ X.T) l) := by
      rw [Function.update_self, map_inv₀] at h_eval_vanishes
      exact (inv_lt_one₀ ((Valuation.pos_iff _).mpr g_nonzero_tau)).mp h_eval_vanishes
    have h_tau_fixed : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ O.valuation ((X.x ∘ X.T) l) := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      have := hz k
      rw [Function.update_of_ne hk] at this
      exact ((O.valuation_le_one_iff _).mpr this).trans equiv_witness.le
    obtain ⟨h_diff_on_exists, h_divisor_bound_2⟩ := (divisor X.n (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X) O).2.1 l hO
    set is_good_bilinear_set_2 := O.valuation ((X.x ∘ X.T) l) with is_good_bilinear_set
    set N := G (g + 1) with card_def_2
    have good_set_le : 1 ≤ is_good_bilinear_set_2 := equiv_witness.le
    have valuation_bound_5 : O.valuation (aeval (X.x ∘ X.T) jet_data_structure_analytic_stratification_jets) ≤ is_good_bilinear_set_2 ^ N :=
      valuation_subring_integrality_2.valuation_aeval_bound_integrality_adjoin_valuation O _ jet_data_structure_analytic_stratification_jets N h_jet_bound.1 is_good_bilinear_set_2 good_set_le h_tau_fixed
    have hAB : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ is_good_bilinear_set_2 ^ N :=
      valuation_subring_integrality_2.valuation_aeval_bound_integrality_adjoin_valuation O _ Hc N h_c_property.1 is_good_bilinear_set_2 good_set_le h_tau_fixed
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ is_good_bilinear_set_2 ^ N := fun k =>
      h_continuous_on (valuation_subring_integrality_2.mk_valuation_data_valuation_subring_integrality_2 X) O (X.x k) (valuation_subring_integrality_2.evaluation_divisibility_monotone (hX k) (by omega))
        is_good_bilinear_set_2 good_set_le h_tau_fixed
    have key := valuation_subring_integrality_2.combined_construction X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc hE O h_diff_on_exists (is_good_bilinear_set_2 ^ N) valuation_bound_5 hAx ?_ m i f hf
    · rw [← O.valuation_le_one_iff, map_div₀, map_pow]
      refine div_le_one_of_le₀ (key.trans ?_) zero_le
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      refine pow_le_pow_right' good_set_le ?_
      have := valuation_subring_integrality_2.mulHeightBound_le_6912_pow_totalWeight hlift g E h_eval_factorization
      rw [← card_def_2] at this
      exact Nat.mul_le_mul_right _ this
    · intro b u corollary_Q hbO hu0 _
      have hvol : O.valuation (X.max_det_abs u) ≤ 1 := by
        rw [valuation_subring_integrality_2.discriminant_eq, O.valuation_le_one_iff]
        exact h_divisor_bound_2 u
      have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B ring_int_embedding)) ≤ 1 := by
        have := valuation_subring_integrality_2.valuation_aeval_bound_integrality_adjoin_valuation O (fun i => X.x i / X.x b) (B ring_int_embedding) _ le_rfl 1 le_rfl
          (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
        rwa [one_pow] at this
      rw [valuation_subring_integrality_2.den_expanded_form X B ring_int_embedding E jet_data_structure_analytic_stratification_jets Hc hE b corollary_Q, map_mul, map_mul, map_mul, map_mul,
        map_pow]
      calc _ ≤ is_good_bilinear_set_2 ^ N * is_good_bilinear_set_2 ^ N * (is_good_bilinear_set_2 ^ N) ^ E * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' valuation_bound_5 hAB)
              (pow_le_pow_left' (hAx b) _)) hβ) hvol
        _ = (is_good_bilinear_set_2 ^ N) ^ (E + 2) := by rw [mul_one, mul_one, pow_add, mul_comm, sq]

end bounded_height_framework.transcendence_height_bounds_2
