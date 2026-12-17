module
public import Proofs.galois_torsion_height

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

namespace valuation_torsion_galois

open valuation_height_bounds_4 diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve Matrix
open scoped Classical

section l_function_analytic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem valuation_of_one_valuation_torsion_galois : local_deficiency v (1 : K) = 0 := by
  simp [local_deficiency]

theorem order_mul_additive_valuation_height_bounds_5 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : local_deficiency v (a * b) = local_deficiency v a + local_deficiency v b := by
  rw [local_deficiency, local_deficiency, local_deficiency, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem valuation_prod_valuation_properties_4 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    local_deficiency v (∏ i ∈ s, f i) = ∑ i ∈ s, local_deficiency v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [valuation_of_one_valuation_torsion_galois]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      order_mul_additive_valuation_height_bounds_5 v (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem valuation_unit_power {x : K} (hx : v.valuation K x = 1) (n : ℕ) :
    local_deficiency v (x ^ n) = 0 := by
  simp [local_deficiency, map_pow, hx]

end l_function_analytic

theorem height_one_spectrum_extension {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : ℕ), e ∣ Module.finrank F K ∧
      ∀ x : F, local_deficiency w' (algebraMap F K x) = e * local_deficiency w x := by
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P
  let w' : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hPl
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_, fun x => ?_⟩
  · let : MulSemiringAction Gal(K/F) (𝓞 K) := IsIntegralClosure.MulSemiringAction (𝓞 F) F K (𝓞 K)
    have := IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
    have is_unit_preserved_under_ring_map : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) w.asIdeal ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact w.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _ is_unit_preserved_under_ring_map,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal Gal(K/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K) Gal(K/F)]
    exact (dvd_mul_right _ _).mul_left _
  · rw [local_deficiency, local_deficiency, ← HeightOneSpectrum.valuation_liesOver K w w' x, WithZero.log_pow]
    simp

section Action

variable {F : Type} [Field F]

theorem gal_action_composition (W : WeierstrassCurve F) (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : weierstrass_points_algebraic_closure W) : galois_action_on_weierstrass_points W (σ * τ) T = galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W τ T) := by
  simp only [galois_action_on_weierstrass_points]
  rw [Affine.Point.map_map]
  rfl

theorem identity_element_left_mul (W : WeierstrassCurve F) (T : weierstrass_points_algebraic_closure W) : galois_action_on_weierstrass_points W 1 T = T := by
  cases T <;> rfl

theorem torsion_subgroup_exponent_p {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by ext i; simp
  rw [this, map_zero]

theorem gal_action_pth_power_implies_fixed (scalar_point_eq_zero : matrix_order_p_implies_identity) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : supersingular_reduction_condition W p) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W (σ ^ p) T = T) :
    ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W σ T = T := by
  obtain ⟨e, J, ⟨hinj, hsurj⟩, left_kernel_of_one_minus_eps, hact⟩ := hN
  have hex : ∀ a, ∃ b, e b = galois_action_on_weierstrass_points W σ (e a) := fun a => by
    obtain ⟨b, hb⟩ := hsurj (galois_action_on_weierstrass_points W σ (e a))
      (by rw [← map_nsmul, torsion_subgroup_exponent_p, map_zero])
    exact ⟨b, hb⟩
  choose φ hφ using hex
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
  let h_galois_embedding := (AddMonoidHom.mk' φ bound_add_diophantine_approximation_bounds_7).toZModLinearMap p
  let g : Matrix (Fin 2) (Fin 2) (ZMod p) := (LinearMap.toMatrix' h_galois_embedding)ᵀ
  have hg : ∀ a, a ᵥ* g = φ a := fun a => by
    simp only [g, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have discrete_gaussian_lattice : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ a, a ᵥ* M = a ᵥ* N) → M = N := by
    intro M N h
    have : Mᵀ = Nᵀ := Matrix.toLin'.injective (LinearMap.ext fun a => by
      simp only [Matrix.toLin'_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, h])
    simpa using congrArg Matrix.transpose this
  obtain ⟨s, hs⟩ := hact σ
  have hcomm : g * J = J * g ∨ g * J = -(J * g) := by
    have key : ∀ a, a ᵥ* (J * g) = (s : ℤ) • (a ᵥ* (g * J)) := fun a => by
      apply hinj
      rw [← Matrix.vecMul_vecMul, hg, hφ, hs a (φ a) (hφ a).symm, ← Matrix.vecMul_vecMul, hg,
        map_zsmul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · left; exact (discrete_gaussian_lattice _ _ fun a => by simpa using key a).symm
    · right
      have : J * g = -(g * J) := discrete_gaussian_lattice _ _ fun a => by simpa [Matrix.vecMul_neg] using key a
      rw [this, neg_neg]
  have tower_growth_result : ∀ k a, e (φ^[k] a) = galois_action_on_weierstrass_points W (σ ^ k) (e a) ∧ a ᵥ* g ^ k = φ^[k] a := by
    intro k
    induction k with
    | zero => intro a; simp [identity_element_left_mul]
    | succ k ih =>
      intro a
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hφ, (ih a).1, ← gal_action_composition, ← pow_succ']
      · rw [pow_succ, ← Matrix.vecMul_vecMul, (ih a).2, hg, Function.iterate_succ_apply']
  have hgp : g ^ p = 1 := discrete_gaussian_lattice _ _ fun a => by
    rw [(tower_growth_result p a).2, Matrix.vecMul_one]
    exact hinj (by rw [(tower_growth_result p a).1, hσ _ (torsion_subgroup_exponent_p e a)])
  have hg1 := scalar_point_eq_zero p hp2 J g left_kernel_of_one_minus_eps hcomm hgp
  intro T hT
  obtain ⟨a, rfl⟩ := hsurj T hT
  rw [← hφ, ← hg, hg1, Matrix.vecMul_one]

theorem galois_fixed_field_degree_not_div_p (scalar_point_eq_zero : matrix_order_p_implies_identity) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : supersingular_reduction_condition W p) (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ ∈ L.fixingSubgroup ↔ ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W σ T = T) :
    ¬ p ∣ Module.finrank F L := by
  intro hdvd
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card p hdvd
  let σ := τ.liftNormal (AlgebraicClosure F)
  have h_val_ge_one : ∀ x : L, σ (x : AlgebraicClosure F) = ((τ x : L) : AlgebraicClosure F) :=
    fun x => AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) x
  have house_pow_le_pow_house : ∀ k (x : L), (σ ^ k) (x : AlgebraicClosure F) = ((τ ^ k) x : AlgebraicClosure F) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, h_val_ge_one, ih, pow_succ, AlgEquiv.mul_apply]
  have hpq_result : σ ^ p ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [house_pow_le_pow_house p ⟨x, hx⟩, ← hτ, pow_orderOf_eq_one]
    rfl
  have hσ : σ ∈ L.fixingSubgroup := (hfix σ).2 (gal_action_pth_power_implies_fixed scalar_point_eq_zero hp2 hN σ ((hfix _).1 hpq_result))
  have hτ1 : τ = 1 := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [← h_val_ge_one]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2
  rw [hτ1, orderOf_one] at hτ
  exact (Fact.out : p.Prime).one_lt.ne hτ

end Action

section Transfer

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] (W : WeierstrassCurve F)

theorem base_change_composition : (W.baseChange K).map (algebraMap K M) = W.baseChange M :=
  WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom F K M)

theorem base_change_point_x_coordinate (Q : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) Q).xRep 0 =
      algebraMap K M (Q.xRep 0) := by
  cases Q with
  | zero => exact (map_one (algebraMap K M)).symm
  | some x y h => simp [Affine.Point.map_some]

theorem base_change_scalar_mul_commutes (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    algebraMap K M (division_polynomial_product (W.baseChange K) p P) =
      division_polynomial_product (W.baseChange M) p
        (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) P) := by
  have hb₂ : (W.baseChange M).b₂ = algebraMap K M (W.baseChange K).b₂ := by
    rw [← base_change_composition (K := K), map_b₂]
  have h_4 : (W.baseChange M).b₄ = algebraMap K M (W.baseChange K).b₄ := by
    rw [← base_change_composition (K := K), map_b₄]
  have coefficients_integral : (W.baseChange M).b₆ = algebraMap K M (W.baseChange K).b₆ := by
    rw [← base_change_composition (K := K), map_b₆]
  have hΔ : (W.baseChange M).Δ = algebraMap K M (W.baseChange K).Δ := by
    rw [← base_change_composition (K := K), map_Δ]
  simp only [division_polynomial_product, weierstrass_cubic_polynomial, map_div₀, map_pow, map_prod, map_add, map_mul, map_ofNat,
    ← map_nsmul, base_change_point_x_coordinate, hb₂, h_4, coefficients_integral, hΔ]

end Transfer

theorem torsion_point_rational_over_fixed_field {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {p : ℕ}
    (L : IntermediateField F (AlgebraicClosure F))
    (hfix : ∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W σ T = T)
    (T : weierstrass_points_algebraic_closure W) (hT : p • T = 0) : ∃ P : (W.baseChange L).toAffine.Point,
      Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F)) P = T := by
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact hz
    have hxy : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ => by
      have := hfix σ hσ _ hT
      simp only [galois_action_on_weierstrass_points, Affine.Point.map_some, Affine.Point.some.injEq] at this
      exact this
    let x' : L := ⟨x, hmem x fun σ hσ => (hxy σ hσ).1⟩
    let y' : L := ⟨y, hmem y fun σ hσ => (hxy σ hσ).2⟩
    have hns : (W.baseChange L).toAffine.Nonsingular x' y' :=
      (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom F L (AlgebraicClosure F)).injective
        x' y').mp h
    exact ⟨.some x' y' hns, rfl⟩

end valuation_torsion_galois

open valuation_height_bounds_4 diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve valuation_torsion_galois
open scoped Classical

theorem combined_hypotheses_chain_implies_main : valuation_torsion_galois := by
  intro factorization_eq h_equivariant_perm h_mem_t_2 scalar_point_eq_zero F _ _ W p hΔ hp hp_lower_bound hN w hwp hj
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨e, he, H_product_rule⟩ := h_equivariant_perm F W p hΔ hp3
  obtain ⟨L, _, _, hfix⟩ := h_mem_t_2 F W p hΔ hp3
  have : NumberField L := NumberField.of_module_finite F L
  have product_rule_arg := galois_fixed_field_degree_not_div_p scalar_point_eq_zero (by omega) hN L hfix
  obtain ⟨w', E, hE, add_order_eq_n⟩ := height_one_spectrum_extension (K := L) w
  have h_e_eq_zero : E ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (zero_dvd_iff.1 hE)
  have h_mul_ne_zero : ¬ p ∣ E := fun h => product_rule_arg (h.trans hE)
  choose P hP using fun v : Fin 2 → ZMod p =>
    torsion_point_rational_over_fixed_field L (fun σ hσ => (hfix σ).1 hσ) (e v) (torsion_subgroup_exponent_p e v)
  have h_aeval_equality : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_s_lt_j_plus_l : j_invariant_variant (W.baseChange L) = algebraMap F L (j_invariant_variant W) := by
    simp only [j_invariant_variant, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]
  have h_add_order_eq_p_2 : ∀ v, v ≠ 0 → addOrderOf (P v) = p := by
    intro v boolean_component_weight
    rw [← addOrderOf_injective _ (Affine.Point.map_injective
      (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F))) (P v), hP v]
    refine addOrderOf_eq_prime (torsion_subgroup_exponent_p e v) fun h0 => boolean_component_weight (he.1 ?_)
    rw [h0, map_zero]
  set S := Finset.univ.erase (0 : Fin 2 → ZMod p) with h_s_def_3
  have hr0 : ∀ v ∈ S, division_polynomial_product (W.baseChange L) p (P v) ≠ 0 := fun v boolean_component_weight =>
    (factorization_eq L (W.baseChange L) p (P v) h_aeval_equality hp hp3
      (by convert h_add_order_eq_p_2 v (Finset.ne_of_mem_erase boolean_component_weight))).1
  have prod_rho_eq_one : algebraMap F L ((p : F) ^ (12 * (p - 1))) *
      ∏ v ∈ S, division_polynomial_product (W.baseChange L) p (P v) = 1 := by
    apply (algebraMap L (AlgebraicClosure F)).injective
    rw [map_mul, map_prod, map_one, ← IsScalarTower.algebraMap_apply, map_pow, map_natCast, ← H_product_rule]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [base_change_scalar_mul_commutes W p (P v), ← hP v]
    congr!
  have hsum : ∑ v ∈ S, local_deficiency w' (division_polynomial_product (W.baseChange L) p (P v)) = 0 := by
    have h := congrArg (local_deficiency w') prod_rho_eq_one
    rw [order_mul_additive_valuation_height_bounds_5 _ ((map_ne_zero _).2 (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (Finset.prod_ne_zero_iff.2 hr0), valuation_prod_valuation_properties_4 _ _ _ hr0, add_order_eq_n,
      valuation_unit_power w hwp, mul_zero, zero_add, valuation_of_one_valuation_torsion_galois] at h
    exact h
  have h_valuation_le_one_2 : local_deficiency w' (j_invariant_variant (W.baseChange L)) = E * local_deficiency w (j_invariant_variant W) := by rw [h_s_lt_j_plus_l, add_order_eq_n]
  have hneg : E * local_deficiency w (j_invariant_variant W) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero h_e_eq_zero) hj
  by_contra term_drinrm
  have cubic_diophantine_bound_for_helper_fn : ∀ v ∈ S, local_deficiency w' (division_polynomial_product (W.baseChange L) p (P v)) ≤
      ((p : ℤ) - 1) * (E * local_deficiency w (j_invariant_variant W)) := by
    intro v boolean_component_weight
    have hloc := ((factorization_eq L (W.baseChange L) p (P v) h_aeval_equality hp hp3
      (by convert h_add_order_eq_p_2 v (Finset.ne_of_mem_erase boolean_component_weight))).2 w').2 (by rw [h_valuation_le_one_2]; exact hneg)
    rw [h_valuation_le_one_2] at hloc
    rcases hloc with h | h
    · exact h
    · exfalso
      apply term_drinrm
      have hdvd : (p : ℤ) ∣ ((p : ℤ) - 1) * ((E : ℤ) * local_deficiency w (j_invariant_variant W)) :=
        ⟨-local_deficiency w' (division_polynomial_product (W.baseChange L) p (P v)), by linarith⟩
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (p : ℤ)) h1
        have := Int.eq_one_of_dvd_one (by positivity) h2
        omega
      · rcases hpr.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Int.natCast_dvd_natCast.mp h2) h_mul_ne_zero
        · exact h2
  have hle := Finset.sum_le_sum cubic_diophantine_bound_for_helper_fn
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hS : (0 : ℤ) < S.card := by
    have : Pi.single 0 1 ∈ S := by simp [h_s_def_3]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp_lower_bound
    linarith
  nlinarith [mul_neg_of_pos_of_neg hp1 hneg]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
