module
public import Proofs.analytic_torsion_convergence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve
open scoped Classical

section Maps

variable {K L : Type} [Field K] [Field L]

private noncomputable def power_series_polynomial_to_rational_function (f : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem laurent_series_map_coeff (f : K →+* L) (x : LaurentSeries K) (n : ℤ) :
    (power_series_polynomial_to_rational_function f x).coeff n = f (x.coeff n) := rfl

private theorem laurent_series_map_injective (f : K →+* L) : Function.Injective (power_series_polynomial_to_rational_function f) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : LaurentSeries L ↦ z.coeff n) h
  simp only [laurent_series_map_coeff] at h'
  exact f.injective h'

private theorem hahn_map_of_power_series (f : K →+* L) (x : K⟦X⟧) :
    power_series_polynomial_to_rational_function f (HahnSeries.ofPowerSeries ℤ K x) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [laurent_series_map_coeff]
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]

private theorem hahn_map_single_one (f : K →+* L) :
    power_series_polynomial_to_rational_function f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [laurent_series_map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem hahn_map_aeval_commutes (f : K →+* L) (s : LaurentSeries K) (P : Polynomial K) :
    power_series_polynomial_to_rational_function f (Polynomial.aeval s P) = Polynomial.aeval (power_series_polynomial_to_rational_function f s) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply',
    hahn_map_of_power_series]
  congr 1
  simp

private theorem monomial_map_commutes {A B : Type} [CommRing A] [CommRing B] (F : A →+* B) (j₀ : ℤ)
    (t : A) : (weierstrass_curve_j0_t j₀ t).map F = weierstrass_curve_j0_t j₀ (F t) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;>
    simp only [neg_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_mul, neg_inj] <;>
    rw [map_ofNat]

private theorem valuation_map_commutes (f : K →+* L) (j₀ : ℤ) :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).map (power_series_polynomial_to_rational_function f) = weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 L j₀ := by
  change (weierstrass_curve_j0_t j₀ _).map _ = weierstrass_curve_j0_t j₀ _
  rw [monomial_map_commutes, hahn_map_single_one]

private theorem derivative_commutes_with_map_valuation_height_bounds_5_3 (f : K →+* L) (ψ : K⟦X⟧) :
    derivative (PowerSeries.map f ψ) = PowerSeries.map f (derivative ψ) := by
  ext n
  simp [coeff_derivative, PowerSeries.coeff_map]

end Maps

section Points

variable {A B : Type} [Field A] [Field B]

private noncomputable def place_at_index (F : A →+* B) (W : WeierstrassCurve A) :
    W.toAffine.Point →+ (W.map F).toAffine.Point :=
  letI : Algebra A B := F.toAlgebra
  Affine.Point.map (W' := W) (S := A) (Algebra.ofId A B)

private theorem weierstrass_point_map_some (F : A →+* B) (W : WeierstrassCurve A) {x y : A}
    (h : W.toAffine.Nonsingular x y) (h' : (W.map F).toAffine.Nonsingular (F x) (F y)) :
    place_at_index F W (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := rfl

private theorem weierstrass_point_map_injective (F : A →+* B) (W : WeierstrassCurve A) :
    Function.Injective (place_at_index F W) := by
  let _ : Algebra A B := F.toAlgebra
  exact Affine.Point.map_injective (W' := W) (S := A) (Algebra.ofId A B)

private theorem variable_change_x_coord (F : A →+* B) (W : WeierstrassCurve A) (P : W.toAffine.Point)
    (i : Fin 2) : (place_at_index F W P).xRep i = F (P.xRep i) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (place_at_index F W 0).xRep i = F ((0 : W.toAffine.Point).xRep i)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases i <;> simp
  · rw [weierstrass_point_map_some F W h ((Affine.map_nonsingular _ F.injective x y).mpr h),
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    fin_cases i <;> simp

private noncomputable def weierstrass_point_map_of_eq (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst hW
  exact place_at_index F W

private theorem weierstrass_point_map_of_eq_some (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') {x y : A} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (F x) (F y)) :
    weierstrass_point_map_of_eq F hW (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := by
  subst hW
  rfl

private theorem weierstrass_point_map_of_eq_injective (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : Function.Injective (weierstrass_point_map_of_eq F hW) := by
  subst hW
  exact weierstrass_point_map_injective F W

private theorem weierstrass_point_map_of_eq_xrep (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (P : W.toAffine.Point) (i : Fin 2) :
    (weierstrass_point_map_of_eq F hW P).xRep i = F (P.xRep i) := by
  subst hW
  exact variable_change_x_coord F W P i

private theorem weierstrass_coeff_map_eq (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') : F (j_invariant_variant W) = j_invariant_variant W' := by
  subst hW
  simp only [j_invariant_variant, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

private theorem weierstrass_x_coeff_map_eq (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (p : ℕ) (P : W.toAffine.Point) :
    F (modified_c4_invariant W p P) = modified_c4_invariant W' p (weierstrass_point_map_of_eq F hW P) := by
  subst hW
  have hk : ∀ k : ℕ, k • weierstrass_point_map_of_eq F rfl P = weierstrass_point_map_of_eq F rfl (k • P) :=
    fun k ↦ (map_nsmul _ k P).symm
  simp only [modified_c4_invariant, division_polynomial_product, weierstrass_cubic_polynomial, hk, weierstrass_point_map_of_eq_xrep, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_Δ, map_div₀, map_mul, map_pow, map_sum, map_prod, map_add, map_ofNat]

end Points

section Transfer

variable {K L : Type} [Field K] [Field L]

private theorem predicate_ring_hom_equiv (f : K →+* L) (p : ℕ) (j₀ a b l : ℤ) (θ : K) :
    reduction_condition_p_j0 p j₀ a b l (f θ) ↔ reduction_condition_p_j0 p j₀ a b l θ := by
  have h₁ : f θ ^ 2 + 1 = f (θ ^ 2 + 1) := by simp
  have h₂ : f θ ^ 2 + f θ + 1 = f (θ ^ 2 + θ + 1) := by simp
  simp only [reduction_condition_p_j0, h₁, h₂, map_eq_zero_iff f f.injective]

private theorem commutes_with_ring_hom_valuation_height_bounds_5 (f : K →+* L) (j₀ : ℤ) (θ x : K) :
    j0_scaled_x j₀ (f θ) (f x) = f (j0_scaled_x j₀ θ x) := by
  unfold j0_scaled_x
  split_ifs <;> simp

private def schwarzian_derivatives_relation {R : Type} [CommRing R] (φ x y : R⟦X⟧) : Prop :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
    derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem ring_hom_equiv_valuation_height_bounds_5_2 (f : K →+* L) (φ x y : K⟦X⟧) :
    schwarzian_derivatives_relation (PowerSeries.map f φ) (PowerSeries.map f x) (PowerSeries.map f y) ↔
      schwarzian_derivatives_relation φ x y := by
  refine Iff.trans ?_ (PowerSeries.map_injective f f.injective).eq_iff
  simp only [schwarzian_derivatives_relation, map_mul, map_sub, map_add, map_pow, map_ofNat, derivative_commutes_with_map_valuation_height_bounds_5_3]

private theorem ring_hom_equiv_valuation_height_bounds_5_3 (f : K →+* L) (j u : K) (φ : K⟦X⟧) :
    modular_equation_condition (f j) (f u) (PowerSeries.map f φ) ↔ modular_equation_condition j u φ := by
  have hx : PowerSeries.map f (C j + X) = C (f j) + X := by simp
  have hy : PowerSeries.map f (C j + φ) = C (f j) + PowerSeries.map f φ := by simp
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply] at h₀
      exact (map_eq_zero_iff f f.injective).mp h₀
    · rw [PowerSeries.coeff_map] at h₁
      exact f.injective h₁
    · rintro x y rfl rfl
      exact (ring_hom_equiv_valuation_height_bounds_5_2 f φ _ _).mp (h₂ _ _ hx hy)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
    · rw [PowerSeries.coeff_map, h₁]
    · rintro x y rfl rfl
      have h := (ring_hom_equiv_valuation_height_bounds_5_2 f φ (C j + X) (C j + φ)).mpr (h₂ _ _ rfl rfl)
      rwa [hx, hy] at h

private noncomputable abbrev affine_point_transfer_hom (f : K →+* L) (j₀ : ℤ) :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point →+ (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 L j₀).toAffine.Point :=
  weierstrass_point_map_of_eq (power_series_polynomial_to_rational_function f) (valuation_map_commutes f j₀)

private theorem point_scalar_compat_ring_hom (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (φ : K⟦X⟧) (μ : ℕ) :
    power_series_polynomial_to_rational_function f (modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T - j₀ -
        Polynomial.aeval (j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) - j₀) (trunc μ φ)) =
      modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 L j₀) p (affine_point_transfer_hom f j₀ T) - j₀ -
        Polynomial.aeval (j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 L j₀) - j₀) (trunc μ (PowerSeries.map f φ)) := by
  rw [map_sub, map_sub, map_intCast, weierstrass_x_coeff_map_eq, hahn_map_aeval_commutes, map_sub, map_intCast,
    weierstrass_coeff_map_eq (power_series_polynomial_to_rational_function f) (valuation_map_commutes f j₀), trunc_map]

private theorem hahn_series_uniformizer_compat (f : K →+* L) (j₀ : ℤ) (g : K⟦X⟧) (μ : ℕ) :
    power_series_polynomial_to_rational_function f ((j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g) =
      (j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 L j₀) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f g) := by
  rw [map_mul, map_pow, map_sub, map_intCast, weierstrass_coeff_map_eq (power_series_polynomial_to_rational_function f) (valuation_map_commutes f j₀),
    hahn_map_of_power_series]

private theorem preserved_under_ring_hom_valuation_height_bounds_5_4 (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (φ : K⟦X⟧) (h : formal_tangent_vector_condition p j₀ T φ) :
    formal_tangent_vector_condition p j₀ (affine_point_transfer_hom f j₀ T) (PowerSeries.map f φ) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · obtain ⟨g, hg⟩ := h.2 μ
    exact ⟨PowerSeries.map f g, by rw [← point_scalar_compat_ring_hom, ← hahn_series_uniformizer_compat, hg]⟩

private theorem xRep_scalar_commutes_ring_hom (f : K →+* L) (j₀ : ℤ)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (k : ℕ) :
    (k • affine_point_transfer_hom f j₀ T).xRep 0 = power_series_polynomial_to_rational_function f ((k • T).xRep 0) := by
  rw [← map_nsmul, weierstrass_point_map_of_eq_xrep]

end Transfer


section Descent

variable {K L : Type} [Field K] [Field L]

private theorem constant_coeff_commutes_map (f : K →+* L) (z : K⟦X⟧) :
    constantCoeff (PowerSeries.map f z) = f (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem laurent_series_coeff_in_subfield_lift (K₀ : Subfield K) (x : LaurentSeries K)
    (hx : ∀ n, x.coeff n ∈ K₀) : ∃ z : LaurentSeries K₀, power_series_polynomial_to_rational_function K₀.subtype z = x :=
  ⟨{ coeff := fun n ↦ ⟨x.coeff n, hx n⟩
     isPWO_support' := x.isPWO_support.mono fun _ hn h ↦ hn (Subtype.ext h) }, by ext; rfl⟩

private theorem power_series_coeff_in_subfield_lift (K₀ : Subfield K) (x : K⟦X⟧) (hx : ∀ n, coeff n x ∈ K₀) :
    ∃ z : K₀⟦X⟧, PowerSeries.map K₀.subtype z = x :=
  ⟨PowerSeries.mk fun n ↦ ⟨coeff n x, hx n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

end Descent

theorem main_implication_chain_holds_valuation_height_bounds_5_4 : main_implication_chain_valuation_height_bounds_5_10 := by
  intro h_next_component hC K _ _ p j₀ a b l θ T x₁ x_power_series φ hp p_ge_five h_intro_b hT hx₁ h_bound_22 hc commutator_in_r
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd (hT.symm.trans addOrderOf_zero) hp.ne_one
  choose g hg using commutator_in_r.2
  obtain ⟨K₀, hθ, hx, hy, h_subfield, h_subfield_prop, h_max_ideal_prop, hgm, hK₀⟩ : ∃ K₀ : Subfield K, θ ∈ K₀ ∧
      (∀ n, x.coeff n ∈ K₀) ∧ (∀ n, y.coeff n ∈ K₀) ∧ (∀ n, coeff n x₁ ∈ K₀) ∧
      (∀ n, coeff n x_power_series ∈ K₀) ∧ (∀ n, coeff n φ ∈ K₀) ∧ (∀ μ n, coeff n (g μ) ∈ K₀) ∧
      Countable K₀ := by
    let S : Set K := insert θ (Set.range x.coeff ∪ Set.range y.coeff ∪ Set.range (coeff · x₁) ∪
      Set.range (coeff · x_power_series) ∪ Set.range (coeff · φ) ∪
      Set.range fun q : ℕ × ℕ ↦ coeff q.2 (g q.1))
    have hS : S.Countable :=
      ((((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).insert θ
    refine ⟨Subfield.closure S, Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]),
      fun μ n ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨(μ, n), rfl⟩)), ?_⟩
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl)
  have : CharZero K₀ := K₀.subtype.charZero
  obtain ⟨e⟩ := h_next_component K₀
  obtain ⟨lattice_height_bound, rfl⟩ : ∃ lattice_height_bound : K₀, K₀.subtype lattice_height_bound = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨x₀, rfl⟩ := laurent_series_coeff_in_subfield_lift K₀ x hx
  obtain ⟨y₀, rfl⟩ := laurent_series_coeff_in_subfield_lift K₀ y hy
  obtain ⟨coeff_in_subfield, rfl⟩ := power_series_coeff_in_subfield_lift K₀ x₁ h_subfield
  obtain ⟨h_coeff_in_subfield, rfl⟩ := power_series_coeff_in_subfield_lift K₀ x_power_series h_subfield_prop
  obtain ⟨φ₀, rfl⟩ := power_series_coeff_in_subfield_lift K₀ φ h_max_ideal_prop
  choose g₀ hg₀ using fun μ ↦ power_series_coeff_in_subfield_lift K₀ (g μ) (hgm μ)
  have h₀ : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K₀ j₀).toAffine.Nonsingular x₀ y₀ := by
    refine (Affine.map_nonsingular _ (laurent_series_map_injective K₀.subtype) x₀ y₀).mp ?_
    have hxy' := hxy
    rw [← valuation_map_commutes K₀.subtype j₀] at hxy'
    exact hxy'
  set T₀ : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K₀ j₀).toAffine.Point := Affine.Point.some x₀ y₀ h₀
  have h_indep_family : affine_point_transfer_hom K₀.subtype j₀ T₀ = Affine.Point.some _ _ hxy :=
    weierstrass_point_map_of_eq_some _ _ h₀ hxy
  rw [← h_indep_family] at hT hx₁ h_bound_22 hg
  have hT₀ : addOrderOf T₀ = p :=
    (addOrderOf_injective _ (weierstrass_point_map_of_eq_injective _ _) T₀).symm.trans hT
  have h_x_rep_eq : T₀.xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ coeff_in_subfield := laurent_series_map_injective K₀.subtype
    (by rw [hahn_map_of_power_series, ← hx₁, weierstrass_point_map_of_eq_xrep])
  have h_xrep_eq : (l • T₀).xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ h_coeff_in_subfield :=
    laurent_series_map_injective K₀.subtype (by rw [hahn_map_of_power_series, ← h_bound_22, xRep_scalar_commutes_ring_hom])
  have hc₀ : constantCoeff h_coeff_in_subfield = j0_scaled_x j₀ lattice_height_bound (constantCoeff coeff_in_subfield) := by
    apply K₀.subtype.injective
    rw [← commutes_with_ring_hom_valuation_height_bounds_5, ← constant_coeff_commutes_map, ← constant_coeff_commutes_map]
    exact hc
  have reduction_cond : reduction_condition_p_j0 p j₀ a b l lattice_height_bound := (predicate_ring_hom_equiv K₀.subtype p j₀ a b l lattice_height_bound).mp h_intro_b
  have tangent_vector_cond : formal_tangent_vector_condition p j₀ T₀ φ₀ := by
    refine ⟨K₀.subtype.injective ?_, fun μ ↦ ⟨g₀ μ, laurent_series_map_injective K₀.subtype ?_⟩⟩
    · rw [map_zero, ← constant_coeff_commutes_map]
      exact commutator_in_r.1
    · rw [point_scalar_compat_ring_hom, hahn_series_uniformizer_compat, hg₀]
      exact hg μ
  have h_min_bound_2 := hC p j₀ a b l (e lattice_height_bound) (affine_point_transfer_hom e j₀ T₀) (PowerSeries.map e coeff_in_subfield)
    (PowerSeries.map e h_coeff_in_subfield) (PowerSeries.map e φ₀) hp p_ge_five
    ((predicate_ring_hom_equiv e p j₀ a b l lattice_height_bound).mpr reduction_cond)
    ((addOrderOf_injective _ (weierstrass_point_map_of_eq_injective _ _) T₀).trans hT₀)
    (by rw [weierstrass_point_map_of_eq_xrep, h_x_rep_eq, hahn_map_of_power_series])
    (by rw [xRep_scalar_commutes_ring_hom, h_xrep_eq, hahn_map_of_power_series])
    (by rw [constant_coeff_commutes_map, constant_coeff_commutes_map, hc₀, commutes_with_ring_hom_valuation_height_bounds_5])
    (preserved_under_ring_hom_valuation_height_bounds_5_4 e p j₀ T₀ φ₀ tangent_vector_cond)
  rw [PowerSeries.coeff_map, ← map_intCast e j₀] at h_min_bound_2
  rw [PowerSeries.coeff_map, ← map_intCast K₀.subtype j₀]
  exact (ring_hom_equiv_valuation_height_bounds_5_3 K₀.subtype _ _ _).mpr ((ring_hom_equiv_valuation_height_bounds_5_3 e _ _ _).mp h_min_bound_2)

end valuation_height_bounds_4
