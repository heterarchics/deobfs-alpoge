module
public import Proofs.elliptic_torsion_specialization

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private noncomputable def affine_point_y_coord_valuation_height_bounds_5_3 {R : Type} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → R
  | .zero => 0
  | .some _ y _ => y

private lemma nonzero_point_is_some {F : Type} [Field F] {W : WeierstrassCurve.Affine F} (P : W.Point)
    (hP : P ≠ 0) : ∃ h : W.Nonsingular (P.xRep 0) (affine_point_y_coord_valuation_height_bounds_5_3 P), P = .some _ _ h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨h, rfl⟩

private lemma point_some_eq_of_coords_eq {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

section Transfer

variable {A K L : Type} [CommRing A] [Field K] [Field L] (τ : A →+* K) (σ : A →+* L)
  (W : WeierstrassCurve A)

private lemma equation_preserved_under_ring_map (hτ : Function.Injective τ) {x y : A}
    (h : (W.map τ).toAffine.Equation (τ x) (τ y)) : (W.map σ).toAffine.Equation (σ x) (σ y) :=
  ((map_equation (W := W.toAffine) (hf := hτ) x y).mp h).map σ

private lemma slope_preserved_under_ring_map (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    (h₁ : (W.map τ).toAffine.Equation (τ x₁) (τ y₁))
    (h₂ : (W.map τ).toAffine.Equation (τ x₂) (τ y₂))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂))) :
    ∃ ℓ : A, (W.map τ).toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) = τ ℓ ∧
      (W.map σ).toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ ℓ ∧
      ¬(σ x₁ = σ x₂ ∧ σ y₁ = (W.map σ).toAffine.negY (σ x₂) (σ y₂)) := by
  classical
  by_cases hx : τ x₁ = τ x₂
  · have hy : τ y₁ ≠ (W.map τ).toAffine.negY (τ x₂) (τ y₂) := fun hy => hxy ⟨hx, hy⟩
    have h_eval_pair : τ y₁ = τ y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    obtain rfl : x₁ = x₂ := hτ hx
    obtain rfl : y₁ = y₂ := hτ h_eval_pair
    have kernel_nonzero : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [map_sub, ← map_negY]
      exact sub_ne_zero.mpr hy
    obtain ⟨u, hu⟩ := hu₂ kernel_nonzero
    have hσ : σ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    refine ⟨(3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * ↑u⁻¹, ?_, ?_, ?_⟩
    · rw [slope_of_Y_ne rfl hy, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat τ]
    · have h_y_exists : σ y₁ ≠ (W.map σ).toAffine.negY (σ x₁) (σ y₁) := by
        rw [map_negY]
        exact fun h => hσ (by rw [map_sub, h, sub_self])
      rw [slope_of_Y_ne rfl h_y_exists, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat σ]
    · rintro ⟨-, h⟩
      exact hσ (by rw [map_sub, h, map_negY, sub_self])
  · have kernel_nonzero : τ (x₁ - x₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hx
    obtain ⟨u, hu⟩ := hu₁ kernel_nonzero
    have hσ : σ (x₁ - x₂) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    have h_val_ge_one : σ x₁ ≠ σ x₂ := fun h => hσ (by rw [map_sub, h, sub_self])
    refine ⟨(y₁ - y₂) * ↑u⁻¹, ?_, ?_, fun h => h_val_ge_one h.1⟩
    · rw [slope_of_X_ne hx, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]
    · rw [slope_of_X_ne h_val_ge_one, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]

private lemma point_addition_preserved_under_ring_map (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ x₃ y₃ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    {h₃ : (W.map τ).toAffine.Nonsingular (τ x₃) (τ y₃)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (h₃' : (W.map σ).toAffine.Nonsingular (σ x₃) (σ y₃))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = Point.some _ _ h₃' := by
  classical
  have hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂)) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy] at hsum
    exact Point.some_ne_zero h₃ hsum.symm
  obtain ⟨ℓ, h_deriv_exists, h_geodesic_deriv, hxy'⟩ := slope_preserved_under_ring_map τ σ W hτ h₁.1 h₂.1 hu₁ hu₂ hxy
  rw [Point.add_some hxy] at hsum
  rw [Point.add_some hxy']
  obtain ⟨hx₃, common_multiple⟩ := Point.some.inj hsum
  rw [h_deriv_exists, map_addX] at hx₃
  rw [h_deriv_exists, map_addY] at common_multiple
  have ex : x₃ = W.toAffine.addX x₁ x₂ ℓ := (hτ hx₃).symm
  have eval_mv_poly_map : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ := (hτ common_multiple).symm
  exact point_some_eq_of_coords_eq (by rw [h_geodesic_deriv, map_addX, ex]) (by rw [h_geodesic_deriv, map_addY, eval_mv_poly_map])

private lemma negation_preserved_under_ring_map (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = 0 := by
  classical
  have hxy : τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂) := by
    by_contra hxy
    rw [Point.add_some hxy] at hsum
    exact Point.some_ne_zero _ hsum
  obtain ⟨hx, hy⟩ := hxy
  rw [map_negY] at hy
  obtain rfl : x₁ = x₂ := hτ hx
  obtain rfl : y₁ = W.toAffine.negY x₁ y₂ := hτ hy
  exact Point.add_of_Y_eq rfl (by rw [map_negY])

private lemma torsion_point_transfer_under_ring_map (hτ : Function.Injective τ) (p : ℕ) (hp : p.Prime)
    (bounded_polynomial_systems : WeierstrassCurve K) (hW : W.map τ = bounded_polynomial_systems) (inductive_step_propagation : WeierstrassCurve L) (det_bound : W.map σ = inductive_step_propagation)
    (T : bounded_polynomial_systems.toAffine.Point) (add_order_eq_n : addOrderOf T = p) (x y : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p → ∃ h, k • T = Point.some (W' := bounded_polynomial_systems.toAffine) (τ (x k)) (τ (y k)) h)
    (hΔ : IsUnit W.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (x k - x 1) ≠ 0 → IsUnit (x k - x 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (y k - W.toAffine.negY (x k) (y k)) ≠ 0 →
      IsUnit (y k - W.toAffine.negY (x k) (y k))) :
    ∃ T' : inductive_step_propagation.toAffine.Point, addOrderOf T' = p ∧
      ∀ k, 0 < k → k < p → (k • T').xRep 0 = σ (x k) := by
  subst hW det_bound
  have delta_ne_zero_2 : (W.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map σ).ne_zero
  have hns : ∀ k, 0 < k → k < p → (W.map σ).toAffine.Nonsingular (σ (x k)) (σ (y k)) := by
    intro k hk hkp
    obtain ⟨h, -⟩ := hxy k hk hkp
    exact (equation_iff_nonsingular_of_Δ_ne_zero delta_ne_zero_2).mp (equation_preserved_under_ring_map τ σ W hτ h.1)
  have hp1 : 1 < p := hp.one_lt
  have hmul : ∀ k (hk : 0 < k) (hkp : k < p), k • Point.some _ _ (hns 1 one_pos hp1) =
      Point.some _ _ (hns k hk hkp) := by
    intro k hk hkp
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [succ_nsmul, ih hn (by omega)]
        obtain ⟨h₁, e₁⟩ := hxy n hn (by omega)
        obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
        obtain ⟨h₃, e₃⟩ := hxy (n + 1) hk hkp
        have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
          rw [← e₁, ← e₂, ← e₃, one_nsmul, succ_nsmul]
        exact point_addition_preserved_under_ring_map τ σ W hτ _ _ _ (hu₁ n hn (by omega)) (hu₂ n hn (by omega)) hsum
  refine ⟨Point.some _ _ (hns 1 one_pos hp1), ?_, fun k hk hkp => by rw [hmul k hk hkp]; rfl⟩
  have := Fact.mk hp
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero _)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  rw [succ_nsmul, hmul q hq (by omega)]
  obtain ⟨h₁, e₁⟩ := hxy q hq (by omega)
  obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
    rw [← e₁, ← e₂, one_nsmul, ← succ_nsmul, ← add_order_eq_n, addOrderOf_nsmul_eq_zero]
  exact negation_preserved_under_ring_map τ σ W hτ _ _ hsum

end Transfer

private noncomputable def twisted_weierstrass_curve {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : WeierstrassCurve R where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h
  a₆ := W.a₆ - W.b₂ * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h -
    7 * (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) * h

private lemma division_polynomial_commutes_with_map {R F : Type} [CommRing R] [Field F] (σ : R →+* F)
    (W : WeierstrassCurve R) (WF : WeierstrassCurve F) (hW : W.map σ = WF) (x : ℕ → R) (h : R)
    (hh : h * 2 = 1) (p : ℕ) (T : WF.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = σ (x k)) :
    weierstrass_curve_modified WF p T = (twisted_weierstrass_curve W x h p).map σ := by
  subst hW
  have h_total_coeff_2 : σ h = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat σ] using congrArg σ hh)
  have ht : weierstrass_sum_a4_correction (W.map σ) p T =
      σ (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) := by
    rw [weierstrass_sum_a4_correction, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_ofNat σ]
  have hw : weierstrass_sum_a6_correction (W.map σ) p T = σ (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) := by
    rw [weierstrass_sum_a6_correction, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_b₆, map_ofNat σ]
  ext <;> simp only [weierstrass_curve_modified, twisted_weierstrass_curve, ht, hw, h_total_coeff_2, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_b₂, map_sub, map_mul, map_ofNat σ] <;> ring

private lemma monomial_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : R)).map f = weierstrass_curve_j0_t j₀ (0 : S) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg,
    map_mul, map_ofNat]

private lemma curve_discriminant_nonzero_char_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> simp only [Δ, b₂, b₄, b₆, b₈] <;> norm_num

private lemma lift_torsion_to_complex_embedding {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (T : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point) (add_order_eq_n : addOrderOf T = p)
    (θ e : K) (he : e ≠ 0) :
    ∃ (A : Subalgebra ℚ K) (ρ : A →+* ℂ) (T' : (weierstrass_curve_j0_t j₀ (0 : ℂ)).toAffine.Point)
      (xA : ℕ → A) (ring_hom_eval eA : A), addOrderOf T' = p ∧ (ring_hom_eval : K) = θ ∧ (eA : K) = e ∧ ρ eA ≠ 0 ∧
      ∀ k, 0 < k → k < p → ((xA k : A) : K) = (k • T).xRep 0 ∧ (k • T').xRep 0 = ρ (xA k) := by
  have hΔ : (weierstrass_curve_j0_t j₀ (0 : K)).Δ ≠ 0 := curve_discriminant_nonzero_char_zero j₀
  set X : ℕ → K := fun k => (k • T).xRep 0 with hX
  set Y : ℕ → K := fun k => affine_point_y_coord_valuation_height_bounds_5_3 (k • T) with hY
  set S₀ : Set K := {θ, e, e⁻¹, (weierstrass_curve_j0_t j₀ (0 : K)).Δ⁻¹} with h_regulator_bound
  set S : Set K := S₀ ∪ X '' Set.Iio p ∪ Y '' Set.Iio p ∪ (fun k => (X k - X 1)⁻¹) '' Set.Iio p ∪
    (fun k => (Y k - (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹) '' Set.Iio p with hS
  have h_finite_2 : S.Finite :=
    ((((Set.toFinite S₀).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)
  set A := Algebra.adjoin ℚ S with hA
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite h_finite_2
  have m₀ : ∀ c ∈ S₀, c ∈ A := fun c hc => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc))))
  have extended_sum_with_sigma : ∀ k < p, X k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))))
  have def_height_bounds_and_constructions_5 : ∀ k < p, Y k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩)))
  have h_inv_in_adjoin : ∀ k < p, (X k - X 1)⁻¹ ∈ A := fun k hk => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))
  have inverse_in_ring : ∀ k < p, (Y k - (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ ∈ A := fun k hk =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨k, hk, rfl⟩)
  let τ : A →+* K := A.val.toRingHom
  have hτ : Function.Injective τ := Subtype.val_injective
  let galois_orbit_finiteness_3 : WeierstrassCurve A := weierstrass_curve_j0_t j₀ (0 : A)
  have h_complexity_bound : galois_orbit_finiteness_3.map τ = weierstrass_curve_j0_t j₀ (0 : K) := monomial_map_commutes τ j₀
  have h_galois_orbit_map : galois_orbit_finiteness_3.toAffine.map τ = (weierstrass_curve_j0_t j₀ (0 : K)).toAffine := h_complexity_bound
  let xA : ℕ → A := fun k => if h : k < p then ⟨X k, extended_sum_with_sigma k h⟩ else 0
  let y_coord : ℕ → A := fun k => if h : k < p then ⟨Y k, def_height_bounds_and_constructions_5 k h⟩ else 0
  have hxA : ∀ k < p, τ (xA k) = X k := fun k hk => by simp [xA, hk, τ]
  have hyA : ∀ k < p, τ (y_coord k) = Y k := fun k hk => by simp [y_coord, hk, τ]
  have hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := (weierstrass_curve_j0_t j₀ (0 : K)).toAffine) (τ (xA k)) (τ (y_coord k)) h := by
    intro k hk hkp
    have kernel_nonzero : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [add_order_eq_n]; exact hkp)
    obtain ⟨h, e⟩ := nonzero_point_is_some _ kernel_nonzero
    rw [hxA k hkp, hyA k hkp]
    exact ⟨h, e⟩
  have hp1 : 1 < p := hp.one_lt
  have hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1) := by
    intro k _ hkp kernel_nonzero
    rw [map_sub, hxA k hkp, hxA 1 hp1] at kernel_nonzero
    refine IsUnit.of_mul_eq_one ⟨_, h_inv_in_adjoin k hkp⟩ (Subtype.ext ?_)
    change τ (xA k - xA 1) * (X k - X 1)⁻¹ = 1
    rw [map_sub, hxA k hkp, hxA 1 hp1]
    exact mul_inv_cancel₀ kernel_nonzero
  have hu₂ : ∀ k, 0 < k → k < p → τ (y_coord k - galois_orbit_finiteness_3.toAffine.negY (xA k) (y_coord k)) ≠ 0 →
      IsUnit (y_coord k - galois_orbit_finiteness_3.toAffine.negY (xA k) (y_coord k)) := by
    intro k _ hkp kernel_nonzero
    rw [map_sub, ← map_negY, h_galois_orbit_map, hxA k hkp, hyA k hkp] at kernel_nonzero
    refine IsUnit.of_mul_eq_one ⟨_, inverse_in_ring k hkp⟩ (Subtype.ext ?_)
    change τ (y_coord k - galois_orbit_finiteness_3.toAffine.negY (xA k) (y_coord k)) *
      (Y k - (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ = 1
    rw [map_sub, ← map_negY, h_galois_orbit_map, hxA k hkp, hyA k hkp]
    exact mul_inv_cancel₀ kernel_nonzero
  have delta_le_a : IsUnit galois_orbit_finiteness_3.Δ := by
    refine IsUnit.of_mul_eq_one ⟨(weierstrass_curve_j0_t j₀ (0 : K)).Δ⁻¹, m₀ _ (by simp [h_regulator_bound])⟩ (Subtype.ext ?_)
    change τ galois_orbit_finiteness_3.Δ * (weierstrass_curve_j0_t j₀ (0 : K)).Δ⁻¹ = 1
    rw [← map_Δ, h_complexity_bound]
    exact mul_inv_cancel₀ hΔ
  let eA : A := ⟨e, m₀ _ (by simp [h_regulator_bound])⟩
  have h_result_6 : IsUnit eA := by
    refine IsUnit.of_mul_eq_one ⟨e⁻¹, m₀ _ (by simp [h_regulator_bound])⟩ (Subtype.ext ?_)
    change e * e⁻¹ = 1
    exact mul_inv_cancel₀ he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℚ (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) (Ideal.Quotient.mkₐ_surjective ℚ M)
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  have : NumberField (A ⧸ M) := NumberField.of_module_finite ℚ (A ⧸ M)
  let ρ : A →+* ℂ := (Classical.arbitrary ((A ⧸ M) →+* ℂ)).comp (Ideal.Quotient.mk M)
  obtain ⟨T', hT', h_torsion_transfer⟩ := torsion_point_transfer_under_ring_map τ ρ galois_orbit_finiteness_3 hτ p hp _ h_complexity_bound
    (weierstrass_curve_j0_t j₀ (0 : ℂ)) (monomial_map_commutes ρ j₀) T add_order_eq_n xA y_coord hxy delta_le_a hu₁ hu₂
  exact ⟨A, ρ, T', xA, ⟨θ, m₀ _ (by simp [h_regulator_bound])⟩, eA, hT', rfl, rfl, (h_result_6.map ρ).ne_zero,
    fun k hk hkp => ⟨hxA k hkp, h_torsion_transfer k hk hkp⟩⟩

private lemma prime_not_divides_multiple {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem c4_c6_vanishing_for_torsion_reduction
    (hC : ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T₀ : (weierstrass_curve_j0_t j₀ (0 : ℂ)).toAffine.Point),
      p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T₀ = p →
      (l • T₀).xRep 0 = j0_scaled_x j₀ θ (T₀.xRep 0) →
      ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
          (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)) :
    elliptic_curve_torsion_point_specialization := by
  intro K _ _ p j₀ a b l θ T₀ hp p_ge_five h_intro_b add_order_eq_n h_rotation_invariant
  have hl : ¬ p ∣ l := by
    rcases h_intro_b with ⟨⟨-, -, -, hdvd⟩ | ⟨-, -, -, hdvd⟩, -⟩
    · exact prime_not_divides_multiple hp l (by rw [← sq]; exact hdvd)
    · exact prime_not_divides_multiple hp (l + 1) (by convert hdvd using 1; ring)
  set r := l % p with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hl (Nat.dvd_of_mod_eq_zero h)
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hlr : ∀ {G : Type} [AddCommGroup G] (P : G), addOrderOf P = p → l • P = r • P := by
    intro G _ P hP
    rw [hr, ← hP, mod_addOrderOf_nsmul]
  have key : ∀ (E : ∀ (F : Type) [CommRing F], F → F → F → F),
      (∀ (F G : Type) [CommRing F] [CommRing G] (f : F →+* G) (u v w : F),
        f (E F u v w) = E G (f u) (f v) (f w)) →
      (∀ (n_dim : ℂ) (T' : (weierstrass_curve_j0_t j₀ (0 : ℂ)).toAffine.Point), reduction_condition_p_j0 p j₀ a b l n_dim →
        addOrderOf T' = p → (l • T').xRep 0 = j0_scaled_x j₀ n_dim (T'.xRep 0) →
        E ℂ n_dim (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : ℂ)) p T').c₄
          (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : ℂ)) p T').c₆ = 0) →
      E K θ (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₄
        (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₆ = 0 := by
    intro E hE hz
    by_contra kernel_nonzero
    obtain ⟨A, ρ, T', xA, ring_hom_eval, eA, hT', theta_le_ssup, h_result_6, h_factorization_4, hx⟩ :=
      lift_torsion_to_complex_embedding j₀ p hp T₀ add_order_eq_n θ _ kernel_nonzero
    let τ : A →+* K := A.val.toRingHom
    have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    set V := twisted_weierstrass_curve (weierstrass_curve_j0_t j₀ (0 : A)) xA (algebraMap ℚ A 2⁻¹) p with hV
    have hVK : weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀ = V.map τ :=
      division_polynomial_commutes_with_map τ _ _ (monomial_map_commutes τ j₀) xA _ hh p T₀ fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).1.symm
    have h_module : weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : ℂ)) p T' = V.map ρ :=
      division_polynomial_commutes_with_map ρ _ _ (monomial_map_commutes ρ j₀) xA _ hh p T' fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).2
    have heq : eA = E A ring_hom_eval V.c₄ V.c₆ := by
      apply Subtype.val_injective
      change (eA : K) = τ (E A ring_hom_eval V.c₄ V.c₆)
      rw [h_result_6, hE A K τ, ← map_c₄, ← map_c₆, ← hVK, show τ ring_hom_eval = θ from theta_le_ssup]
    apply h_factorization_4
    rw [heq, hE A ℂ ρ, ← map_c₄, ← map_c₆, ← h_module]
    have hx1 := hx 1 one_pos hp.one_lt
    have hxr := hx r hr0 hrp
    have x_rep_zero : ((xA r : A) : K) = j0_scaled_x j₀ θ ((xA 1 : A) : K) := by
      rw [hxr.1, hx1.1, one_nsmul, ← h_rotation_invariant, hlr T₀ add_order_eq_n]
    apply hz
    · rcases h_intro_b with ⟨⟨hj, hθ, h1, h2⟩ | ⟨hj, hθ, h1, h2⟩, h3⟩
      · have square_add_one_eq_zero : ring_hom_eval ^ 2 + 1 = 0 := Subtype.val_injective (by
          change (ring_hom_eval : K) ^ 2 + 1 = 0
          rw [theta_le_ssup, hθ])
        refine ⟨Or.inl ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ square_add_one_eq_zero
      · have square_add_one_eq_zero : ring_hom_eval ^ 2 + ring_hom_eval + 1 = 0 := Subtype.val_injective (by
          change (ring_hom_eval : K) ^ 2 + (ring_hom_eval : K) + 1 = 0
          rw [theta_le_ssup, hθ])
        refine ⟨Or.inr ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ square_add_one_eq_zero
    · exact hT'
    · have h_coeff_eq_4 : T'.xRep 0 = ρ (xA 1) := by simpa using hx1.2
      simp only [hlr T' hT', hxr.2, h_coeff_eq_4]
      unfold j0_scaled_x at x_rep_zero ⊢
      split_ifs at x_rep_zero ⊢ with hj
      · have : xA r = -xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = -((xA 1 :    A) : K)
          exact x_rep_zero)
        rw [this, map_neg]
      · have : xA r = ring_hom_eval * xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = (ring_hom_eval : K) * ((xA 1 : A) : K)
          rw [theta_le_ssup]
          exact x_rep_zero)
        rw [this, map_mul]
  rcases h_intro_b with ⟨⟨rfl, hθ, -, -⟩ | ⟨rfl, hθ, -, -⟩, -⟩
  · have nonzero_weight_existence_main_implication_chains_2 := key (fun F _ _ _ w => w) (fun _ _ _ _ _ _ _ _ => rfl) fun n_dim T' hypothesis_h_2 hT' x_rep_zero => by
      obtain ⟨θ', h⟩ := hC p 1728 a b l n_dim T' hp p_ge_five hypothesis_h_2 hT' x_rep_zero
      rcases h with ⟨-, -, -, reduction_coordinate_height_dichotomy⟩ | ⟨h0, -⟩
      · exact reduction_coordinate_height_dichotomy
      · norm_num at h0
    have bounded_rational_projection_from_linear_map := key (fun F _ u v _ => (v - ((a : F) + (b : F) * u) ^ 4 * 1296) *
        (v - ((a : F) - (b : F) * u) ^ 4 * 1296))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat]) fun n_dim T' hypothesis_h_2 hT' x_rep_zero => by
        obtain ⟨θ', h⟩ := hC p 1728 a b l n_dim T' hp p_ge_five hypothesis_h_2 hT' x_rep_zero
        have h_continuous_theta : n_dim ^ 2 + 1 = 0 := by
          rcases hypothesis_h_2 with ⟨⟨-, h, -⟩ | ⟨h0, -⟩, -⟩
          · exact h
          · norm_num at h0
        rcases h with ⟨-, h_theta_3, h4, -⟩ | ⟨h0, -⟩
        · have hm : (θ' - n_dim) * (θ' + n_dim) = 0 := by linear_combination h_theta_3 - h_continuous_theta
          rcases mul_eq_zero.mp hm with h | h
          · rw [h4, show θ' = n_dim by linear_combination    h]
            ring
          · rw [h4, show θ' = -n_dim by linear_combination   h]
            ring
        · norm_num at h0
    rcases mul_eq_zero.mp bounded_rational_projection_from_linear_map with h | h
    · exact ⟨θ, Or.inl ⟨rfl, hθ, by linear_combination h, nonzero_weight_existence_main_implication_chains_2⟩⟩
    · exact ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, by linear_combination h, nonzero_weight_existence_main_implication_chains_2⟩⟩
  · have bounded_rational_projection_from_linear_map := key (fun F _ _ v _ => v) (fun _ _ _ _ _ _ _ _ => rfl) fun n_dim T' hypothesis_h_2 hT' x_rep_zero => by
      obtain ⟨θ', h⟩ := hC p 0 a b l n_dim T' hp p_ge_five hypothesis_h_2 hT' x_rep_zero
      rcases h with ⟨h0, -⟩ | ⟨-, -, h4, -⟩
      · norm_num at h0
      · exact h4
    have nonzero_weight_existence_main_implication_chains_2 := key (fun F _ u _ w => (w - ((a : F) + (b : F) * u) ^ 6 * 46656) *
        (w - ((a : F) + (b : F) * (-1 - u)) ^ 6 * 46656))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat, map_neg, map_one]) fun n_dim T' hypothesis_h_2 hT' x_rep_zero => by
        obtain ⟨θ', h⟩ := hC p 0 a b l n_dim T' hp p_ge_five hypothesis_h_2 hT' x_rep_zero
        have h_continuous_theta : n_dim ^ 2 + n_dim + 1 = 0 := by
          rcases hypothesis_h_2 with ⟨⟨h0, -⟩ | ⟨-, h, -⟩, -⟩
          · norm_num at h0
          · exact h
        rcases h with ⟨h0, -⟩ | ⟨-, h_theta_3, -, reduction_coordinate_height_dichotomy⟩
        · norm_num at h0
        · have hm : (θ' - n_dim) * (θ' + n_dim + 1) = 0 := by linear_combination h_theta_3 - h_continuous_theta
          rcases mul_eq_zero.mp hm with h | h
          · rw [reduction_coordinate_height_dichotomy, show θ' = n_dim by linear_combination h]
            ring
          · rw [reduction_coordinate_height_dichotomy, show θ' = -1 - n_dim by linear_combination h]
            ring
    rcases mul_eq_zero.mp nonzero_weight_existence_main_implication_chains_2 with h | h
    · exact ⟨θ, Or.inr ⟨rfl, hθ, bounded_rational_projection_from_linear_map, by linear_combination h⟩⟩
    · exact ⟨-1 - θ, Or.inr ⟨rfl, by linear_combination hθ, bounded_rational_projection_from_linear_map, by linear_combination h⟩⟩

end valuation_height_bounds_4
