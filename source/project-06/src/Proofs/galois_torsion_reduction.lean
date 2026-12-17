module
public import Proofs.weierstrass_isogeny_lattice
public import Proofs.period_pair_torsion_points

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section interval_difference_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {W : WeierstrassCurve F}

private noncomputable def point_minpoly_product : W.toAffine.Point → Polynomial K
  | .zero => 1
  | .some x y _ => minpoly K x * minpoly K y

private lemma point_minpoly_product_nonzero (hint : ∀ z : F, IsIntegral K z) (P : W.toAffine.Point) :
    point_minpoly_product (K := K) P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y _ => exact mul_ne_zero (minpoly.ne_zero (hint x)) (minpoly.ne_zero (hint y))

end interval_difference_bound

theorem galois_extension_torsion_reduction (hU : existence_of_period_pair_valuation_height_bounds_5_2) (g_norm_bound : weierstrass_parametrization_surjective) (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (K : Type) [Field K] [NumberField K] (W : Fin 2 → WeierstrassCurve K)
    (hW : ∀ i, (W i).Δ ≠ 0) (σ₀ : K →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ), ι.comp (algebraMap K L) = σ₀ ∧
      (∃ ζ : L, ι ζ = std_add_char_zmod p) ∧
      ∀ i (x y : ℂ) (h : ((W i).map σ₀).toAffine.Nonsingular x y),
        p • WeierstrassCurve.Affine.Point.some x y h = 0 → x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  classical
  choose e he _ using fun i => h_equivariant_perm K (W i) p (hW i) hp
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp0⟩
  obtain ⟨h_q, h_18⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) p
  have hint : ∀ z : AlgebraicClosure K, IsIntegral K z := fun z => Algebra.IsIntegral.isIntegral z
  let f : Polynomial K := minpoly K h_q * ∏ i, ∏ v, point_minpoly_product (K := K) (e i v)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := mul_ne_zero (minpoly.ne_zero (hint _)) (Finset.prod_ne_zero_iff.mpr
    fun i _ => Finset.prod_ne_zero_iff.mpr fun v _ => point_minpoly_product_nonzero hint _)
  have hypothesis_name : ∀ i v, point_minpoly_product (K := K) (e i v) ∣ f := fun i v =>
    dvd_mul_of_dvd_right ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ v, point_minpoly_product (K := K) (e i v)) (Finset.mem_univ i))) _
  let L := IntermediateField.adjoin K (f.rootSet (AlgebraicClosure K))
  have hL : ∀ z, minpoly K z ∣ f → z ∈ L := fun z hz => IntermediateField.subset_adjoin K _
    (Polynomial.mem_rootSet.mpr ⟨rational_in_zmultiples_implies_zero, Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hz
      (minpoly.aeval K z)⟩)
  have hsplit : Polynomial.IsSplittingField K L f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L f
  have : Normal K L := Normal.of_isSplittingField f
  have : IsGalois K L := IsGalois.mk
  have : NumberField L := NumberField.of_module_finite K L
  let : Algebra K ℂ := σ₀.toAlgebra
  let ι₁ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let ι : L →+* ℂ := (ι₁.comp L.val).toRingHom
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι,
    ?_, ?_, ?_⟩
  · ext a
    exact ι₁.commutes a
  · have hξ : IsPrimitiveRoot (ι₁ h_q) p := h_18.map_of_injective ι₁.toRingHom.injective
    have hr : std_add_char_zmod p ^ p = 1 := by
      rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨k, -, hk⟩ := hξ.eq_pow_of_pow_eq_one hr
    exact ⟨⟨h_q, hL h_q (dvd_mul_right _ _)⟩ ^ k, by rw [map_pow]; exact hk⟩
  · intro i x y h hP
    have hΔ : ((W i).map σ₀).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero σ₀).mpr (hW i)
    obtain ⟨Λ, e', -, -, -, h_torsion_inj, -⟩ := p_torsion_injection_weierstrass hU g_norm_bound _ hΔ p
    let g : (Fin 2 → ZMod p) → ((W i).map σ₀).toAffine.Point :=
      fun v => WeierstrassCurve.Affine.Point.map (W' := W i) ι₁ (e i v)
    have hg : ∀ v, p • g v = 0 := fun v => by
      have boolean_component_weight : p • v = 0 := by
        ext j
        simp
      have key : p • e i v = 0 := by rw [← map_nsmul, boolean_component_weight, map_zero]
      have is_unit_preserved_under_ring_map := congrArg (WeierstrassCurve.Affine.Point.map (W' := W i) ι₁) key
      rw [map_nsmul, map_zero] at is_unit_preserved_under_ring_map
      exact is_unit_preserved_under_ring_map
    choose φ hφ using fun v => AddMonoidHom.mem_range.mp (h_torsion_inj (g v) (hg v))
    have h_integral_inj_hom : Function.Injective φ := fun v v' boolean_component_weight =>
      (he i).1 (WeierstrassCurve.Affine.Point.map_injective (W' := W i) ι₁
        (show g v = g v' by rw [← hφ v, ← hφ v', boolean_component_weight]))
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp (h_torsion_inj _ hP)
    obtain ⟨v, rfl⟩ := Finite.injective_iff_surjective.mp h_integral_inj_hom w
    rw [hφ v] at hw
    simp only [g] at hw
    have hc := hypothesis_name i v
    cases homogeneous_form_eval_diophantine_approximation_main_2 : e i v with
    | zero =>
      rw [homogeneous_form_eval_diophantine_approximation_main_2] at hw
      cases hw
    | some x' y' h' =>
      rw [homogeneous_form_eval_diophantine_approximation_main_2, WeierstrassCurve.Affine.Point.map_some] at hw
      rw [homogeneous_form_eval_diophantine_approximation_main_2] at hc
      obtain ⟨rfl, rfl⟩ := WeierstrassCurve.Affine.Point.some.inj hw
      exact ⟨RingHom.mem_fieldRange.mpr ⟨⟨x', hL x' ((dvd_mul_right _ _).trans hc)⟩, rfl⟩,
        RingHom.mem_fieldRange.mpr ⟨⟨y', hL y' ((dvd_mul_left _ _).trans hc)⟩, rfl⟩⟩

end valuation_height_bounds_3
