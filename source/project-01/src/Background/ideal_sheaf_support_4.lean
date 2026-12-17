import Mathlib
import Background.ideal_sheaf_scheme_properties
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_tower

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem prime_ideal_realized_by_point {X : Scheme.{u}} (V : X.affineOpens)
    (q : PrimeSpectrum Γ(X, V.1)) :
    ∃ (y : ↥X) (hy : y ∈ V.1), V.2.primeIdealOf ⟨y, hy⟩ = q := by
  have hV : IsAffineOpen V.1 := V.2
  have hyV : hV.fromSpec.base q ∈ V.1 := by
    have hmem : hV.fromSpec.base q ∈ Set.range (hV.fromSpec.base) := Set.mem_range_self q
    rw [hV.range_fromSpec] at hmem
    exact hmem
  refine ⟨_, hyV, ?_⟩
  exact hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hyV⟩)

theorem ideal_sheaf_trivial_outside_support {X : Scheme.{u}} (Z : X.IdealSheafData)
    (V : X.affineOpens) (h : ∀ y : ↥X, y ∈ V.1 → y ∉ Z.support) :
    Z.ideal V = ⊤ := by
  by_contra kernel_nonzero
  obtain ⟨m, hm, h_in_restrict_support⟩ := Ideal.exists_le_maximal (Z.ideal V) kernel_nonzero
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨y, hyV, h_cover_witness⟩ := prime_ideal_realized_by_point V ⟨m, hmp⟩
  let _ : Algebra Γ(X, V.1) (X.presheaf.stalk y) :=
    (X.presheaf.germ V.1 y hyV).hom.toAlgebra
  have h_loc_zero := V.2.isLocalization_stalk (⟨y, hyV⟩ : V.1)
  rw [h_cover_witness] at h_loc_zero
  have hloc : IsLocalization m.primeCompl (X.presheaf.stalk y) := h_loc_zero
  refine h _ hyV ?_
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_germ_image Z y V hyV]
  refine le_trans (Ideal.map_mono h_in_restrict_support) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ m f).mp hu hf

private theorem exists_affine_open_ideal_trivial_outside_support {X : Scheme.{u}}
    (I : X.IdealSheafData) (y : ↥X) (hy : y ∉ I.support) :
    ∃ V : X.affineOpens, y ∈ V.1 ∧ I.ideal V = ⊤ := by
  obtain ⟨U, hyU, -⟩ :=
    Scheme.exists_smaller_affine_open_contained_in_open (X := X) (x := y) (U := ⊤) trivial
  have hny := hy
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hyU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff] at hny
  push Not at hny
  obtain ⟨s, hs, unique_derivation_implies_homogeneous_irreducibility⟩ := hny
  refine ⟨X.affineBasicOpen s, unique_derivation_implies_homogeneous_irreducibility, ?_⟩
  let _ : Algebra Γ(X, U.1) Γ(X, X.basicOpen s) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have hloc : IsLocalization.Away s Γ(X, X.basicOpen s) := U.2.isLocalization_basicOpen s
  have hunit : IsUnit (algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(X, X.basicOpen s)
      ⟨s, Submonoid.mem_powers s⟩
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s ∈ I.ideal (X.affineBasicOpen s) := by
    rw [← I.map_ideal_basicOpen U s]
    exact Ideal.mem_map_of_mem _ hs
  exact Ideal.eq_top_of_isUnit_mem _ hmem hunit

theorem factorization_support_disjointness {X : Scheme.{u}}
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (add_order_eq_n_2 : ∀ x : ↥X, ideal_sheaf_order I x ≤ (m : ℕ∞)) {x : ↥X} (hx : x ∈ Z.support) :
    x ∉ I₀.support := by
  intro hx0
  have morphism_evaluation_at_points : stalk_ideal Z x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal_ideal Z x).mp hx
  have hI0 : stalk_ideal I₀ x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal_ideal I₀ x).mp hx0
  have h_choose_witness_3 : stalk_ideal I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (m + 1) := by
    rw [hfac, stalk_map_mul, stalk_map_pow, pow_succ]
    exact Ideal.mul_mono (Ideal.pow_right_mono morphism_evaluation_at_points m) hI0
  have h1 := (le_ideal_sheaf_order_iff_pow_le_stalk I x (m + 1)).mpr h_choose_witness_3
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans h1 (add_order_eq_n_2 x)
  have h4 : m + 1 ≤ m := by exact_mod_cast h3
  omega

theorem smooth_factorization_preserves_multiplicity_bound (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (add_order_eq_n_2 : ∀ x : ↥X, ideal_sheaf_order I x ≤ (m : ℕ∞)) (h_u_exists_4 : ideal_sheaf_power_condition k p I m) :
    ideal_sheaf_power_condition k p I₀ m := by
  refine (ideal_sheaf_power_condition_iff k p I₀ m).mpr ?_
  intro i hi
  refine ideal_sheaf_le_local ?_
  intro y
  by_cases poly_arg_vanishes : y ∈ Z.support
  · obtain ⟨V, hyV, hV⟩ := exists_affine_open_ideal_trivial_outside_support I₀ y
      (factorization_support_disjointness Z I I₀ m hfac add_order_eq_n_2 poly_arg_vanishes)
    refine ⟨V, hyV, ?_⟩
    have htop : (I₀ ^ (m - i)).ideal V = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show I₀.ideal V ^ (m - i) = ⊤
      rw [hV, ← Ideal.one_eq_top, one_pow]
    rw [htop]
    exact le_top
  · obtain ⟨V, hyV, hV⟩ := exists_affine_open_ideal_trivial_outside_support Z y poly_arg_vanishes
    refine ⟨V, hyV, ?_⟩
    have h_deriv_integrable_2 : I.ideal V = I₀.ideal V := by
      rw [hfac, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show Z.ideal V ^ m * I₀.ideal V = I₀.ideal V
      rw [hV, ← Ideal.one_eq_top, one_pow, one_mul]
    have fderiv_of_smooth_map_differentiable : (iterated_integral_closure k p i I).ideal V
        = (iterated_integral_closure k p i I₀).ideal V := by
      rw [iterated_integral_closure_ideal_apply, iterated_integral_closure_ideal_apply, h_deriv_integrable_2]
    have hb : ((iterated_integral_closure k p i I).ideal V) ^ m ≤ (I.ideal V) ^ (m - i) := by
      have corollary_Q := Scheme.IdealSheafData.le_def.mp ((ideal_sheaf_power_condition_iff k p I m).mp h_u_exists_4 i hi) V
      rwa [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow] at corollary_Q
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    show ((iterated_integral_closure k p i I₀).ideal V) ^ m ≤ (I₀.ideal V) ^ (m - i)
    rw [← h_deriv_integrable_2, ← fderiv_of_smooth_map_differentiable]
    exact hb

end ideal_sheaf_smooth_resolution
