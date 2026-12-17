import Mathlib
import Background.blowup_factorization
import Background.smooth_subscheme_covering
import Background.etale_regular_localization
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.differential_ideal_closure
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.weighted_derivation_congruence
import Background.stalk_ideal_transform
import Background.normalized_blowup_sequence

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

theorem support_subset_vanishing_locus {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (h : I ≤ Z ^ m) : (Z.support : Set X) ⊆ ideal_sheaf_vanishing_set I m := by
  intro x hx
  rw [ideal_sheaf_vanishing_set_mem_stalk]
  have h1 : stalk_ideal I x ≤ stalk_ideal (Z ^ m) x := stalk_ideal_monotone h x
  rw [stalk_map_pow] at h1
  refine h1.trans (Ideal.pow_right_mono ?_ m)
  exact (mem_support_iff_stalk_le_maximal_ideal Z x).mp hx

private theorem support_membership_via_affine_ideal {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_germ_image I (x : X) ⟨U, hU⟩ x.2]
  constructor
  · intro hle y hy
    have h2 : (X.presheaf.germ U (x : X) x.2).hom y ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (x : X)) := hle (Ideal.mem_map_of_mem _ hy)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mp h2
  · intro hle
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mpr (hle hy)

private theorem prime_ideal_of_surjective_on_affine_open {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : ∃ x : U, hU.primeIdealOf x = q := by
  have hmem : hU.fromSpec.base q ∈ U := by
    have h1 : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  refine ⟨⟨hU.fromSpec.base q, hmem⟩, ?_⟩
  have hinj : Function.Injective hU.fromSpec.base := hU.fromSpec.isOpenEmbedding.injective
  apply hinj
  exact hU.fromSpec_primeIdealOf ⟨hU.fromSpec.base q, hmem⟩

private theorem basic_open_section_not_in_ideal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (g : Γ(X, U)) (x : U) (hxg : (x : X) ∈ X.basicOpen g) :
    g ∉ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  have hunit : IsUnit ((X.presheaf.germ U (x : X) x.2).hom g) :=
    (X.mem_basicOpen g (x : X) x.2).mp hxg
  intro hmem
  have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal g).mpr hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 hunit

private theorem radical_ideal_local_inclusion {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (Z J : X.IdealSheafData) (delta_bound_hypothesis : (Z.ideal ⟨U, hU⟩).IsRadical)
    (hsupp : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ J.support) :
    J.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
  have not_lt_hyp : (Z.ideal ⟨U, hU⟩).radical = Z.ideal ⟨U, hU⟩ := delta_bound_hypothesis.radical
  rw [← not_lt_hyp, Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro q ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩
  obtain ⟨x, hxq⟩ := prime_ideal_of_surjective_on_affine_open hU ⟨q, norm_inv_two_rat_le_one⟩
  have prime_ideal_eq_q : (hU.primeIdealOf x).asIdeal = q := congrArg PrimeSpectrum.asIdeal hxq
  have h_is_integral_20 : (x : X) ∈ Z.support := by
    refine (support_membership_via_affine_ideal Z hU x).mpr ?_
    rw [prime_ideal_eq_q]
    exact integral_valued_implies_bounded_denominator
  have hxJ := hsupp (x : X) h_is_integral_20 x.2
  have hfin := (support_membership_via_affine_ideal J hU x).mp hxJ
  rw [prime_ideal_eq_q] at hfin
  exact hfin

private theorem ideal_trivial_outside_support {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : X.affineOpens) (hW : ∀ y : X, y ∈ W.1 → y ∉ Z.support) : Z.ideal W = ⊤ := by
  by_contra kernel_nonzero
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
  have : P.IsPrime := hP.isPrime
  obtain ⟨x, hxq⟩ := prime_ideal_of_surjective_on_affine_open W.2 ⟨P, hP.isPrime⟩
  have prime_ideal_eq_q : (W.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
  refine hW (x : X) x.2 ?_
  refine (support_membership_via_affine_ideal Z W.2 x).mpr ?_
  rw [prime_ideal_eq_q]
  exact hle

private theorem local_power_inclusion_global {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (hloc : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 →
      ∃ g : Γ(X, V.1), x ∈ X.basicOpen g ∧
        I.ideal (X.affineBasicOpen g) ≤ Z.ideal (X.affineBasicOpen g) ^ m) :
    I ≤ Z ^ m := by
  have key : ∀ V : X.affineOpens, I.ideal V ≤ (Z ^ m).ideal V := by
    intro V
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    intro a ha
    by_contra hcon
    have hcol : ((Z.ideal V) ^ m).colon (Ideal.span {a}) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Γ(X, V.1)) ∈ ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
        rw [htop]; exact Submodule.mem_top
      have h2 := Submodule.mem_colon.mp h1 a (Ideal.mem_span_singleton_self a)
      rw [smul_eq_mul, one_mul] at h2
      exact hcon h2
    obtain ⟨P, hP, h_subset_span⟩ := Ideal.exists_le_maximal _ hcol
    have : P.IsPrime := hP.isPrime
    obtain ⟨x, hxq⟩ := prime_ideal_of_surjective_on_affine_open V.2 ⟨P, hP.isPrime⟩
    have prime_ideal_eq_q : (V.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
    obtain ⟨g, hxg, h_valuation_bound⟩ := hloc V (x : X) x.2
    have integer_primitive : g ∉ P := by
      have hg := basic_open_section_not_in_ideal V.2 g x hxg
      rw [prime_ideal_eq_q] at hg
      exact hg
    let _ : Algebra Γ(X, V.1) Γ(X, X.basicOpen g) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := V.2.isLocalization_basicOpen g
    have hI : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (I.ideal V) =
        I.ideal (X.affineBasicOpen g) := I.map_ideal_basicOpen V g
    have morphism_evaluation_at_points : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (Z.ideal V) =
        Z.ideal (X.affineBasicOpen g) := Z.map_ideal_basicOpen V g
    have hmem : (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) a ∈
        Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) ((Z.ideal V) ^ m) := by
      rw [Ideal.map_pow, morphism_evaluation_at_points]
      exact h_valuation_bound (hI ▸ Ideal.mem_map_of_mem _ ha)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)] at hmem
    obtain ⟨⟨tower_function_growth_tower_construction, char_coeff_map_range⟩, heq⟩ := hmem
    rw [← map_mul] at heq
    obtain ⟨tm, hct⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
      Γ(X, X.basicOpen g)).mp heq
    have quotient_mv_poly_prop : ((tm : Γ(X, V.1)) * (char_coeff_map_range : Γ(X, V.1))) * a ∈ (Z.ideal V) ^ m := by
      have h3 : ((tm : Γ(X, V.1)) * (char_coeff_map_range : Γ(X, V.1))) * a
          = (tm : Γ(X, V.1)) * (a * (char_coeff_map_range : Γ(X, V.1))) := by ring
      rw [h3, hct]
      exact Ideal.mul_mem_left _ _ tower_function_growth_tower_construction.2
    have h_mem_module : ((tm : Γ(X, V.1)) * (char_coeff_map_range : Γ(X, V.1))) ∈
        ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
      refine Submodule.mem_colon.mpr ?_
      intro q hq
      obtain ⟨cc, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      have h4 : ((tm : Γ(X, V.1)) * (char_coeff_map_range : Γ(X, V.1))) • (cc * a)
          = cc * (((tm : Γ(X, V.1)) * (char_coeff_map_range : Γ(X, V.1))) * a) := by
        rw [smul_eq_mul]; ring
      rw [h4]
      exact Ideal.mul_mem_left _ _ quotient_mv_poly_prop
    obtain ⟨i, hi⟩ := tm.2
    obtain ⟨j, hj⟩ := char_coeff_map_range.2
    have height_one_spectrum_of_maximal : (tm : Γ(X, V.1)) * (char_coeff_map_range : Γ(X, V.1)) = g ^ (i + j) := by
      rw [← hi, ← hj, pow_add]
    have aeval_in_k0 : g ^ (i + j) ∈ P := height_one_spectrum_of_maximal ▸ h_subset_span h_mem_module
    exact integer_primitive (hP.isPrime.mem_of_pow_mem _ aeval_in_k0)
  exact key

private theorem nat_cast_is_unit_charzero (k : Type*) [Field k] [CharZero k]
    (R : Type*) [CommRing R] [Algebra k R] {r : ℕ} (hr : 1 ≤ r) : IsUnit ((r : ℕ) : R) := by
  have h0 : ((r : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((r : ℕ) : R) = algebraMap k R ((r : ℕ) : k) := (map_natCast (algebraMap k R) r).symm
  rw [h1]
  exact IsUnit.map (algebraMap k R) (IsUnit.mk0 ((r : ℕ) : k) h0)

theorem radical_from_chart_condition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : tale_chart_data p U n) (Z : X.IdealSheafData) (S : Finset (Fin n))
    (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    (Z.ideal ⟨U, hU⟩).IsRadical := by
  classical
  have is_unit_preserved_under_ring_map : Ideal.map c.away_localization_ring_hom (ideal_spanned_by_vars_in_S k n S) = Z.ideal ⟨U, hU⟩ :=
    c.ideal_map_matches_sheaf_data hU Z S h
  have hg := composed_quotient_section_etale k n S c.away_localization_ring_hom (c.chart_algebra_etale hU)
    (Z.ideal ⟨U, hU⟩) is_unit_preserved_under_ring_map.symm
  let _ : Algebra (mv_polynomial_fin k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
    RingHom.toAlgebra
      (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.away_localization_ring_hom).comp (alg_hom_inclusion_of_complement_vars k n S).toRingHom)
  have : Algebra.Etale (mv_polynomial_fin k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := hg
  have h_main_bound_2 : IsReduced (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := by
    refine isReduced_ofLocalizationMaximal _ ?_
    intro q hq
    have : q.IsPrime := hq.isPrime
    have := etale_at_prime_over_poly_is_regular k (n - S.card)
      (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) q
    have : IsDomain (Localization.AtPrime q) := inferInstance
    exact ⟨fun x hx => hx.eq_zero⟩
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr h_main_bound_2

theorem smooth_ideal_power_inclusion_local {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : tale_chart_data p U n) (Z : X.IdealSheafData)
    (S : Finset (Fin n)) (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (m : ℕ)
    (I : X.IdealSheafData)
    (add_order_eq_n : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ ideal_sheaf_vanishing_set I m) :
    I.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  let alg_structure_morphism : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let algebraic_from_polynomial_swap : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_aux_2 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.chart_scalar_tower
  have h_formally_etale_4 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.chart_algebra_formally_etale hU
  let xs : {i : Fin n // i ∈ S} → Γ(X, U) := fun i => c.mv_polynomial_var_image i.1
  let partition_product_lift : {i : Fin n // i ∈ S} → Derivation k Γ(X, U) Γ(X, U) :=
    fun i => integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1)
  have hD : ∀ i j : {i : Fin n // i ∈ S}, partition_product_lift i (xs j) = if i = j then 1 else 0 := by
    intro i j
    show (integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1))
        (c.mv_polynomial_var_image j.1) = if i = j then 1 else 0
    rw [← c.chart_aeval_eq j.1, integral_closure_kahler_differential.kaehler_differential_derivation_on_generators]
    have hiff : (ULift.up.{u} i.1 = ULift.up.{u} j.1) ↔ i = j := by
      constructor
      · intro hh
        exact Subtype.ext (congrArg ULift.down hh)
      · intro hh
        rw [hh]
    by_cases hij : i = j
    · rw [if_pos (hiff.mpr hij), if_pos hij]
    · rw [if_neg (fun hh => hij (hiff.mp hh)), if_neg hij]
  have hrange : Set.range xs = c.mv_polynomial_var_image '' (S : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have h_deformation : Ideal.span (Set.range xs) = Z.ideal ⟨U, hU⟩ := by
    rw [hrange, c.ideal_sheaf_data_span hU Z S h]
  have hunit : ∀ r : ℕ, 1 ≤ r → IsUnit ((r : ℕ) : Γ(X, U)) := by
    intro r hr
    exact nat_cast_is_unit_charzero k Γ(X, U) hr
  have hbase : jacobic_iterate k (m - 1) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ := by
    have h1 : (iterated_integral_closure k p (m - 1) I).ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
      refine radical_ideal_local_inclusion hU Z (iterated_integral_closure k p (m - 1) I)
        (radical_from_chart_condition p hU c Z S h) ?_
      intro y hy hyU
      have h2 : ((iterated_integral_closure k p (m - 1) I).support : Set X) = ideal_sheaf_vanishing_set I m :=
        support_truncation_equals_order_locus k p I hm
      have h3 : y ∈ ideal_sheaf_vanishing_set I m := add_order_eq_n y hy hyU
      rw [← h2] at h3
      exact h3
    calc jacobic_iterate k (m - 1) (I.ideal ⟨U, hU⟩)
        = (iterated_integral_closure k p (m - 1) I).ideal ⟨U, hU⟩ :=
          (iterated_integral_closure_ideal_apply k p (m - 1) I ⟨U, hU⟩).symm
      _ ≤ Z.ideal ⟨U, hU⟩ := h1
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      jacobic_iterate k (m - j) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ ^ j := by
    intro j
    induction j with
    | zero => intro hj; exact absurd hj (by omega)
    | succ j ih =>
      intro _ hjm
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simpa using hbase
      · intro f hf
        have h_pair_in_s_2 : f ∈ jacobic_iterate k (m - j) (I.ideal ⟨U, hU⟩) :=
          symbolic_power_monotone_in_degree k (show m - (j + 1) ≤ m - j by omega) _ hf
        have h_orthogonal_2 : f ∈ Z.ideal ⟨U, hU⟩ ^ j := ih hj0 (by omega) h_pair_in_s_2
        have bilinear_form_action_on_basis : ∀ i : {i : Fin n // i ∈ S}, (partition_product_lift i) f ∈ Z.ideal ⟨U, hU⟩ ^ j := by
          intro i
          refine ih hj0 (by omega) ?_
          have h4 : (partition_product_lift i) f ∈ derivation_closure_ideal k (jacobic_iterate k (m - (j + 1)) (I.ideal ⟨U, hU⟩)) :=
            derivation_maps_into_differential_ideal k _ (partition_product_lift i) hf
          rw [← jacobic_iterate_succ] at h4
          exact symbolic_power_monotone_in_degree k (show m - (j + 1) + 1 ≤ m - j by omega) _ h4
        have hf' : f ∈ Ideal.span (Set.range xs) ^ j := by rw [h_deformation]; exact h_orthogonal_2
        have h_diff_at_2 : ∀ i : {i : Fin n // i ∈ S}, (partition_product_lift i) f ∈ Ideal.span (Set.range xs) ^ j := by
          intro i
          rw [h_deformation]
          exact bilinear_form_action_on_basis i
        have hres := weighted_derivation_power_r_membership k xs partition_product_lift hD (hunit j hj0) hf' h_diff_at_2
        rw [h_deformation] at hres
        exact hres
  have hfin := key m hm le_rfl
  rw [Nat.sub_self, jacobic_iterate_zero] at hfin
  exact hfin

theorem smooth_ideal_power_global {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (m : ℕ)
    (eventually_near_zero : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n) (S : Finset (Fin n)),
        ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (add_order_eq_n : (Z.support : Set X) ⊆ ideal_sheaf_vanishing_set I m) :
    I ≤ Z ^ m := by
  refine local_power_inclusion_global Z I m ?_
  intro V x hx
  by_cases h_is_integral_20 : x ∈ Z.support
  · obtain ⟨U, hxU, n, c, S, hS⟩ := eventually_near_zero x h_is_integral_20
    obtain ⟨g, hgU, hxg⟩ := V.2.exists_basicOpen_le (⟨x, hxU⟩ : U) hx
    refine ⟨g, hxg, ?_⟩
    have affine_open_image : IsAffineOpen (X.basicOpen g) := V.2.basicOpen g
    have sheaf_restrict_eq : ideal_sheaf_data_restrict Z (X.basicOpen g) = (c.flatness_restrict hgU).pullback_ideal S :=
      section_restriction_compat hgU c Z S hS
    exact smooth_ideal_power_inclusion_local p affine_open_image (c.flatness_restrict hgU) Z S sheaf_restrict_eq m I
      (fun y hy _ => add_order_eq_n hy)
  · have support_compl_open : IsOpen ((Z.support : Set X)ᶜ) := Z.support.2.isOpen_compl
    have h_sub_eq : x ∈ (⟨(Z.support : Set X)ᶜ, support_compl_open⟩ : X.Opens) := h_is_integral_20
    obtain ⟨g, g_witness, hxg⟩ :=
      V.2.exists_basicOpen_le (⟨x, h_sub_eq⟩ : (⟨(Z.support : Set X)ᶜ, support_compl_open⟩ : X.Opens)) hx
    refine ⟨g, hxg, ?_⟩
    have htop : Z.ideal (X.affineBasicOpen g) = ⊤ := by
      refine ideal_trivial_outside_support Z (X.affineBasicOpen g) ?_
      intro y hy
      have hy' : y ∈ X.basicOpen g := hy
      exact g_witness hy'
    rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
    exact le_top

theorem smooth_ideal_power_from_list {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : locally_generated_by_chart p Z E) (m : ℕ)
    (add_order_eq_n : (Z.support : Set X) ⊆ ideal_sheaf_vanishing_set I m) :
    I ≤ Z ^ m := by
  refine smooth_ideal_power_global p Z I m ?_ add_order_eq_n
  unfold locally_generated_by_chart at hE
  intro x hx
  obtain ⟨U, hxU, n, c, _, S, _, _, _, morphism_evaluation_at_points⟩ := hE x hx
  exact ⟨U, hxU, n, c, S, morphism_evaluation_at_points⟩

theorem smooth_ideal_power_iff_support {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : locally_generated_by_chart p Z E) (m : ℕ) :
    I ≤ Z ^ m ↔ (Z.support : Set X) ⊆ ideal_sheaf_vanishing_set I m :=
  ⟨fun h => support_subset_vanishing_locus Z I m h,
   fun h => smooth_ideal_power_from_list p Z I E hE m h⟩

end ideal_sheaf_smooth_resolution
