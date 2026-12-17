module
public import Proofs.wronskian_valuation_extension_2
public import Proofs.stalk_definedness_generic_point
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness

open AlgebraicGeometry IsLocalRing Topology

namespace valuation_subring_construction_2

variable {K S : Type} [Field K] [CommRing S] [IsLocalRing S] (O : ValuationSubring K) (ψ : S →+* K)

omit [IsLocalRing S] in
private lemma valuation_of_unit_is_one_valuation_subring_construction_2 (hψ : ∀ s, ψ s ∈ O) {s : S} (hs : IsUnit s) :
    O.valuation (ψ s) = 1 := by
  obtain ⟨u, rfl⟩ := hs
  have h1 : ψ u * ψ ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
  have hu : IsUnit (⟨ψ u, hψ _⟩ : O) := IsUnit.of_mul_eq_one (⟨ψ ↑u⁻¹, hψ _⟩ : O) (Subtype.ext h1)
  exact (O.valuation_eq_one_iff _).mp hu

private def valuation_subring_def_valuation_subring_construction_2 (hψ : ∀ s, ψ s ∈ O) : Subring K where
  carrier := {y | ∃ s : S, ∃ c : K, O.valuation c < 1 ∧ y = ψ s + c}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, c, hc, rfl⟩ ⟨s', c', hc', rfl⟩
    refine ⟨s + s', c + c', (O.valuation.map_add c c').trans_lt (max_lt hc hc'), ?_⟩
    rw [map_add]; ring
  neg_mem' := by
    rintro _ ⟨s, c, hc, rfl⟩
    exact ⟨-s, -c, by rwa [Valuation.map_neg], by rw [map_neg]; ring⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, hc, rfl⟩ ⟨s', c', hc', rfl⟩
    refine ⟨s * s', ψ s * c' + c * ψ s' + c * c', ?_, by rw [map_mul]; ring⟩
    have h1 : ∀ t : S, ∀ d : K, O.valuation d < 1 → O.valuation (ψ t * d) < 1 := fun t d hd ↦ by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hψ t))).trans_lt hd
    refine (O.valuation.map_add _ _).trans_lt (max_lt ((O.valuation.map_add _ _).trans_lt
      (max_lt (h1 s c' hc') ?_)) ?_)
    · rw [mul_comm]; exact h1 s' c hc
    · rw [map_mul]
      exact (mul_le_of_le_one_left' hc.le).trans_lt hc'

omit [IsLocalRing S] in
private lemma unit_plus_small_is_unit_in_subring (hψ : ∀ s, ψ s ∈ O) {s : S} (hs : IsUnit s) {c : K}
    (hc : O.valuation c < 1) (hy : ψ s + c ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ) :
    IsUnit (⟨ψ s + c, hy⟩ : valuation_subring_def_valuation_subring_construction_2 O ψ hψ) := by
  obtain ⟨u, rfl⟩ := hs
  have hu : ψ u * ψ ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
  set d := ψ ↑u⁻¹ * c with hd
  have h_val_lt_one_11 : O.valuation d < 1 := by
    rw [hd, map_mul, valuation_of_unit_is_one_valuation_subring_construction_2 O ψ hψ (Units.isUnit _), one_mul]; exact hc
  have hv1 : O.valuation (1 + d) = 1 := O.valuation.map_one_add_of_lt h_val_lt_one_11
  have kernel_nonzero : (1 + d) ≠ 0 := by
    intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
  have hmem : ψ ↑u⁻¹ * (1 + d)⁻¹ ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ := by
    refine ⟨↑u⁻¹, -(ψ ↑u⁻¹ * d * (1 + d)⁻¹), ?_, ?_⟩
    · rw [Valuation.map_neg, map_mul, map_mul, map_inv₀, hv1, inv_one, mul_one,
        valuation_of_unit_is_one_valuation_subring_construction_2 O ψ hψ (Units.isUnit _), one_mul]
      exact h_val_lt_one_11
    · field_simp
      ring
  refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
  change (ψ u + c) * (ψ ↑u⁻¹ * (1 + d)⁻¹) = 1
  have : ψ u + c = ψ u * (1 + d) := by rw [hd, mul_add, ← mul_assoc, hu]; ring
  rw [this, mul_mul_mul_comm, hu, one_mul, mul_inv_cancel₀ kernel_nonzero]

private lemma valuation_subring_is_local_valuation_subring_construction_2 (hψ : ∀ s, ψ s ∈ O) : IsLocalRing (valuation_subring_def_valuation_subring_construction_2 O ψ hψ) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨s, c, hc, rfl⟩ := hy
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self s with hs | hs
  · exact Or.inl (unit_plus_small_is_unit_in_subring O ψ hψ hs hc _)
  · right
    have hc' : O.valuation (-c) < 1 := by rwa [Valuation.map_neg]
    have hmem : ψ (1 - s) + -c ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ := ⟨1 - s, -c, hc', rfl⟩
    convert unit_plus_small_is_unit_in_subring O ψ hψ hs hc' hmem using 1
    apply Subtype.ext
    change 1 - (ψ s + c) = ψ (1 - s) + -c
    rw [map_sub, map_one]; ring

private theorem exists_extension_valuation (hψ : ∀ s, ψ s ∈ O) : ∃ O' ≤ O, valuation_dominance_condition_main_multivariable_approximation O' ψ := by
  have := valuation_subring_is_local_valuation_subring_construction_2 O ψ hψ
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk (valuation_subring_def_valuation_subring_construction_2 O ψ hψ)).exists_le_valuationSubring
  have hR : ∀ y ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ, y ∈ O := by
    rintro _ ⟨s, c, hc, rfl⟩
    exact O.add_mem _ _ (hψ s) ((O.valuation_le_one_iff c).mp hc.le)
  have hunit : ∀ y (hy : y ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ), y ∈ B.toLocalSubring.toSubring →
      IsUnit (⟨y, hle hy⟩ : B.toLocalSubring.toSubring) → ∃ r ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ, y * r = 1 := by
    intro y hy _ hu
    have hu' : IsUnit (⟨y, hy⟩ : valuation_subring_def_valuation_subring_construction_2 O ψ hψ) :=
      (hloc.map_nonunit (a := ⟨y, hy⟩) hu)
    obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hu'
    exact ⟨r.1, r.2, congrArg Subtype.val hr⟩
  refine ⟨B, ?_, fun a ↦ hle ⟨a, 0, by simp, by simp⟩, fun a ha ↦ ?_⟩
  · intro x hx
    by_contra h_x_ne_zero
    have hinv := (O.mem_or_inv_mem x).resolve_left h_x_ne_zero
    have hx0 : x ≠ 0 := by rintro rfl; exact h_x_ne_zero O.zero_mem
    have hlt : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hinv) fun h ↦ h_x_ne_zero ?_
      rw [map_inv₀, inv_eq_one] at h
      exact (O.valuation_le_one_iff x).mp h.le
    have hy : x⁻¹ ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ := ⟨0, x⁻¹, hlt, by simp⟩
    have select_local_pick_structure : IsUnit (⟨x⁻¹, hle hy⟩ : B.toLocalSubring.toSubring) :=
      IsUnit.of_mul_eq_one ⟨x, hx⟩ (Subtype.ext (inv_mul_cancel₀ hx0))
    obtain ⟨r, hr, hxr⟩ := hunit _ hy (hle hy) select_local_pick_structure
    have : r = x := by rw [← one_mul r, ← mul_inv_cancel₀ hx0, mul_assoc, hxr, mul_one]
    exact h_x_ne_zero (this ▸ hR r hr)
  · have hy : ψ a ∈ valuation_subring_def_valuation_subring_construction_2 O ψ hψ := ⟨a, 0, by simp, by simp⟩
    have hB : ψ a ∈ B := hle hy
    have := (B.valuation_lt_one_iff ⟨ψ a, hB⟩).mp
    refine this fun hu ↦ ?_
    obtain ⟨_, ⟨s, c, hc, rfl⟩, hr⟩ := hunit _ hy (hle hy) hu
    have h1 : IsUnit (1 - a * s) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_right _ _ ha)
    have h2 := valuation_of_unit_is_one_valuation_subring_construction_2 O ψ hψ h1
    have h3 : ψ (1 - a * s) = ψ a * c := by
      rw [map_sub, map_one, map_mul, ← hr]; ring
    rw [h3, map_mul] at h2
    have : O.valuation (ψ a) * O.valuation c < 1 :=
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hψ a))).trans_lt hc
    exact this.ne h2

end valuation_subring_construction_2

open valuation_subring_construction_2 in
theorem closed_point_valuation_stalk_valuation_wronskian_derivation_main_2 : valuation_subring_construction_2 := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have hU : IsAffineOpen U.1 := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  set g := (V.X.germToFunctionField U.1).hom with def_g_def
  have hg : ∀ a, g a ∈ O := fun a ↦ hO _ fun x hx ↦
    ⟨V.X.presheaf.germ U.1 x hx a, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hx a⟩
  let P : PrimeSpectrum Γ(V.X, U.1) :=
    ⟨Ideal.comap (g.codRestrict O hg) (maximalIdeal O), Ideal.comap_isPrime _ _⟩
  have : JacobsonSpace V.X := LocallyOfFiniteType.jacobsonSpace V.toBase
  have h_product_bound_2 : hU.fromSpec P ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨P, rfl⟩
  have hlc : IsLocallyClosed (closure ({hU.fromSpec P} : Set V.X) ∩ (U.1 : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U.1, closure _, U.1.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x, ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hxU⟩, hx⟩ := nonempty_inter_closedPoints
    (Z := closure ({hU.fromSpec P} : Set V.X) ∩ (U.1 : Set V.X))
    ⟨hU.fromSpec P, subset_closure (Set.mem_singleton _), h_product_bound_2⟩ hlc
  have h_x_in_u := hxU
  rw [← hU.range_fromSpec] at h_x_in_u
  obtain ⟨Q, rfl⟩ := h_x_in_u
  have hPQ : P.asIdeal ≤ Q.asIdeal := (PrimeSpectrum.le_iff_specializes P Q).mpr
    (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat))
  refine ⟨hU.fromSpec Q, hxU, hx, exists_extension_valuation O _ fun z ↦ ?_⟩
  have := Q.isPrime
  let _ : Algebra Γ(V.X, U.1) (V.X.presheaf.stalk (hU.fromSpec Q)) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨hU.fromSpec Q, hxU⟩
  have : IsLocalization.AtPrime (V.X.presheaf.stalk (hU.fromSpec Q)) Q.asIdeal :=
    hU.isLocalization_stalk' Q hxU
  have hcomp : ∀ f : Γ(V.X, U.1), algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K
      (algebraMap Γ(V.X, U.1) (V.X.presheaf.stalk (hU.fromSpec Q)) f) = g f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hxU f
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.asIdeal.primeCompl z
  have hs : s.1 ∉ P.asIdeal := fun h ↦ s.2 (hPQ h)
  have hu : IsUnit (⟨g s, hg s⟩ : O) := by
    by_contra h
    exact hs (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr h))
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
  have hw' : g s * w.1 = 1 := congrArg Subtype.val hw
  have key := congrArg (algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K)
    (IsLocalization.mk'_spec (V.X.presheaf.stalk (hU.fromSpec Q)) a s)
  rw [map_mul, hcomp, hcomp] at key
  have complex_sign_to_zmod2 : algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K
      (IsLocalization.mk' (V.X.presheaf.stalk (hU.fromSpec Q)) a s) = g a * w := by
    rw [← key, mul_assoc, hw', mul_one]
  rw [complex_sign_to_zmod2]
  exact O.mul_mem _ _ (hg a) w.2


end bounded_height_framework.distance_completeness
