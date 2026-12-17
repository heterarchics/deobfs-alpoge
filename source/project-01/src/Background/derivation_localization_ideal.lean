import Mathlib
import Background.derivation_ideal_closure
import Background.derivation_localization

namespace ideal_sheaf_smooth_resolution

variable (k : Type*) [CommRing k]
variable {S : Type*} [CommRing S] [Algebra k S]
variable {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']

private theorem derivation_preserves_ideal_image {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    {B : Type*} [CommRing B] [Algebra A B] [Algebra R B]
    (D' : Derivation R B B) {P : Ideal A}
    (hgen : ∀ p ∈ P, D' (algebraMap A B p) ∈ P.map (algebraMap A B)) :
    ∀ x ∈ P.map (algebraMap A B), D' x ∈ P.map (algebraMap A B) := by
  intro x hx
  have hx' : x ∈ Ideal.span ((algebraMap A B) '' (P : Set A)) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      exact hgen p hp
  | zero => simp
  | add y z hy hz ihy ihz =>
      have h : D' (y + z) = D' y + D' z := by simp
      rw [h]
      exact Ideal.add_mem _ ihy ihz
  | smul a y hy ih =>
      have hy' : y ∈ P.map (algebraMap A B) := hy
      rw [smul_eq_mul, D'.leibniz]
      simp only [smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hy')

private theorem scalar_mul_derivation_apply {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (c : A) (D₀ : Derivation R A A) (x : A) : (c • D₀) x = c * D₀ x := rfl

private theorem derivation_scalar_generators_to_ideal {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {G : Set A} {P : Ideal A} (hP : Ideal.span G = P) (D₀ : Derivation R A A)
    (c : A) (hG : ∀ g ∈ G, c * D₀ g ∈ P) : ∀ x ∈ P, c * D₀ x ∈ P := by
  intro x hx
  rw [← hP] at hx
  induction hx using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => simp
  | add y z hy hz ihy ihz =>
      have h : D₀ (y + z) = D₀ y + D₀ z := by simp
      rw [h, mul_add]
      exact P.add_mem ihy ihz
  | smul a y hy ih =>
      have h_y_exists_8 : y ∈ P := by rw [← hP]; exact hy
      rw [smul_eq_mul, D₀.leibniz]
      simp only [smul_eq_mul, mul_add]
      refine P.add_mem ?_ ?_
      · have h1 : c * (a * D₀ y) = a * (c * D₀ y) := by ring
        rw [h1]
        exact P.mul_mem_left a ih
      · exact P.mul_mem_left c (P.mul_mem_right (D₀ a) h_y_exists_8)

private theorem localization_ideal_element_representative {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (J : Ideal A) {x : B}
    (hx : x ∈ J.map (algebraMap A B)) :
    ∃ (y : A) (t : M), y ∈ J ∧ x * algebraMap A B (t : A) = algebraMap A B y := by
  obtain ⟨u, hu⟩ := (IsLocalization.mem_map_algebraMap_iff (M := M) (S := B)).mp hx
  exact ⟨u.1, u.2, u.1.2, hu⟩

private theorem localization_ideal_clearing_denominator {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (P : Ideal A) {y : A}
    (hy : algebraMap A B y ∈ P.map (algebraMap A B)) :
    ∃ m : M, (m : A) * y ∈ P := by
  obtain ⟨p, t, hp, h⟩ := localization_ideal_element_representative M P hy
  have h2 : algebraMap A B (y * (t : A)) = algebraMap A B p := by
    rw [map_mul]; linear_combination h
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := B)).mp h2
  refine ⟨c * t, ?_⟩
  have heq : ((c * t : M) : A) * y = (c : A) * p := by
    push_cast
    linear_combination hc
  rw [heq]
  exact P.mul_mem_left _ hp

theorem differential_operator_localization_preservation (M : Submonoid S) [IsLocalization M S']
    {P : Ideal S} {D : Derivation k S S} (hD : D ∈ derivations_stabilizing_ideal k P) :
    (D.derivation_self_extend (S' := S') M) ∈
      derivations_stabilizing_ideal k (P.map (algebraMap S S')) := by
  have hD' := (derivations_stabilizing_ideal_iff k P D).mp hD
  rw [derivations_stabilizing_ideal_iff]
  refine derivation_preserves_ideal_image (D.derivation_self_extend (S' := S') M) ?_
  intro p hp
  rw [Derivation.derivation_self_extend_spec]
  exact Ideal.mem_map_of_mem _ (hD' p hp)

theorem differential_operator_ideal_monotonicity (M : Submonoid S) [IsLocalization M S'] (P J : Ideal S) :
    (deriv_closure_of_ideal k P J).map (algebraMap S S') ≤
      deriv_closure_of_ideal k (P.map (algebraMap S S')) (J.map (algebraMap S S')) := by
  rw [Ideal.map_le_iff_le_comap, colon_mem_iff]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact deriv_closure_contains_J k _ _ (Ideal.mem_map_of_mem _ hx)
  · intro D hD x hx
    rw [Ideal.mem_comap]
    have h : algebraMap S S' (D x) =
        (D.derivation_self_extend (S' := S') M) (algebraMap S S' x) := by
      rw [Derivation.derivation_self_extend_spec]
    rw [h]
    exact deriv_image_in_closure k _ _ _
      (differential_operator_localization_preservation (S' := S') k M hD)
      (Ideal.mem_map_of_mem _ hx)

theorem derivation_lift_localization (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (D : Derivation k S' S')
    (hD : D ∈ derivations_stabilizing_ideal k (P.map (algebraMap S S'))) :
    ∃ (m : M) (D₁ : Derivation k S S), D₁ ∈ derivations_stabilizing_ideal k P ∧
      ∀ s : S, algebraMap S S' (m : S) * D (algebraMap S S' s) = algebraMap S S' (D₁ s) := by
  have h_diff_det := (derivations_stabilizing_ideal_iff k (P.map (algebraMap S S')) D).mp hD
  obtain ⟨m₀, D₀, h_eventually_4⟩ :=
    Derivation.derivation_clears_denominator_composed (S' := S') M D
  obtain ⟨G, hG⟩ := hP
  have key : ∀ g : S, ∃ n : M, g ∈ G → (n : S) * D₀ g ∈ P := by
    intro g
    by_cases hg : g ∈ G
    · have integer_primitive : g ∈ P := by
        rw [← hG]
        exact Ideal.subset_span (Finset.mem_coe.mpr hg)
      have h1 : algebraMap S S' g ∈ P.map (algebraMap S S') := Ideal.mem_map_of_mem _ integer_primitive
      have h2 : D (algebraMap S S' g) ∈ P.map (algebraMap S S') := h_diff_det _ h1
      have h3 : algebraMap S S' (D₀ g) ∈ P.map (algebraMap S S') := by
        rw [← h_eventually_4 g]
        exact Ideal.mul_mem_left _ _ h2
      obtain ⟨n, hn⟩ := localization_ideal_clearing_denominator M P h3
      exact ⟨n, fun _ => hn⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose f hf using key
  obtain ⟨c, hcM, next_witness⟩ : ∃ c : S, c ∈ M ∧ ∀ g ∈ G, c * D₀ g ∈ P := by
    refine ⟨Finset.prod G (fun g => ((f g : S))),
      Submonoid.prod_mem M (fun g _ => (f g).2), ?_⟩
    intro g hg
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun g => ((f g : S))) hg
    have h4 : ((f g : S)) * r * D₀ g = r * (((f g : S)) * D₀ g) := by ring
    rw [hr, h4]
    exact P.mul_mem_left _ (hf g hg)
  refine ⟨⟨c * (m₀ : S), M.mul_mem hcM m₀.2⟩, c • D₀, ?_, ?_⟩
  · have hgen : ∀ g ∈ (↑G : Set S), c * D₀ g ∈ P := fun g hg => next_witness g (Finset.mem_coe.mp hg)
    rw [derivations_stabilizing_ideal_iff]
    intro x hx
    have h := derivation_scalar_generators_to_ideal hG D₀ c hgen x hx
    rw [scalar_mul_derivation_apply]
    exact h
  · intro s
    show algebraMap S S' (c * (m₀ : S)) * D (algebraMap S S' s)
        = algebraMap S S' ((c • D₀) s)
    rw [scalar_mul_derivation_apply, map_mul, map_mul, mul_assoc, h_eventually_4 s]

theorem jacobic_product_le_map_localization (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    deriv_closure_of_ideal k (P.map (algebraMap S S')) (J.map (algebraMap S S')) ≤
      (deriv_closure_of_ideal k P J).map (algebraMap S S') := by
  rw [colon_mem_iff]
  refine ⟨Ideal.map_mono (deriv_closure_contains_J k P J), ?_⟩
  intro D hD x hx
  obtain ⟨m, D₁, obtain_extra, hm⟩ := derivation_lift_localization k M hP D hD
  obtain ⟨y, t, hy, hxt⟩ := localization_ideal_element_representative M J hx
  have hxL : x ∈ (deriv_closure_of_ideal k P J).map (algebraMap S S') :=
    Ideal.map_mono (deriv_closure_contains_J k P J) hx
  have h1 : D (x * algebraMap S S' (t : S)) = D (algebraMap S S' y) := by rw [hxt]
  rw [D.leibniz] at h1
  simp only [smul_eq_mul] at h1
  have e1 := hm y
  have e2 := hm (t : S)
  have hmul : algebraMap S S' ((m : S) * (t : S)) * D x
      = algebraMap S S' (D₁ y) - x * algebraMap S S' (D₁ (t : S)) := by
    rw [map_mul]
    linear_combination algebraMap S S' (m : S) * h1 + e1 - x * e2
  have hmem : algebraMap S S' ((m : S) * (t : S)) * D x ∈
      (deriv_closure_of_ideal k P J).map (algebraMap S S') := by
    rw [hmul]
    refine sub_mem ?_ ?_
    · exact Ideal.mem_map_of_mem _ (deriv_image_in_closure k P J D₁ obtain_extra hy)
    · exact Ideal.mul_mem_right _ _ hxL
  have hu : IsUnit (algebraMap S S' ((m : S) * (t : S))) := by
    rw [map_mul]
    exact (IsLocalization.map_units (M := M) (S := S') m).mul
      (IsLocalization.map_units (M := M) (S := S') t)
  obtain ⟨u, hu'⟩ := hu
  have hrw : D x = (↑u⁻¹ : S') * (algebraMap S S' ((m : S) * (t : S)) * D x) := by
    rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
  rw [hrw]
  exact Ideal.mul_mem_left _ _ hmem

theorem jacobic_product_commutes_localization (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    (deriv_closure_of_ideal k P J).map (algebraMap S S') =
      deriv_closure_of_ideal k (P.map (algebraMap S S')) (J.map (algebraMap S S')) :=
  le_antisymm (differential_operator_ideal_monotonicity k M P J) (jacobic_product_le_map_localization k M hP J)

theorem iterated_jacobic_product_commutes_localization (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    (colon_iterate k P r J).map (algebraMap S S') =
      colon_iterate k (P.map (algebraMap S S')) r (J.map (algebraMap S S')) := by
  induction r with
  | zero => rw [colon_iterate_zero, colon_iterate_zero]
  | succ r ih =>
      rw [colon_iterate_succ, colon_iterate_succ, jacobic_product_commutes_localization k M hP, ih]

theorem jacobic_product_commutes_away_localization (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    (deriv_closure_of_ideal k P J).map (algebraMap S S') =
      deriv_closure_of_ideal k (P.map (algebraMap S S')) (J.map (algebraMap S S')) :=
  jacobic_product_commutes_localization k (Submonoid.powers g) hP J

theorem iterated_jacobic_product_commutes_away_localization (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    (colon_iterate k P r J).map (algebraMap S S') =
      colon_iterate k (P.map (algebraMap S S')) r (J.map (algebraMap S S')) :=
  iterated_jacobic_product_commutes_localization k (Submonoid.powers g) hP r J

end ideal_sheaf_smooth_resolution
