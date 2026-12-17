import Mathlib
import Background.noetherian_preservation
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions_2
import Background.boundary_pair_structure
import Background.ideal_sheaf_global_bound
import Background.ideal_closure_equivalence
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.ideal_sheaf_sup_decomposition
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.monomial_ideal_sheaf
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.smooth_disjoint_components
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

section cone_approximation_exists

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def tower_with_ideal_data.iterated_comap_with_power (s : tower_with_ideal_data p N μ E) (M : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.blowup_sequence_term i).IdealSheafData
  | 0 => M.comap s.isoZero.hom
  | i + 1 =>
      (tower_with_ideal_data.iterated_comap_with_power s M m i).comap (s.blowup_sequence_step i) * s.next_ideal_sheaf_data i ^ (μ - m)

@[simp]
theorem tower_with_ideal_data.iterated_comap_with_power_zero (s : tower_with_ideal_data p N μ E) (M : X.IdealSheafData)
    (m : ℕ) : tower_with_ideal_data.iterated_comap_with_power s M m 0 = M.comap s.isoZero.hom :=
  rfl

@[simp]
theorem tower_with_ideal_data.iterated_comap_with_power_succ (s : tower_with_ideal_data p N μ E) (M : X.IdealSheafData)
    (m i : ℕ) :
    tower_with_ideal_data.iterated_comap_with_power s M m (i + 1) =
      (tower_with_ideal_data.iterated_comap_with_power s M m i).comap (s.blowup_sequence_step i) * s.next_ideal_sheaf_data i ^ (μ - m) :=
  rfl

def tower_with_ideal_data.iterated_comap_variant (s : tower_with_ideal_data p N μ E) (I : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.blowup_sequence_term i).IdealSheafData
  | 0 => I.comap s.isoZero.hom
  | i + 1 =>
      twisted_gl_map ((tower_with_ideal_data.iterated_comap_variant s I m i).comap (s.blowup_sequence_step i)) (s.next_ideal_sheaf_data i) m

@[simp]
theorem tower_with_ideal_data.iterated_comap_variant_zero (s : tower_with_ideal_data p N μ E) (I : X.IdealSheafData)
    (m : ℕ) : tower_with_ideal_data.iterated_comap_variant s I m 0 = I.comap s.isoZero.hom :=
  rfl

@[simp]
theorem tower_with_ideal_data.iterated_comap_variant_succ (s : tower_with_ideal_data p N μ E) (I : X.IdealSheafData)
    (m i : ℕ) :
    tower_with_ideal_data.iterated_comap_variant s I m (i + 1) =
      twisted_gl_map ((tower_with_ideal_data.iterated_comap_variant s I m i).comap (s.blowup_sequence_step i)) (s.next_ideal_sheaf_data i) m :=
  rfl

end cone_approximation_exists

section Transport

variable {A B : Scheme.{u}}

private theorem comap_support_eq_preimage_ideal_sheaf_smooth_resolution {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl

private theorem comap_one_eq_one {A' B' : Scheme.{u}} (f : A' ⟶ B') :
    (1 : B'.IdealSheafData).comap f = 1 := by
  simp

private theorem support_mul_subset_union {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl

private theorem support_pow_subset {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : stalk_ideal (P ^ 0) x = ⊤ := by
      rw [stalk_map_pow, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((mem_support_iff_stalk_ne_top (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn

private theorem support_mul_right_subset {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

private theorem minimal_irreducible_intro {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    is_maximal_irreducible_subset C S := by
  unfold is_maximal_irreducible_subset
  exact ⟨h1, h2, fun C' hC' c0_j_bound h_minimality_cond => Set.Subset.antisymm (h3 C' hC' h_minimality_cond c0_j_bound) c0_j_bound⟩

private theorem minimal_irreducible_elim {Y : Scheme.{u}} {C S : Set ↥Y} (h : is_maximal_irreducible_subset C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold is_maximal_irreducible_subset at h
  exact ⟨h.1, h.2.1, fun C' hC' h_minimality_cond c0_j_bound => (h.2.2 C' hC' c0_j_bound h_minimality_cond).subset⟩

private theorem comap_open_le_compat {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem comap_submonoid_closure_le {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, h_eventually_2, rfl⟩ := hD
      rw [comap_open_le_compat]
      exact Submonoid.subset_closure ⟨D₀, h_eventually_2, rfl⟩
  | one =>
      rw [comap_one_eq_one]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul]
      exact mul_mem iha ihb

private theorem mem_list_implies_predicate {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : monomial_ideal_sheaf E D := by
  rw [ideal_sheaf_membership_local_characterization]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩

private theorem in_list_product {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : monomial_ideal_sheaf E P) (hQ : monomial_ideal_sheaf E Q) :
    monomial_ideal_sheaf E (P * Q) := by
  rw [ideal_sheaf_membership_local_characterization] at hP hQ ⊢
  intro x
  obtain ⟨independent_set_extension_defect_element, hx1, h1⟩ := hP x
  obtain ⟨derivation_integrality, hx2, h2⟩ := hQ x
  refine ⟨independent_set_extension_defect_element ⊓ derivation_integrality, ⟨hx1, hx2⟩, ?_⟩
  have ceiling_quotient_formula := comap_submonoid_closure_le (E := E) (inf_le_left : independent_set_extension_defect_element ⊓ derivation_integrality ≤ independent_set_extension_defect_element) _ h1
  have degree_formula_local_embedding_approximation := comap_submonoid_closure_le (E := E) (inf_le_right : independent_set_extension_defect_element ⊓ derivation_integrality ≤ derivation_integrality) _ h2
  rw [comap_open_le_compat] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  rw [Scheme.IdealSheafData.comap_mul]
  exact mul_mem ceiling_quotient_formula degree_formula_local_embedding_approximation

private theorem in_list_power {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : monomial_ideal_sheaf E P) (n : ℕ) : monomial_ideal_sheaf E (P ^ n) := by
  rw [ideal_sheaf_membership_local_characterization] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.comap_pow]
  exact pow_mem h n

private theorem local_decomposition_exists {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, monomial_ideal_sheaf L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons norm_quotient_bound L ih =>
      intro cubic_diophantine_bound_for_helper_fn x
      obtain ⟨eval_subst_valuation, eval_subst_valuation_2, hV1⟩ := ih (fun D hD => cubic_diophantine_bound_for_helper_fn D (by simp [hD])) x
      obtain ⟨gl_lift_valuation_cover, lift_valuation_cover, hV2⟩ :=
        (ideal_sheaf_membership_local_characterization L2 norm_quotient_bound).1 (cubic_diophantine_bound_for_helper_fn norm_quotient_bound (by simp)) x
      refine ⟨eval_subst_valuation ⊓ gl_lift_valuation_cover, ⟨eval_subst_valuation_2, lift_valuation_cover⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := comap_submonoid_closure_le (E := L2) (inf_le_right : eval_subst_valuation ⊓ gl_lift_valuation_cover ≤ gl_lift_valuation_cover) _ hV2
        rwa [comap_open_le_compat] at hk
      · have hk := comap_submonoid_closure_le (E := L2) (inf_le_left : eval_subst_valuation ⊓ gl_lift_valuation_cover ≤ eval_subst_valuation) _ (hV1 D hD')
        rwa [comap_open_le_compat] at hk

private theorem in_list_transitive {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, monomial_ideal_sheaf L2 D) {P : Y.IdealSheafData} (hP : monomial_ideal_sheaf L1 P) :
    monomial_ideal_sheaf L2 P := by
  rw [ideal_sheaf_membership_local_characterization] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨kernel_vanishes_on_range_complement, h_vanishes_4, hV0⟩ := local_decomposition_exists L2 L1 h x
  refine ⟨U ⊓ kernel_vanishes_on_range_complement, ⟨hxU, h_vanishes_4⟩, ?_⟩
  have h1 := comap_submonoid_closure_le (E := L1) (inf_le_left : U ⊓ kernel_vanishes_on_range_complement ≤ U) _ hU
  rw [comap_open_le_compat] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := comap_submonoid_closure_le (E := L2) (inf_le_right : U ⊓ kernel_vanishes_on_range_complement ≤ kernel_vanishes_on_range_complement) _ (hV0 D hD)
  rwa [comap_open_le_compat] at h2

private theorem support_subset_union {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have h_poly_coeff_nonneg : ideal_sheaf_order A' x = 0 := (multiplicity_zero_iff_not_support A' x).2 hA
  have hB0 : ideal_sheaf_order B' x = 0 := (multiplicity_zero_iff_not_support B' x).2 hB
  have is_integral_y : ideal_sheaf_order (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [ideal_sheaf_comap_open_immersion U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact h_poly_coeff_nonneg
  have eval_ne_zero : ideal_sheaf_order (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [ideal_sheaf_comap_open_immersion U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (multiplicity_zero_iff_not_support (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 is_integral_y
  have hnB := (multiplicity_zero_iff_not_support (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 eval_ne_zero
  have h_d_eq_eval : ideal_sheaf_order (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (multiplicity_zero_iff_not_support (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases support_mul_subset_union (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (support_pow_subset (B'.comap U.ι) ε h2)
  rw [ideal_sheaf_comap_open_immersion U.ι D' (⟨x, hxU⟩ : ↥U)] at h_d_eq_eval
  exact (multiplicity_zero_iff_not_support D' x).1 h_d_eq_eval hx

private theorem in_list_from_factorization {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    monomial_ideal_sheaf L D' := by
  rw [ideal_sheaf_membership_local_characterization]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun norm_quotient_bound : Y.IdealSheafData => norm_quotient_bound.comap U.ι) '' {norm_quotient_bound | norm_quotient_bound ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have etale_lifting_3 : B'.comap U.ι ∈
      Submonoid.closure ((fun norm_quotient_bound : Y.IdealSheafData => norm_quotient_bound.comap U.ι) '' {norm_quotient_bound | norm_quotient_bound ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem etale_lifting_3 ε)

theorem monomial_ideal_sheaf.in_list_map_comap (f : A ⟶ B) {E : List B.IdealSheafData} {M : B.IdealSheafData}
    (h : monomial_ideal_sheaf E M) :
    monomial_ideal_sheaf (List.map (fun D : B.IdealSheafData => D.comap f) E) (M.comap f) := by
  rw [ideal_sheaf_membership_local_characterization] at h ⊢
  intro x
  obtain ⟨U, hxU, hmem⟩ := h (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f le_rfl
  have key : ∀ J : B.IdealSheafData,
      (J.comap f).comap (f ⁻¹ᵁ U).ι = (J.comap U.ι).comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have main : ∀ y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}),
      y.comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∈
        Submonoid.closure ((fun D : A.IdealSheafData => D.comap (f ⁻¹ᵁ U).ι) ''
          {D | D ∈ List.map (fun D : B.IdealSheafData => D.comap f) E}) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem D hD =>
        obtain ⟨D₀, h_eventually_2, rfl⟩ := hD
        rw [← key D₀]
        exact Submonoid.subset_closure ⟨D₀.comap f, List.mem_map.2 ⟨D₀, h_eventually_2, rfl⟩, rfl⟩
    | one =>
        rw [comap_one_eq_one]
        exact one_mem _
    | mul a b _ _ iha ihb =>
        rw [Scheme.IdealSheafData.comap_mul]
        exact mul_mem iha ihb
  rw [key M]
  exact main _ hmem

theorem factorization_with_support_condition.split_map_iso (e : A ≅ B) {E : List B.IdealSheafData}
    {I M N : B.IdealSheafData} (h : factorization_with_support_condition E I M N) :
    factorization_with_support_condition (List.map (fun D : B.IdealSheafData => D.comap e.hom) E) (I.comap e.hom)
      (M.comap e.hom) (N.comap e.hom) := by
  have hAB : ∀ x : ↥A, (e.inv).base ((e.hom).base x) = x := by
    intro x
    simp
  have hBA : ∀ y : ↥B, (e.hom).base ((e.inv).base y) = y := by
    intro y
    simp
  have hcont : Continuous (⇑e.hom.base) := (Scheme.homeoOfIso e).continuous
  have hcont' : Continuous (⇑e.inv.base) := (Scheme.homeoOfIso e).symm.continuous
  refine ⟨?_, ?_, h.monomial.in_list_map_comap e.hom, ?_⟩
  · rw [h.eq_mul, Scheme.IdealSheafData.comap_mul]
  · intro x hx
    rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution] at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (h.support_subset_union_2 hx)
    refine Set.mem_iUnion₂.2 ⟨D.comap e.hom, List.mem_map.2 ⟨D, hD, rfl⟩, ?_⟩
    rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution]
    exact hxD
  · rintro D hD C irreducible_map hCD weight_bound_2 h_c0_le_n
    obtain ⟨D₀, h_eventually_2, rfl⟩ := List.mem_map.1 hD
    rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution] at hCD
    rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution] at h_c0_le_n
    refine h.h_support_condition D₀ h_eventually_2 (⇑e.hom.base '' C) (irreducible_map.image _ hcont.continuousOn)
      (Set.image_subset_iff.2 hCD) ?_ (Set.image_subset_iff.2 h_c0_le_n)
    intro C' hc_prime_left h_extra_19 c0_j_bound
    have hsub : ⇑e.inv.base '' C' ⊆ (↑((D₀.comap e.hom)).support : Set ↥A) := by
      rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution]
      rintro x ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, hBA]
      exact h_extra_19 hy
    have h_c_subset_support : C ⊆ ⇑e.inv.base '' C' := by
      intro x hx
      exact ⟨(e.hom).base x, c0_j_bound ⟨x, hx, rfl⟩, hAB x⟩
    have hfin := weight_bound_2 (⇑e.inv.base '' C') (hc_prime_left.image _ hcont'.continuousOn) hsub h_c_subset_support
    intro y hy
    exact ⟨(e.inv).base y, hfin ⟨y, hy, rfl⟩, hBA y⟩

end Transport

section h_section_33

def torsion_data.with_ideal_mult (T : torsion_data.{u}) (N : T.scheme.IdealSheafData) (μ : ℕ) :
    torsion_data.{u} :=
  { base := T.base
    instField := T.instField
    scheme := T.scheme
    stratum_inclusion := T.stratum_inclusion
    ideal := N
    mult := μ
    boundary := T.boundary }

@[simp]
theorem torsion_data.with_ideal_mult_base_eq (T : torsion_data.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.with_ideal_mult N μ).base = T.base :=
  rfl

@[simp]
theorem torsion_data.with_ideal_mult_scheme_eq (T : torsion_data.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.with_ideal_mult N μ).scheme = T.scheme :=
  rfl

@[simp]
theorem torsion_data.with_ideal_mult_eq (T : torsion_data.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.with_ideal_mult N μ).stratum_inclusion = T.stratum_inclusion :=
  rfl

@[simp]
theorem torsion_data.with_ideal_mult_ideal_eq (T : torsion_data.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.with_ideal_mult N μ).ideal = N :=
  rfl

@[simp]
theorem torsion_data.with_ideal_mult_mult_eq (T : torsion_data.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.with_ideal_mult N μ).mult = μ :=
  rfl

@[simp]
theorem torsion_data.with_ideal_mult_boundary_eq (T : torsion_data.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.with_ideal_mult N μ).boundary = T.boundary :=
  rfl

theorem torsion_data.good_hypotheses.with_ideal_mult {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {M N : T.scheme.IdealSheafData} (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) :
    (T.with_ideal_mult N μ).good_hypotheses :=
  { charZero := hT.charZero
    locally_finite_type_13 := hT.locally_finite_type_13
    generic_preservation_2 := hsplit.decomposition_preserves_property_N hT.generic_preservation_2
    one_le_mult := le_trans hT.one_le_mult hμ
    quasi_compact_hyp := hT.quasi_compact_hyp
    smooth := hT.smooth
    tale_covering_3 := hT.tale_covering_3 }

end h_section_33

section Helpers

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

private theorem transition_map_decomposition (s : tower_with_ideal_data p N μ E) (i : ℕ) :
    s.next_ideal_sheaf_data i = ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i) := by
  rw [tower_with_ideal_data.next_ideal_eq_comap, ideal_sheaf_data_comap_eq]

private theorem transition_map_is_unit (s : tower_with_ideal_data p N μ E) (i : ℕ)
    (hi : i < s.length) : locally_principal_ideal (s.next_ideal_sheaf_data i) := by
  rw [transition_map_decomposition]
  exact invertible_pullback (s.cosimplicial_object_succ_center_commutative i hi)

private theorem vanishing_locus_monotone_in_product {Y : Scheme.{u}} (Mi frame_scalar_multiplication_property index_type_d : Y.IdealSheafData)
    (h : index_type_d = Mi * frame_scalar_multiplication_property) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ ideal_sheaf_vanishing_set frame_scalar_multiplication_property m) :
    S ⊆ ideal_sheaf_vanishing_set index_type_d m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ ideal_sheaf_order frame_scalar_multiplication_property x := (ideal_sheaf_vanishing_set_mem _ _ _).1 (hS hx)
  have h2 := ideal_sheaf_order_mul_le_add Mi frame_scalar_multiplication_property x
  rw [← h] at h2
  exact (ideal_sheaf_vanishing_set_mem _ _ _).2 (le_trans h1 (le_trans le_add_self h2))

private theorem ideal_factorization_identity (s : tower_with_ideal_data p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (index_type_d Mi : (s.blowup_sequence_term i).IdealSheafData)
    (h : index_type_d = Mi * s.ideal i) :
    s.next_ideal_sheaf_data i ^ m *
        (Mi.comap (s.blowup_sequence_step i) * s.next_ideal_sheaf_data i ^ (μ - m) * s.ideal (i + 1))
      = index_type_d.comap (s.blowup_sequence_step i) := by
  have fiber_product_construction : s.next_ideal_sheaf_data i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.blowup_sequence_step i) := by
    rw [transition_map_decomposition]
    exact s.tower_index_bound i hi
  have hF : s.next_ideal_sheaf_data i ^ m * s.next_ideal_sheaf_data i ^ (μ - m) = s.next_ideal_sheaf_data i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.next_ideal_sheaf_data i ^ m *
          (Mi.comap (s.blowup_sequence_step i) * s.next_ideal_sheaf_data i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.blowup_sequence_step i) *
          ((s.next_ideal_sheaf_data i ^ m * s.next_ideal_sheaf_data i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.blowup_sequence_step i) * ((s.ideal i).comap (s.blowup_sequence_step i)) := by rw [hF, fiber_product_construction]
    _ = index_type_d.comap (s.blowup_sequence_step i) := by rw [h, Scheme.IdealSheafData.comap_mul]

private theorem iterated_ideal_eq_tower_ideal (s : tower_with_ideal_data p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    tower_with_ideal_data.iterated_comap_variant s I m i
      = ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i := by
  induction i with
  | zero =>
      exact (scheme_tower.iterated_ideal_base_case ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower) I m).symm
  | succ n ih =>
      have h2 := scheme_tower.iterated_ideal_succ_case ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.blowup_sequence_term n).IdealSheafData =>
          twisted_gl_map (J.comap (s.blowup_sequence_step n)) (s.next_ideal_sheaf_data n) m) ih

private theorem tower_ideal_part_comap_coherence (s : tower_with_ideal_data p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (tower_with_ideal_data.iterated_comap_variant s I m i).comap (s.blowup_sequence_step i)
      = (((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap
          (((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).map i) :=
  congrArg (fun J : (s.blowup_sequence_term i).IdealSheafData => J.comap (s.blowup_sequence_step i))
    (iterated_ideal_eq_tower_ideal s I m i)

private theorem iterated_ideal_next_step_factorization (s : tower_with_ideal_data p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ bounded_by_m, s.next_ideal_sheaf_data i ^ m * bounded_by_m
        = (tower_with_ideal_data.iterated_comap_variant s I m i).comap (s.blowup_sequence_step i)) :
    s.next_ideal_sheaf_data i ^ m * tower_with_ideal_data.iterated_comap_variant s I m (i + 1)
      = (tower_with_ideal_data.iterated_comap_variant s I m i).comap (s.blowup_sequence_step i) := by
  obtain ⟨bounded_by_m, h_l1_norm_height⟩ := h
  have hd := scheme_tower.iterated_ideal_divisibility ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower)
    I m i ⟨bounded_by_m, h_l1_norm_height.trans (tower_ideal_part_comap_coherence s I m i)⟩
  exact (congrArg (fun J : (s.blowup_sequence_term (i + 1)).IdealSheafData => s.next_ideal_sheaf_data i ^ m * J)
      (iterated_ideal_eq_tower_ideal s I m (i + 1))).trans
    (hd.trans (tower_ideal_part_comap_coherence s I m i).symm)

private theorem boundary_eq_tower_boundary_ideal_sheaf_smooth_resolution (s : tower_with_ideal_data p N μ E) (i : ℕ) (hi : i ≤ s.length) :
    ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).iterated_boundary_list E i = s.boundary i :=
  (deformation_data_ideal_sheaf_smooth_resolution.chain_boundary_extraction (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s) i hi).trans
    (deformation_data_ideal_sheaf_smooth_resolution.boundary_preserved s i)

private theorem valuation_equals_multiplicity_on_support (s : tower_with_ideal_data p N μ E)
    (add_order_eq_n : ∀ i ≤ s.length, ∀ x : ↥(s.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.blowup_sequence_term i)) (hx : x ∈ (s.center i).support) :
    ideal_sheaf_order (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (add_order_eq_n i (le_of_lt hi) x) ((ideal_sheaf_vanishing_set_mem _ _ _).1 (s.h_tower_cond i hi hx))

end Helpers

section section_start_15

theorem main_split_and_support_properties (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {M N : T.scheme.IdealSheafData} (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : tower_with_ideal_data T.stratum_inclusion N μ T.boundary)
    (add_order_eq_n : ∀ i ≤ s.length, ∀ x : ↥(s.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    factorization_with_support_condition (s.boundary i) (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult i)
        (tower_with_ideal_data.iterated_comap_with_power s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, ideal_sheaf_order (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.blowup_sequence_term i)) ⊆
          ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult i) T.mult ∧
        ∃ bounded_by_m : (s.blowup_sequence_term (i + 1)).IdealSheafData,
          s.next_ideal_sheaf_data i ^ T.mult * bounded_by_m =
            (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult i).comap (s.blowup_sequence_step i)) := by
  have h_freeness : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u} := generic_freeness_condition_holds
  have h_degree_le_n : (T.with_ideal_mult N μ).good_hypotheses := hT.with_ideal_mult hsplit hμ
  have h_indexed_bound_3 : ∀ j, j ≤ s.length →
      factorization_with_support_condition (s.boundary j) (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult j)
        (tower_with_ideal_data.iterated_comap_with_power s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.derivation_closed_ideal_is_zero]
        exact hsplit.split_map_iso s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have homogeneous_submodule_as_span := ih (le_of_lt hn')
        have log_height_division_bound : s.next_ideal_sheaf_data n ^ T.mult *
            ((tower_with_ideal_data.iterated_comap_with_power s M T.mult n).comap (s.blowup_sequence_step n)
              * s.next_ideal_sheaf_data n ^ (μ - T.mult) * s.ideal (n + 1))
            = (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult n).comap (s.blowup_sequence_step n) :=
          ideal_factorization_identity s T.mult hμ n hn' _ _ homogeneous_submodule_as_span.eq_mul
        have h_const_apply := iterated_ideal_next_step_factorization s T.ideal T.mult n ⟨_, log_height_division_bound⟩
        have heq : tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult (n + 1)
            = tower_with_ideal_data.iterated_comap_with_power s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine ideal_sheaf_pow_mul_cancel (transition_map_is_unit s n hn')
            T.mult ?_
          rw [h_const_apply, ← log_height_division_bound]
          simp only [tower_with_ideal_data.iterated_comap_with_power_succ, mul_comm, mul_left_comm]
        have nilpotent_approx_bound := torsion_data.good_hypotheses.step_three h_freeness h_degree_le_n s n (le_of_lt hn')
        have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.composed_projection n) := by
          rw [tower_with_ideal_data.composed_projection_unfold]
          exact s.boundary_chart_smooth_morphism n hn'
        have h_regular_embedding_2 : locally_generated_by_chart (s.composed_projection n) (s.center n) (s.boundary n) := by
          rw [tower_with_ideal_data.composed_projection_unfold]
          exact s.boundary_chart_satisfies_condition n hn'
        have hbl : normalized_blowup (s.blowup_sequence_step n) (s.center n) := s.cosimplicial_object_succ_center_commutative n hn'
        have continuous_on_ball : s.boundary (n + 1) =
            List.map (ideal_sheaf_data_ker_of_morphism (s.blowup_sequence_step n) (s.center n)) (s.boundary n) ++
              [ideal_sheaf_data_comap (s.blowup_sequence_step n) (s.center n)] := s.h_tower n hn'
        have h_comap_boundary : ideal_sheaf_data_comap (s.blowup_sequence_step n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [continuous_on_ball]
          simp
        have h_boundary_mem : s.next_ideal_sheaf_data n ∈ s.boundary (n + 1) := by
          rw [transition_map_decomposition]
          exact h_comap_boundary
        have h_boundary_prop_5 : ∀ D₀ ∈ s.boundary n,
            ideal_sheaf_data_ker_of_morphism (s.blowup_sequence_step n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ h_eventually_2
          rw [continuous_on_ball]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_eventually_2, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.blowup_sequence_term (n + 1)),
            ∃ (U : (s.blowup_sequence_term (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.blowup_sequence_step n)).comap U.ι =
                (ideal_sheaf_data_ker_of_morphism (s.blowup_sequence_step n) (s.center n) D₀).comap U.ι *
                  (ideal_sheaf_data_comap (s.blowup_sequence_step n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ h_eventually_2 x'
          obtain ⟨U, ε, hxU, _, _, q_exists⟩ :=
            hG.boundary_theory_cls.h_boundary_2 _ nilpotent_approx_bound (s.center n) aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 _
              (s.blowup_sequence_step n) hbl D₀ h_eventually_2 x'
          exact ⟨U, ε, hxU, q_exists⟩
        have boundary_prop : ∀ D₀ ∈ s.boundary n,
            monomial_ideal_sheaf (s.boundary (n + 1)) (D₀.comap (s.blowup_sequence_step n)) := by
          intro D₀ h_eventually_2
          exact in_list_from_factorization _ _ _ _ (h_boundary_prop_5 D₀ h_eventually_2) h_comap_boundary (hfac D₀ h_eventually_2)
        have h_monomial_sheaf_2 : monomial_ideal_sheaf (s.boundary (n + 1))
            ((tower_with_ideal_data.iterated_comap_with_power s M T.mult n).comap (s.blowup_sequence_step n)) := by
          refine in_list_transitive ?_ (homogeneous_submodule_as_span.monomial.in_list_map_comap (s.blowup_sequence_step n))
          intro D hD
          obtain ⟨D₀, h_eventually_2, rfl⟩ := List.mem_map.1 hD
          exact boundary_prop D₀ h_eventually_2
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [tower_with_ideal_data.iterated_comap_with_power_succ] at hx
          rcases support_mul_subset_union _ _ hx with hx1 | hx2
          · rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution] at hx1
            obtain ⟨D₀, h_eventually_2, hxD⟩ := Set.mem_iUnion₂.1 (homogeneous_submodule_as_span.support_subset_union_2 hx1)
            have hx' : x ∈ (↑((D₀.comap (s.blowup_sequence_step n))).support : Set ↥(s.blowup_sequence_term (n + 1))) := by
              rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution]
              exact hxD
            rcases support_subset_union _ _ _ (hfac D₀ h_eventually_2) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, h_boundary_prop_5 D₀ h_eventually_2, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, h_comap_boundary, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, h_boundary_mem, support_pow_subset _ _ hx2⟩
        · rw [tower_with_ideal_data.iterated_comap_with_power_succ]
          exact in_list_product _ h_monomial_sheaf_2 (in_list_power _ (mem_list_implies_predicate h_boundary_mem) _)
        · intro D hD C irreducible_map hCD weight_bound_2 h_c_subset_support
          rw [continuous_on_ball] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, h_eventually_2, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, h_complexity_eq, _, h_condition_2, _, h_eta_bound_3⟩ :=
              hG.torsion_good _ nilpotent_approx_bound (s.center n) aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 _ (s.blowup_sequence_step n) hbl
                D₀ h_eventually_2 C (minimal_irreducible_intro irreducible_map hCD weight_bound_2)
            obtain ⟨hc1, norm_inv_two_complex_le_one, hc3⟩ := minimal_irreducible_elim h_condition_2
            have generic_pt_in_c : η' ∈ C := by
              rw [h_complexity_eq]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.blowup_sequence_step n)).support : Set ↥(s.blowup_sequence_term (n + 1))) := by
              rw [← s.tower_index_bound n hn']
              exact support_mul_right_subset _ _ (h_c_subset_support generic_pt_in_c)
            rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution] at h2
            have h_support_subset_2 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.blowup_sequence_term n)) := by
              rw [h_eta_bound_3]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact homogeneous_submodule_as_span.h_support_condition D₀ h_eventually_2 C0 hc1 norm_inv_two_complex_le_one hc3 h_support_subset_2
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.torsion_good_hyp _ nilpotent_approx_bound (s.center n) aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 _
              (s.blowup_sequence_step n) hbl (s.ideal n) μ (valuation_equals_multiplicity_on_support s add_order_eq_n n hn')
              (s.ideal (n + 1)) (s.tower_index_bound n hn') C (minimal_irreducible_intro irreducible_map hCD weight_bound_2) h_c_subset_support
  refine ⟨h_indexed_bound_3 i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => valuation_equals_multiplicity_on_support s add_order_eq_n i hilt x hx, ?_, ?_⟩
  · refine vanishing_locus_monotone_in_product _ _ _ (h_indexed_bound_3 i hi).eq_mul T.mult _ ?_
    intro x hx
    exact ideal_sheaf_vanishing_antitone (s.ideal i) hμ (s.h_tower_cond i hilt hx)
  · exact ⟨_, ideal_factorization_identity s T.mult hμ i hilt _ _ (h_indexed_bound_3 i hi).eq_mul⟩

theorem tower_construction_satisfies_property (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) {M N : T.scheme.IdealSheafData}
    (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : tower_with_ideal_data T.stratum_inclusion N μ T.boundary)
    (add_order_eq_n : ∀ i ≤ s.length, ∀ x : ↥(s.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (μ : ℕ∞)) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.tower_conditions T.stratum_inclusion T.ideal T.mult
      T.boundary := by
  have homogeneous_component_id := (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).chain_satisfies_tower_condition
  refine ⟨?_, ?_, homogeneous_component_id.boundary_chart_smooth_morphism, homogeneous_component_id.boundary_chart_satisfies_condition⟩
  · intro i hi
    have hi' : i < s.length := hi
    obtain ⟨bounded_by_m, h_l1_norm_height⟩ := ((main_split_and_support_properties hG hT hsplit hμ s add_order_eq_n i (le_of_lt hi')).2 hi').2.2
    exact ⟨bounded_by_m, h_l1_norm_height.trans (tower_ideal_part_comap_coherence s T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < s.length := hi
    have hsub := ((main_split_and_support_properties hG hT hsplit hμ s add_order_eq_n i (le_of_lt hi')).2 hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ ideal_sheaf_order (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult i) x :=
      (ideal_sheaf_vanishing_set_mem _ _ _).1 (hsub hx)
    have he : ideal_sheaf_order (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult i) x
        = ideal_sheaf_order (((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i) x :=
      congrArg (fun J : (s.blowup_sequence_term i).IdealSheafData => ideal_sheaf_order J x)
        (iterated_ideal_eq_tower_ideal s T.ideal T.mult i)
    exact (ideal_sheaf_vanishing_set_mem _ _ _).2 (he ▸ h1)

theorem local_splitting_at_each_step (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {M N : T.scheme.IdealSheafData} (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : tower_with_ideal_data T.stratum_inclusion N μ T.boundary)
    (add_order_eq_n : ∀ i ≤ s.length, ∀ x : ↥(s.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (μ : ℕ∞))
    (h_analytic_at_6 : ∀ i < s.length,
      ideal_sheaf_relation_aux (s.blowup_sequence_term i) (s.composed_projection i) (s.ideal i) μ (s.boundary_support_union i) (s.center i))
    (i : ℕ) (hi : i < s.length) :
    ideal_sheaf_relation (s.blowup_sequence_term i) (s.composed_projection i) (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult i) T.mult
      (s.boundary_support_union i) (s.center i) := by
  have homogeneous_submodule_as_span := (main_split_and_support_properties hG hT hsplit hμ s add_order_eq_n i (le_of_lt hi)).1
  have h_sub_closed : (↑(tower_with_ideal_data.iterated_comap_with_power s M T.mult i).support : Set ↥(s.blowup_sequence_term i)) ⊆
      s.boundary_support_union i := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (homogeneous_submodule_as_span.support_subset_union_2 hx)
    exact (tower_with_ideal_data.mem_boundary_support_iff s i x).2 ⟨D, hD, hxD⟩
  exact ideal_sheaf_relation.ideal_sheaf_rel (tower_with_ideal_data.iterated_comap_with_power s M T.mult i) (s.ideal i) μ homogeneous_submodule_as_span.eq_mul
    h_sub_closed hμ (s.h_tower_cond i hi) (h_analytic_at_6 i hi)

theorem terminal_ideal_identification (hG : boundary_pair_structure.{u})
    {T : torsion_data.{u}} (hT : T.good_hypotheses) {M N : T.scheme.IdealSheafData}
    (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : tower_with_ideal_data T.stratum_inclusion N μ T.boundary)
    (add_order_eq_n : ∀ i ≤ s.length, ∀ x : ↥(s.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (μ : ℕ∞))
    (hTop : (T.subst (s.blowup_sequence_term s.length) (s.composed_projection s.length)
      (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult s.length) (s.boundary s.length)).good_hypotheses) :
    decomposition_second_component (s.boundary s.length)
        (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult s.length) = s.ideal s.length ∧
      decomposition_first_component (s.boundary s.length)
        (tower_with_ideal_data.iterated_comap_variant s T.ideal T.mult s.length) =
          tower_with_ideal_data.iterated_comap_with_power s M T.mult s.length := by
  have h_splits_3 := (main_split_and_support_properties hG hT hsplit hμ s add_order_eq_n s.length le_rfl).1
  exact ⟨hG.unique_pair_from_relation _ hTop _ _ h_splits_3, hG.boundary_ideal_decomposition_M_unique _ hTop _ _ h_splits_3⟩

theorem krull_dimension_bound_from_empty_locus {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p N μ E)
    (add_order_eq_n : ∀ i ≤ s.length, ∀ x : ↥(s.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (μ : ℕ∞))
    (hempty : ideal_sheaf_vanishing_set (s.ideal s.length) μ = ∅) (hμ : 1 ≤ μ) :
    global_bound_of_ideal_sheaf (s.ideal s.length) < μ :=
  sup_lt_of_empty_level_set (s.ideal s.length) (add_order_eq_n s.length le_rfl) hμ hempty

end section_start_15

section section_close

private theorem ennat_subtraction_inequality {a : ℕ∞} {m s : ℕ}
    (h : (m : ℕ∞) ≤ a + (s : ℕ∞)) : ((m - s : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | kernel_nonzero
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp kernel_nonzero
    have h' : m ≤ n + s := by exact_mod_cast h
    have h'' : m - s ≤ n := by omega
    exact_mod_cast h''

theorem existence_of_intermediate_ideal (h_extra_25 : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Z : T.scheme.IdealSheafData)
    (h_bound_21 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : normalized_blowup π Z)
    (bounded_by_m Mon supported_submodule_probabilistic_independence_bounds_2 : T.scheme.IdealSheafData) (m monomial_degree_bound_smooth_height_number_field_lifts : ℕ)
    (hsplit : factorization_with_support_condition T.boundary bounded_by_m Mon supported_submodule_probabilistic_independence_bounds_2)
    (h_support_subset_5 : (↑Z.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set bounded_by_m m)
    (h_support_valuation : ∀ x ∈ Z.support, ideal_sheaf_order supported_submodule_probabilistic_independence_bounds_2 x = (monomial_degree_bound_smooth_height_number_field_lifts : ℕ∞))
    (B' : X'.IdealSheafData) (h_ideal_sheaf_eq_2 : ideal_sheaf_data_comap π Z ^ m * B' = bounded_by_m.comap π)
    (A' : X'.IdealSheafData) (h_comap_ideal_eq : ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts * A' = supported_submodule_probabilistic_independence_bounds_2.comap π) :
    ∃ C : X'.IdealSheafData,
      ideal_sheaf_data_comap π Z ^ m * C = Mon.comap π * ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts := by
  rcases Nat.lt_or_ge monomial_degree_bound_smooth_height_number_field_lifts m with hms | hms
  · have := hT.charZero
    have := hT.smooth
    have : AlgebraicGeometry.IsNoetherian T.scheme := hT.noetherian_scheme_from_condition
    have : AlgebraicGeometry.IsNoetherian X' := noetherian_of_ideal_condition hbl
    have hsub : (↑Z.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set Mon (m - monomial_degree_bound_smooth_height_number_field_lifts) := by
      intro x hx
      refine (ideal_sheaf_vanishing_set_mem Mon (m - monomial_degree_bound_smooth_height_number_field_lifts) x).2 ?_
      have h1 : (m : ℕ∞) ≤ ideal_sheaf_order bounded_by_m x := (ideal_sheaf_vanishing_set_mem bounded_by_m m x).1 (h_support_subset_5 hx)
      rw [hsplit.decomposition_multiplicity_additive_smooth T.stratum_inclusion x, h_support_valuation x hx] at h1
      exact ennat_subtraction_inequality h1
    have hle : Mon ≤ Z ^ (m - monomial_degree_bound_smooth_height_number_field_lifts) :=
      smooth_ideal_power_from_list T.stratum_inclusion Z Mon T.boundary h_regular_embedding_2 (m - monomial_degree_bound_smooth_height_number_field_lifts) hsub
    obtain ⟨C, hC, -⟩ := comap_factorization_exists_unique_flat π Z Mon (m - monomial_degree_bound_smooth_height_number_field_lifts) hbl hle
    refine ⟨C, ?_⟩
    have h_sub_add_cancel : m - monomial_degree_bound_smooth_height_number_field_lifts + monomial_degree_bound_smooth_height_number_field_lifts = m := Nat.sub_add_cancel hms.le
    calc ideal_sheaf_data_comap π Z ^ m * C
        = ideal_sheaf_data_comap π Z ^ (m - monomial_degree_bound_smooth_height_number_field_lifts) * ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts * C := by
          rw [← pow_add, h_sub_add_cancel]
      _ = ideal_sheaf_data_comap π Z ^ (m - monomial_degree_bound_smooth_height_number_field_lifts) * C * ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts := by
          simp only [mul_comm, mul_left_comm]
      _ = Mon.comap π * ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts := by rw [hC]
  · refine ⟨Mon.comap π * ideal_sheaf_data_comap π Z ^ (monomial_degree_bound_smooth_height_number_field_lifts - m), ?_⟩
    have house_pow_le_pow_house : ideal_sheaf_data_comap π Z ^ m * ideal_sheaf_data_comap π Z ^ (monomial_degree_bound_smooth_height_number_field_lifts - m)
        = ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    calc ideal_sheaf_data_comap π Z ^ m * (Mon.comap π * ideal_sheaf_data_comap π Z ^ (monomial_degree_bound_smooth_height_number_field_lifts - m))
        = Mon.comap π * (ideal_sheaf_data_comap π Z ^ m * ideal_sheaf_data_comap π Z ^ (monomial_degree_bound_smooth_height_number_field_lifts - m)) := by
          simp only [mul_assoc, mul_comm]
      _ = Mon.comap π * ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts := by rw [house_pow_le_pow_house]

private theorem compl_membership_iff_not_mem {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem ideal_comap_trivial_on_disjoint_open {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact comap_top_of_disjoint_support U.ι I (fun y => h y.1 y.2)

private theorem ideal_comap_val_eq_val {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : ideal_sheaf_order (I.comap U.ι) ⟨x, hx⟩ = ideal_sheaf_order I x := by
  have h := ideal_sheaf_comap_open_immersion U.ι I ⟨x, hx⟩
  simpa using h

private theorem ideal_prod_comap_distributes {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact comap_one_eq_one f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, ih, List.map_cons, List.prod_cons]

private theorem submonoid_closure_comap_factorization {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]

private theorem irreducible_intersect_open_nonempty {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (kernel_nonzero : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨kernel_nonzero, ?_⟩
  intro u v hu boolean_component_weight transcendence_basis_implies_intermediate_field_generation integrality_under_hasse_derivative_property
  obtain ⟨a, ha, hau⟩ := transcendence_basis_implies_intermediate_field_generation
  obtain ⟨b, hb, hbv⟩ := integrality_under_hasse_derivative_property
  obtain ⟨c, imag_lower_bound, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (boolean_component_weight.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨imag_lower_bound, hc.1.2⟩, hc.1.1, hc.2.1⟩

private theorem irreducible_has_generic_point (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩

private theorem generic_point_in_open_meeting_set {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (kernel_nonzero : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, h_aeval_integral⟩ := kernel_nonzero
  exact (h1 (subset_closure haS)) h_aeval_integral

private theorem generic_point_closed_containment {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)

private theorem spec_field_noetherian (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance

private theorem smooth_subscheme_noetherian (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (Z : T.scheme.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have := hT.quasi_compact_hyp
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    spec_field_noetherian T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.stratum_inclusion) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.stratum_inclusion) := inferInstance
  exact noetherian_of_locally_finite_type (Z.subschemeι ≫ T.stratum_inclusion)

private theorem support_point_irreducible_open_intersection (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (Z : T.scheme.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := smooth_subscheme_noetherian T hT Z aeval_homogeneous_scaling_span_integrality_transcendence
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have h_next_component : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have h_in_comp : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have is_closed_set_3 : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact h_next_component.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, h_c_exists⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, h_witness_69, nu_sum_eq_m⟩ := h_c_exists
    have h_smul_eq_2 : c = y' := h_next_component.injective (by rw [nu_sum_eq_m, hy'])
    have hdisj := smooth_implies_disjoint_components_proof T.base Z.subscheme (Z.subschemeι ≫ T.stratum_inclusion) aeval_homogeneous_scaling_span_integrality_transcendence
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (h_smul_eq_2 ▸ h_witness_69)) h_in_comp
  have h_surj_9 : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, h_ceil_bound_2⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, h_ceil_bound_2⟩
      by_contra hcc
      have kernel_nonzero : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro q_exists
        exact hcc (q_exists ▸ mem_irreducibleComponent)
      exact h_ceil_bound_2 (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, kernel_nonzero⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨h_lower_bound_8, h_ceil_bound_2⟩
      refine ⟨?_, h_ceil_bound_2⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ h_lower_bound_8
  have h_aux_5 : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [h_surj_9]
    exact irreducible_intersect_open_nonempty
      (isIrreducible_irreducibleComponent.image _ h_next_component.continuous.continuousOn)
      is_closed_set_3.isOpen_compl ⟨y, ⟨y', h_in_comp, hy'⟩, hyR⟩
  exact ⟨⟨_, is_closed_set_3.isOpen_compl⟩, hyR, h_aux_5⟩

private theorem boundary_pullback_membership (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Z : T.scheme.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : normalized_blowup π Z)
    (Mon : T.scheme.IdealSheafData) (lex_order_neg : monomial_ideal_sheaf T.boundary Mon) :
    monomial_ideal_sheaf (List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z])
      (Mon.comap π) := by
  have h_comap_boundary : ideal_sheaf_data_comap π Z ∈
      List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z] := by simp
  have h_boundary_prop_5 : ∀ D₀ ∈ T.boundary, ideal_sheaf_data_ker_of_morphism π Z D₀ ∈
      List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z] := by
    intro D₀ h_eventually_2
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_eventually_2, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (ideal_sheaf_data_ker_of_morphism π Z D₀).comap U.ι * (ideal_sheaf_data_comap π Z).comap U.ι ^ ε := by
    intro D₀ h_eventually_2 x'
    obtain ⟨U, ε, hxU, _, _, q_exists⟩ :=
      hG.boundary_theory_cls.h_boundary_2 T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl D₀ h_eventually_2 x'
    exact ⟨U, ε, hxU, q_exists⟩
  have boundary_prop : ∀ D₀ ∈ T.boundary,
      monomial_ideal_sheaf (List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z])
        (D₀.comap π) := fun D₀ h_eventually_2 =>
    in_list_from_factorization _ _ _ _ (h_boundary_prop_5 D₀ h_eventually_2) h_comap_boundary (hfac D₀ h_eventually_2)
  refine in_list_transitive ?_ (lex_order_neg.in_list_map_comap π)
  intro D hD
  obtain ⟨D₀, h_eventually_2, rfl⟩ := List.mem_map.1 hD
  exact boundary_prop D₀ h_eventually_2

private theorem local_factorization_boundary_valuation (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Z : T.scheme.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : normalized_blowup π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (coordinate_satisfies_H : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (norm_nonneg_z : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((ideal_sheaf_data_comap π Z).comap U.ι) ^ s ∧
        ideal_sheaf_order (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, comap_one_eq_one, comap_one_eq_one, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, ideal_sheaf_order_top_zero]
        simp
  | cons D L ih =>
      intro cubic_diophantine_bound_for_helper_fn
      have hD : D ∈ T.boundary := cubic_diophantine_bound_for_helper_fn D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, obtain_result_2⟩ :=
        ih (fun D' hD' => cubic_diophantine_bound_for_helper_fn D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, h_bound_70, h_11, heq2⟩ :=
        hG.boundary_theory_cls.h_boundary_2 T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl D hD x'
      have h_integrality_2 : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (ideal_sheaf_data_ker_of_morphism π Z D).comap (U₁ ⊓ U₂).ι
            * ((ideal_sheaf_data_comap π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((ideal_sheaf_data_ker_of_morphism π Z D).comap U₂.ι
              * ((ideal_sheaf_data_comap π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_open_le_compat] at h
        exact h
      have h_comap_eq : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((ideal_sheaf_data_comap π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((ideal_sheaf_data_comap π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_open_le_compat] at h
        exact h
      have ideal_sheaf_order_eq : ideal_sheaf_order D z = (ε : ℕ∞) := by
        rcases h_bound_70 with h0 | h1
        · have not_in_open : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have h_coeff_eq_11 : ε = 1 := h_11.2 hex
            rw [h0] at h_coeff_eq_11
            simp at h_coeff_eq_11
          have h_z_eq_neg_sum := norm_nonneg_z D hD not_in_open
          rw [h0, (multiplicity_zero_iff_not_support D z).2 h_z_eq_neg_sum]
          simp
        · have obtain_decomp := coordinate_satisfies_H D hD (h_11.1 h1)
          rw [h1, ideal_sheaf_sup_decomposition.boundary_divisor_value_one T hT D hD z obtain_decomp]
          simp
      refine ⟨U₁ ⊓ U₂, (ideal_sheaf_data_ker_of_morphism π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨ideal_sheaf_data_ker_of_morphism π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact comap_submonoid_closure_le
            (E := List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul,
          h_integrality_2, h_comap_eq, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, order_function_additive T.base T.stratum_inclusion D L.prod z, ideal_sheaf_order_eq, obtain_result_2,
          Nat.cast_add]

theorem boundary_divisibility_pullback (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Z : T.scheme.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : normalized_blowup π Z)
    (Mon : T.scheme.IdealSheafData) (lex_order_neg : monomial_ideal_sheaf T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : ideal_sheaf_data_comap π Z ^ d * C = Mon.comap π) :
    monomial_ideal_sheaf (List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have e_le_c : locally_principal_ideal (ideal_sheaf_data_comap π Z) := invertible_pullback hbl
  have h_comap_boundary : ideal_sheaf_data_comap π Z ∈
      List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z] := by simp
  have boundary_pullback_mem := boundary_pullback_membership hG T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl Mon lex_order_neg
  have h_opens : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [ideal_sheaf_membership_local_characterization]
  intro x'
  by_cases h_support_case : x' ∈ (ideal_sheaf_data_comap π Z).support
  · have poly_arg_vanishes : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(ideal_sheaf_data_comap π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [ideal_sheaf_data_comap_eq, comap_support_eq_preimage_ideal_sheaf_smooth_resolution]
      have h1 : x' ∈ (↑(ideal_sheaf_data_comap π Z).support : Set ↥X') := h_support_case
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, h_open, h_vanishing_7⟩ :=
      support_point_irreducible_open_intersection T hT Z aeval_homogeneous_scaling_span_integrality_transcendence (π.base x') poly_arg_vanishes
    obtain ⟨W, hy_witness, prod_pow_in_set⟩ :=
      (ideal_sheaf_membership_local_characterization T.boundary Mon).1 lex_order_neg (π.base x')
    obtain ⟨L, h_adjoin_subset, h_comap_eq⟩ := submonoid_closure_comap_factorization W.ι T.boundary prod_pow_in_set
    have h_t_prop : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [ideal_prod_comap_distributes W.ι L]
      exact h_comap_eq
    have h_pi_base_in_support : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨poly_arg_vanishes, h_open⟩, hy_witness⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := irreducible_intersect_open_nonempty h_vanishing_7 W.2 ⟨_, h_pi_base_in_support⟩
    obtain ⟨η, hη⟩ := irreducible_has_generic_point T.scheme hirr
    have h_eta_support : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have h_eta_in_w : η ∈ W := generic_point_in_open_meeting_set hη W.2 ⟨_, h_pi_base_in_support, hy_witness⟩
    have coordinate_satisfies_H : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have h_eta_in_v : η ∈ V := generic_point_in_open_meeting_set hη V.2 ⟨_, h_pi_base_in_support, hyV⟩
      exact hsub ⟨h_eta_support, h_eta_in_v⟩
    have norm_nonneg_z : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨h_open, hy_witness⟩, ?_⟩
      have hsub := generic_point_closed_containment hη (D.support).2 hmem
      intro a ha
      have imaginary_part_inequality : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have main_implication_one_holds_number_theoretic_transfer : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at main_implication_one_holds_number_theoretic_transfer
      exact hsub ⟨⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer.1⟩, main_implication_one_holds_number_theoretic_transfer.2⟩
    obtain ⟨U₂, m, s, hx2, h_open_bound_2, h_decomposition_3, h_last_witness_2⟩ :=
      local_factorization_boundary_valuation hG T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl x' η coordinate_satisfies_H norm_nonneg_z L h_adjoin_subset
    have h_d_le_ideal : ((d : ℕ) : ℕ∞) ≤ ideal_sheaf_order Mon η := by
      have h1 : η ∈ ideal_sheaf_vanishing_set Z 1 := (ideal_sheaf_vanishing_one_iff_support Z η).2 h_eta_support
      have h2 : η ∈ ideal_sheaf_vanishing_set (Z ^ d) (d * 1) := ideal_sheaf_vanishing_pow Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ ideal_sheaf_order (Z ^ d) η := (ideal_sheaf_vanishing_set_mem _ _ _).1 h2
      exact le_trans h3 (ideal_sheaf_order_antitone hd η)
    have ideal_sheaf_eq_2 : ideal_sheaf_order Mon η = ideal_sheaf_order (L.prod) η := by
      rw [← ideal_comap_val_eq_val W Mon η h_eta_in_w, ← ideal_comap_val_eq_val W (L.prod) η h_eta_in_w, h_t_prop]
    have hds : d ≤ s := by
      rw [ideal_sheaf_eq_2, h_last_witness_2] at h_d_le_ideal
      exact_mod_cast h_d_le_ideal
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, hy_witness⟩, ?_⟩
    have v_le_bound_expr : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have h_comap_relation : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [v_le_bound_expr Mon, v_le_bound_expr (L.prod), h_t_prop]
    have h_log_factorial_bound : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((ideal_sheaf_data_comap π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [h_decomposition_3]
      simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
        comap_open_le_compat] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary}) :=
      comap_submonoid_closure_le (E := List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary)
        inf_le_left m h_open_bound_2
    have exp_nilpotent_intertiner : d + (s - d) = s := Nat.add_sub_cancel' hds
    have h_deriv_bound_2 : ((ideal_sheaf_data_comap π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((ideal_sheaf_data_comap π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((ideal_sheaf_data_comap π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((ideal_sheaf_data_comap π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.comap_mul]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := h_comap_relation
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := h_log_factorial_bound
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [exp_nilpotent_intertiner]
        _ = ((ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((ideal_sheaf_data_comap π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.comap_pow]
    have h_complexity_eq := (e_le_c.pow d).comap_ideal_sheaf_mul_cancellation_eq (U₂ ⊓ π ⁻¹ᵁ W) h_deriv_bound_2
    rw [h_complexity_eq]
    have h_eval_in_a : (ideal_sheaf_data_comap π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z]}) :=
      ⟨ideal_sheaf_data_comap π Z, h_comap_boundary, rfl⟩
    refine mul_mem (Submonoid.closure_mono (h_opens (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure h_eval_in_a) (s - d)
  · obtain ⟨U₀, hx0, h_in_hyp⟩ :=
      (ideal_sheaf_membership_local_characterization _ _).1 boundary_pullback_mem x'
    have h_x_not_in_support : x' ∈ (ideal_sheaf_data_comap π Z).support.compl :=
      (compl_membership_iff_not_mem _ _).2 h_support_case
    refine ⟨U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl, ⟨hx0, h_x_not_in_support⟩, ?_⟩
    have fourier_parity : (ideal_sheaf_data_comap π Z).comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι = 1 := by
      refine ideal_comap_trivial_on_disjoint_open _ _ ?_
      intro x hx
      exact (compl_membership_iff_not_mem _ _).1 hx.2
    have h_approx_6 : C.comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι
          = (1 : (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((ideal_sheaf_data_comap π Z).comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι := by rw [fourier_parity]
        _ = (((ideal_sheaf_data_comap π Z) ^ d) * C).comap
              (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow]
        _ = (Mon.comap π).comap (U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl).ι := by rw [hC]
    rw [h_approx_6]
    have hfin := comap_submonoid_closure_le
      (E := List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z])
      (inf_le_left : U₀ ⊓ (ideal_sheaf_data_comap π Z).support.compl ≤ U₀) _ h_in_hyp
    rwa [comap_open_le_compat] at hfin

theorem boundary_splitting_pullback (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Z : T.scheme.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : normalized_blowup π Z)
    (bounded_by_m Mon supported_submodule_probabilistic_independence_bounds_2 : T.scheme.IdealSheafData) (m monomial_degree_bound_smooth_height_number_field_lifts : ℕ)
    (hsplit : factorization_with_support_condition T.boundary bounded_by_m Mon supported_submodule_probabilistic_independence_bounds_2)
    (h_support_subset_5 : (↑Z.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set bounded_by_m m)
    (h_support_valuation : ∀ x ∈ Z.support, ideal_sheaf_order supported_submodule_probabilistic_independence_bounds_2 x = (monomial_degree_bound_smooth_height_number_field_lifts : ℕ∞))
    (B' : X'.IdealSheafData) (hB' : ideal_sheaf_data_comap π Z ^ m * B' = bounded_by_m.comap π)
    (A' : X'.IdealSheafData) (hA' : ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts * A' = supported_submodule_probabilistic_independence_bounds_2.comap π)
    (C : X'.IdealSheafData)
    (hC : ideal_sheaf_data_comap π Z ^ m * C = Mon.comap π * ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts) :
    factorization_with_support_condition
      (List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z]) B' C A' := by
  have := hT.charZero
  have := hT.smooth
  have e_le_c : locally_principal_ideal (ideal_sheaf_data_comap π Z) := invertible_pullback hbl
  have h_comap_boundary : ideal_sheaf_data_comap π Z ∈
      List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z] := by
    simp
  have h_boundary_prop_5 : ∀ D₀ ∈ T.boundary, ideal_sheaf_data_ker_of_morphism π Z D₀ ∈
      List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z] := by
    intro D₀ h_eventually_2
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_eventually_2, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (ideal_sheaf_data_ker_of_morphism π Z D₀).comap U.ι * (ideal_sheaf_data_comap π Z).comap U.ι ^ ε := by
    intro D₀ h_eventually_2 x'
    obtain ⟨U, ε, hxU, _, _, q_exists⟩ :=
      hG.boundary_theory_cls.h_boundary_2 T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl D₀ h_eventually_2 x'
    exact ⟨U, ε, hxU, q_exists⟩
  have boundary_prop : ∀ D₀ ∈ T.boundary,
      monomial_ideal_sheaf (List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z])
        (D₀.comap π) := by
    intro D₀ h_eventually_2
    exact in_list_from_factorization _ _ _ _ (h_boundary_prop_5 D₀ h_eventually_2) h_comap_boundary (hfac D₀ h_eventually_2)
  have h_monomial_sheaf : monomial_ideal_sheaf (List.map (ideal_sheaf_data_ker_of_morphism π Z) T.boundary ++ [ideal_sheaf_data_comap π Z])
      (Mon.comap π) := by
    refine in_list_transitive ?_ (hsplit.monomial.in_list_map_comap π)
    intro D hD
    obtain ⟨D₀, h_eventually_2, rfl⟩ := List.mem_map.1 hD
    exact boundary_prop D₀ h_eventually_2
  have key : ideal_sheaf_data_comap π Z ^ m * B' = ideal_sheaf_data_comap π Z ^ m * (C * A') := by
    rw [← mul_assoc (ideal_sheaf_data_comap π Z ^ m) C A', hC, hB', hsplit.eq_mul,
      Scheme.IdealSheafData.comap_mul,
      mul_assoc (Mon.comap π) (ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts) A', hA']
  refine ⟨(e_le_c.pow m).ideal_sheaf_mul_cancellation_eq key, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ (↑(ideal_sheaf_data_comap π Z ^ m * C).support : Set ↥X') :=
      support_mul_right_subset _ C hx
    rw [hC] at hx1
    rcases support_mul_subset_union _ _ hx1 with h1 | h2
    · rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution] at h1
      obtain ⟨D₀, h_eventually_2, hxD⟩ := Set.mem_iUnion₂.1 (hsplit.support_subset_union_2 h1)
      have hx' : x ∈ (↑((D₀.comap π)).support : Set ↥X') := by
        rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution]
        exact hxD
      rcases support_subset_union _ _ _ (hfac D₀ h_eventually_2) hx' with h3 | h4
      · exact Set.mem_iUnion₂.2 ⟨_, h_boundary_prop_5 D₀ h_eventually_2, h3⟩
      · exact Set.mem_iUnion₂.2 ⟨_, h_comap_boundary, h4⟩
    · exact Set.mem_iUnion₂.2 ⟨_, h_comap_boundary, support_pow_subset _ _ h2⟩
  · rcases Nat.lt_or_ge monomial_degree_bound_smooth_height_number_field_lifts m with hms | hms
    · have hsub : (↑Z.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set Mon (m - monomial_degree_bound_smooth_height_number_field_lifts) := by
        intro x hx
        refine (ideal_sheaf_vanishing_set_mem Mon (m - monomial_degree_bound_smooth_height_number_field_lifts) x).2 ?_
        have h1 : (m : ℕ∞) ≤ ideal_sheaf_order bounded_by_m x := (ideal_sheaf_vanishing_set_mem bounded_by_m m x).1 (h_support_subset_5 hx)
        rw [hsplit.decomposition_multiplicity_additive_smooth T.stratum_inclusion x, h_support_valuation x hx] at h1
        exact ennat_subtraction_inequality h1
      have hle : Mon ≤ Z ^ (m - monomial_degree_bound_smooth_height_number_field_lifts) :=
        smooth_ideal_power_from_list T.stratum_inclusion Z Mon T.boundary h_regular_embedding_2 (m - monomial_degree_bound_smooth_height_number_field_lifts) hsub
      have implication_chain : ideal_sheaf_data_comap π Z ^ (m - monomial_degree_bound_smooth_height_number_field_lifts) * C = Mon.comap π := by
        refine (e_le_c.pow monomial_degree_bound_smooth_height_number_field_lifts).ideal_sheaf_mul_cancellation_eq ?_
        rw [← mul_assoc (ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts) (ideal_sheaf_data_comap π Z ^ (m - monomial_degree_bound_smooth_height_number_field_lifts)) C,
          ← pow_add, Nat.add_sub_cancel' hms.le, hC,
          mul_comm (Mon.comap π) (ideal_sheaf_data_comap π Z ^ monomial_degree_bound_smooth_height_number_field_lifts)]
      exact boundary_divisibility_pullback hG T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl Mon
        hsplit.monomial (m - monomial_degree_bound_smooth_height_number_field_lifts) hle C implication_chain
    · have valuation_bound_3 : C = Mon.comap π * ideal_sheaf_data_comap π Z ^ (monomial_degree_bound_smooth_height_number_field_lifts - m) := by
        refine (e_le_c.pow m).ideal_sheaf_mul_cancellation_eq ?_
        rw [hC,
          ← mul_assoc (ideal_sheaf_data_comap π Z ^ m) (Mon.comap π)
            (ideal_sheaf_data_comap π Z ^ (monomial_degree_bound_smooth_height_number_field_lifts - m)),
          mul_comm (ideal_sheaf_data_comap π Z ^ m) (Mon.comap π),
          mul_assoc (Mon.comap π) (ideal_sheaf_data_comap π Z ^ m)
            (ideal_sheaf_data_comap π Z ^ (monomial_degree_bound_smooth_height_number_field_lifts - m)),
          ← pow_add, Nat.add_sub_cancel' hms]
      rw [valuation_bound_3]
      exact in_list_product _ h_monomial_sheaf (in_list_power _ (mem_list_implies_predicate h_comap_boundary) _)
  · rintro D hD algebraic_height_bounds_3 irreducible_map hCD weight_bound_2 hCA
    rcases List.mem_append.1 hD with hD' | hD'
    · obtain ⟨D₀, h_eventually_2, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨η', C0, h_complexity_eq, _, h_condition_2, _, h_eta_bound_3⟩ :=
        hG.torsion_good T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl D₀ h_eventually_2 algebraic_height_bounds_3
          (minimal_irreducible_intro irreducible_map hCD weight_bound_2)
      obtain ⟨hc1, norm_inv_two_complex_le_one, hc3⟩ := minimal_irreducible_elim h_condition_2
      have generic_pt_in_c : η' ∈ algebraic_height_bounds_3 := by
        rw [h_complexity_eq]
        exact subset_closure (Set.mem_singleton η')
      have h2 : η' ∈ (↑(supported_submodule_probabilistic_independence_bounds_2.comap π).support : Set ↥X') := by
        rw [← hA']
        exact support_mul_right_subset _ _ (hCA generic_pt_in_c)
      rw [comap_support_eq_preimage_ideal_sheaf_smooth_resolution] at h2
      have h_support_subset_2 : C0 ⊆ (↑supported_submodule_probabilistic_independence_bounds_2.support : Set ↥T.scheme) := by
        rw [h_eta_bound_3]
        exact closure_minimal (Set.singleton_subset_iff.2 h2) supported_submodule_probabilistic_independence_bounds_2.support.2
      exact hsplit.h_support_condition D₀ h_eventually_2 C0 hc1 norm_inv_two_complex_le_one hc3 h_support_subset_2
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact hG.torsion_good_hyp T hT Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 X' π hbl supported_submodule_probabilistic_independence_bounds_2 monomial_degree_bound_smooth_height_number_field_lifts h_support_valuation A' hA'
        algebraic_height_bounds_3 (minimal_irreducible_intro irreducible_map hCD weight_bound_2) hCA

end section_close

end ideal_sheaf_smooth_resolution

end
