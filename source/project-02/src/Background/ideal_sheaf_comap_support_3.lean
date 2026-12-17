import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.chart_restrict_ideal
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_ideal_trivial_outside_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    Z.comap (V.ι ≫ π) = ⊤ := by
  refine comap_top_of_disjoint_support _ Z fun x => ?_
  show π.base x.1 ∉ Z.support
  exact hV x.2

private theorem comap_ideal_sheaf_data_restrict {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) (W : X.Opens) :
    ideal_sheaf_data_restrict (D.comap π) (π ⁻¹ᵁ W) = (ideal_sheaf_data_restrict D W).comap (π ∣_ W) := by
  rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

private theorem boundary_length_formula {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length = E.length + 1 := by
  simp

private theorem map_append_singleton_nth_element {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (i : ℕ) (hi : i < E.length)
    {h : i < (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length} :
    (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z])[i]'h
      = ideal_sheaf_data_ker_of_morphism π Z (E[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi)]
  simp

private theorem list_index_out_of_range_is_last {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData)
    {h : E.length < (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length} :
    (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z])[E.length]'h
      = ideal_sheaf_data_comap π Z := by
  rw [List.getElem_append_right (by simp)]
  simp

theorem restriction_is_iso_off_support {X X₁ : Scheme.{u}} {π : X₁ ⟶ X}
    {Z : X.IdealSheafData} (hπ : normalized_blowup π Z) (W : X.Opens)
    (hW : ∀ x : X, x ∈ W → x ∉ Z.support) :
    IsIso (π ∣_ W) := by
  have h1 := hπ.restrict_embedding_to_smaller_subalgebra W
  have h2 : Z.comap (Scheme.Opens.ι W) = ⊤ := by
    refine comap_top_of_disjoint_support _ Z fun x => ?_
    show x.1 ∉ Z.support
    exact hW x.1 x.2
  rw [h2] at h1
  exact h1.is_iso_of_top_admissible

theorem comap_eq_on_compl_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) V = ideal_sheaf_data_restrict (D.comap π) V := by
  have := quasi_compact_colon_ideal_open π Z D V
  have morphism_evaluation_at_points : Z.comap (V.ι ≫ π) = ⊤ := comap_ideal_trivial_outside_support π Z V hV
  rw [pushforward_restrict_open π Z D V, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp]
  refine Scheme.IdealSheafData.ext ?_
  funext W
  exact pushforward_colon_ideal_eq_of_unit (V.ι ≫ π) Z D W 1 (by simp [morphism_evaluation_at_points]) isUnit_one

theorem comap_eq_pointwise_off_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (V : X₁.Opens) (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) V = ideal_sheaf_data_restrict (D.comap π) V := by
  refine comap_eq_on_compl_support π Z D V ?_
  intro x hx
  exact hV x hx

theorem modified_sheaf_is_top_off_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) V = ⊤ := by
  rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_comap_eq, ← Scheme.IdealSheafData.comap_comp]
  exact comap_ideal_trivial_outside_support π Z V hV

theorem modified_sheaf_is_top_pointwise_off_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens)
    (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) V = ⊤ := by
  refine modified_sheaf_is_top_off_support π Z V ?_
  intro x hx
  exact hV x hx

theorem property_holds_at_support_point {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : normalized_blowup π Z)
    (h_pow_le_e : locally_generated_by_chart p Z E) (x₁ : X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    locally_split_by_chart (π ≫ p) (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]) x₁ := by
  classical
  have h_quasi_compact_10 : ∀ D : X.IdealSheafData, QuasiCompact (complement_support_inclusion_morphism π Z D) :=
    fun D => quasi_compact_ideal_sheaf_subscheme π Z D
  unfold locally_generated_by_chart at h_pow_le_e
  obtain ⟨U, hxU, m, c, a, S, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication, hZU⟩ := h_pow_le_e _ hx₁
  have vec_in_lifted_ideal : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hs, x_in_domain⟩ := chosen_lifted_charts_cover π c S hπ hZU x₁ vec_in_lifted_ideal
  set B := choose_lifted_chart π c S hπ hZU s hs with b_def
  have hlen : (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length = E.length + 1 :=
    boundary_length_formula π Z E
  unfold locally_split_by_chart
  refine ⟨B.domain, x_in_domain, m, B.local_deriv_bound,
    fun i => if i = E.length then some s else if a i = some s then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    have h_inv_bound_2 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have a_eq_some : (if j = E.length then some s else if a j = some s then none else a j) = some t :=
      main_theorem_conjugation_vanishing
    rw [hlen] at hi hj
    by_cases h_lt_length_2 : i = E.length
    · by_cases h_j_le_e : j = E.length
      · rw [h_lt_length_2, h_j_le_e]
      · exfalso
        rw [if_pos h_lt_length_2] at h_inv_bound_2
        rw [if_neg h_j_le_e] at a_eq_some
        have height_one_spectrum_of_maximal : s = t := Option.some.inj h_inv_bound_2
        by_cases haj : a j = some s
        · rw [if_pos haj] at a_eq_some
          simp at a_eq_some
        · rw [if_neg haj] at a_eq_some
          exact haj (by rw [a_eq_some, ← height_one_spectrum_of_maximal])
    · by_cases h_j_le_e : j = E.length
      · exfalso
        rw [if_pos h_j_le_e] at a_eq_some
        rw [if_neg h_lt_length_2] at h_inv_bound_2
        have height_one_spectrum_of_maximal : s = t := Option.some.inj a_eq_some
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_inv_bound_2
          simp at h_inv_bound_2
        · rw [if_neg hai] at h_inv_bound_2
          exact hai (by rw [h_inv_bound_2, ← height_one_spectrum_of_maximal])
      · rw [if_neg h_lt_length_2] at h_inv_bound_2
        rw [if_neg h_j_le_e] at a_eq_some
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_inv_bound_2
          simp at h_inv_bound_2
        · rw [if_neg hai] at h_inv_bound_2
          by_cases haj : a j = some s
          · rw [if_pos haj] at a_eq_some
            simp at a_eq_some
          · rw [if_neg haj] at a_eq_some
            exact imaginary_part_inequality i (by omega) j (by omega) t h_inv_bound_2 a_eq_some
  · intro i h hnone
    have h_twisted_none : (if i = E.length then some s else if a i = some s then none else a i) = none :=
      hnone
    have h_factorization_11 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_length_2 : i = E.length
    · rw [if_pos h_lt_length_2] at h_twisted_none
      simp at h_twisted_none
    · have hi : i < E.length := by omega
      rw [map_append_singleton_nth_element π Z E             i hi]
      rw [if_neg h_lt_length_2] at h_twisted_none
      by_cases hai : a i = some s
      · have hD := analytic_equiv_property_implication i hi s hai
        have hres := lifted_chart_data.ideal_sheaf_map_domain_ite B Z (E[i]'hi) hs hZU s hD
        simpa using hres
      · rw [if_neg hai] at h_twisted_none
        exact lifted_chart_data.ideal_sheaf_map_domain_top_hypothesis       B Z (E[i]'hi) (main_implication_one_holds_number_theoretic_transfer i hi h_twisted_none)
  · intro i h t hti
    have h_inv_bound_2 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have h_factorization_11 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_length_2 : i = E.length
    · subst h_lt_length_2
      rw [list_index_out_of_range_is_last π Z E]
      have height_one_spectrum_of_maximal : s = t := by simpa using h_inv_bound_2
      rw [← height_one_spectrum_of_maximal]
      exact lifted_chart_data.comap_domain_singleton B Z hs hZU
    · have hi : i < E.length := by omega
      rw [map_append_singleton_nth_element π Z E             i hi]
      rw [if_neg h_lt_length_2] at h_inv_bound_2
      by_cases hai : a i = some s
      · rw [if_pos hai] at h_inv_bound_2
        simp at h_inv_bound_2
      · rw [if_neg hai] at h_inv_bound_2
        have hD := analytic_equiv_property_implication i hi t h_inv_bound_2
        have height_one_spectrum_of_maximal : t ≠ s := by
          intro hh
          exact hai (by rw [h_inv_bound_2, hh])
        rw [lifted_chart_data.ideal_sheaf_map_domain_ite         B Z (E[i]'hi) hs hZU t hD,
          if_neg height_one_spectrum_of_maximal]

theorem property_holds_off_support {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : normalized_blowup π Z)
    (hE : tale_covering_condition p E) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    locally_split_by_chart (π ≫ p) (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]) x₁ := by
  classical
  have h_quasi_compact_10 : ∀ D : X.IdealSheafData, QuasiCompact (complement_support_inclusion_morphism π Z D) :=
    fun D => quasi_compact_ideal_sheaf_subscheme π Z D
  rw [tale_covering_condition_iff] at hE
  obtain ⟨h_e_pos, hEpos⟩ := hE
  have hpos := hEpos (π.base x₁)
  unfold locally_split_by_chart at hpos
  obtain ⟨U, hxU, m, c, a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication⟩ := hpos
  have hWU : U ⊓ Z.support.compl ≤ U := inf_le_left
  have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl)) :=
    restriction_is_iso_off_support hπ (U ⊓ Z.support.compl) (fun x hx => hx.2)
  have hxW : π.base x₁ ∈ U ⊓ Z.support.compl := ⟨hxU, hx₁⟩
  have h_approx_bound_11 : (π ⁻¹ᵁ (U ⊓ Z.support.compl)) ≤ π ⁻¹ᵁ Z.support.compl := fun x hx => hx.2
  have hcs : ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.restrict_embedding_to_smaller_subalgebra hWU).map) ≫ affine_space_structure_morphism k m
      = (π ⁻¹ᵁ (U ⊓ Z.support.compl)).ι ≫ (π ≫ p) := by
    rw [Category.assoc, (c.restrict_embedding_to_smaller_subalgebra hWU).tale_chart_commute, ← Category.assoc, morphismRestrict_ι,
      Category.assoc]
  have het : Etale ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.restrict_embedding_to_smaller_subalgebra hWU).map) := by
    have : IsIso (π ∣_ (U ⊓ Z.support.compl)) := hiso
    have : Etale (c.restrict_embedding_to_smaller_subalgebra hWU).map := (c.restrict_embedding_to_smaller_subalgebra hWU).etale_map
    infer_instance
  have hlen : (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length = E.length + 1 :=
    boundary_length_formula π Z E
  unfold locally_split_by_chart
  refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl), hxW, m,
    ⟨(π ∣_ (U ⊓ Z.support.compl)) ≫ (c.restrict_embedding_to_smaller_subalgebra hWU).map, hcs, het⟩,
    fun i => if i = E.length then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    have h_inv_bound_2 : (if i = E.length then none else a i) = some t := hti
    have a_eq_some : (if j = E.length then none else a j) = some t := main_theorem_conjugation_vanishing
    rw [hlen] at hi hj
    have h_lt_length_2 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_inv_bound_2
      simp at h_inv_bound_2
    have h_j_le_e : j ≠ E.length := by
      intro hh
      rw [if_pos hh] at a_eq_some
      simp at a_eq_some
    rw [if_neg h_lt_length_2] at h_inv_bound_2
    rw [if_neg h_j_le_e] at a_eq_some
    exact imaginary_part_inequality i (by omega) j (by omega) t h_inv_bound_2 a_eq_some
  · intro i h hnone
    have h_factorization_11 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_length_2 : i = E.length
    · subst h_lt_length_2
      rw [list_index_out_of_range_is_last π Z E]
      exact modified_sheaf_is_top_off_support π Z _ h_approx_bound_11
    · have hi : i < E.length := by omega
      have h_twisted_none : (if i = E.length then none else a i) = none := hnone
      rw [if_neg h_lt_length_2] at h_twisted_none
      rw [map_append_singleton_nth_element π Z E             i hi,
        comap_eq_on_compl_support                     π Z (E[i]'hi) _ h_approx_bound_11,
        comap_ideal_sheaf_data_restrict                     π (E[i]'hi) (U ⊓ Z.support.compl),
        section_top_restriction_top (E[i]'hi)           hWU (main_implication_one_holds_number_theoretic_transfer i hi h_twisted_none)]
      exact Scheme.IdealSheafData.comap_top _
  · intro i h t hti
    have h_inv_bound_2 : (if i = E.length then none else a i) = some t := hti
    have h_factorization_11 : i < E.length + 1 := by rw [hlen] at h; exact h
    have h_lt_length_2 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_inv_bound_2
      simp at h_inv_bound_2
    have hi : i < E.length := by omega
    rw [if_neg h_lt_length_2] at h_inv_bound_2
    rw [map_append_singleton_nth_element π Z E i hi,
      comap_eq_on_compl_support π Z (E[i]'hi) _ h_approx_bound_11,
      comap_ideal_sheaf_data_restrict π (E[i]'hi) (U ⊓ Z.support.compl),
      section_restriction_compat hWU c (E[i]'hi) {t} (analytic_equiv_property_implication i hi t h_inv_bound_2)]
    simp only [tale_chart_data.pullback_ideal_eq]
    exact (Scheme.IdealSheafData.comap_comp ..).symm

theorem well_ordering_preserved_under_comap {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hπ : normalized_blowup π Z) (hE : tale_covering_condition p E)
    (h_pow_le_e : locally_generated_by_chart p Z E) :
    tale_covering_condition (π ≫ p) (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]) := by
  classical
  have hat : ∀ x₁ : X₁,
      locally_split_by_chart (π ≫ p) (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]) x₁ := by
    intro x₁
    by_cases hx : π.base x₁ ∈ Z.support
    · exact property_holds_at_support_point p π Z E hπ h_pow_le_e x₁ hx
    · exact property_holds_off_support p π Z E hπ hE x₁ hx
  rw [tale_covering_condition_iff]
  refine ⟨?_, hat⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine ideal_sheaf_data_property_from_local_condition _ fun x₁ => ?_
  have hx := hat x₁
  unfold locally_split_by_chart at hx
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hx
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none => exact Or.inl (h2 i hi hai)
  | some t => exact Or.inr ⟨t, h3 i hi t hai⟩

theorem well_ordering_cons_preserved_under_comap {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (H : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : normalized_blowup π Z)
    (hE : tale_covering_condition p (H :: E)) (h_pow_le_e : locally_generated_by_chart p Z (H :: E)) :
    tale_covering_condition (π ≫ p)
      (ideal_sheaf_data_ker_of_morphism π Z H :: (E.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z])) :=
  well_ordering_preserved_under_comap p π Z (H :: E) hπ hE h_pow_le_e

end ideal_sheaf_smooth_resolution

end
