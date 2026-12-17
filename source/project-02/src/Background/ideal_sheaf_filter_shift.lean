import Mathlib
import Background.smooth_subscheme_covering
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}} {k : Type u} [Field k]

noncomputable def filter_non_top_ideals_ideal_sheaf_smooth_resolution (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem filter_nontrivial_nil : filter_non_top_ideals_ideal_sheaf_smooth_resolution ([] : List X.IdealSheafData) = [] := rfl

private theorem filter_nontrivial_cons_ne_top (D : X.IdealSheafData) (T : List X.IdealSheafData)
    (h : D ≠ ⊤) : filter_non_top_ideals_ideal_sheaf_smooth_resolution (D :: T) = D :: filter_non_top_ideals_ideal_sheaf_smooth_resolution T := by
  simp [filter_non_top_ideals_ideal_sheaf_smooth_resolution, h]

private theorem filter_nontrivial_cons_top (T : List X.IdealSheafData) :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution ((⊤ : X.IdealSheafData) :: T) = filter_non_top_ideals_ideal_sheaf_smooth_resolution T := by
  simp [filter_non_top_ideals_ideal_sheaf_smooth_resolution]

private theorem filter_nontrivial_mem_of_mem {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : D ∈ filter_non_top_ideals_ideal_sheaf_smooth_resolution E) : D ∈ E := by
  simp only [filter_non_top_ideals_ideal_sheaf_smooth_resolution, List.mem_filter] at h
  exact h.1

private theorem filter_nontrivial_mem_of_ne_top {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (hD : D ∈ E) (h : D ≠ ⊤) : D ∈ filter_non_top_ideals_ideal_sheaf_smooth_resolution E := by
  simp only [filter_non_top_ideals_ideal_sheaf_smooth_resolution, List.mem_filter]
  exact ⟨hD, by simpa using h⟩

private def shift_nat_zero_at_zero (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i

private def shift_nat_succ_at_zero (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i + 1

private theorem filter_nontrivial_injective_embedding (n : ℕ) :
    ∀ (E E' : List X.IdealSheafData),
    E.length + E'.length ≤ n → filter_non_top_ideals_ideal_sheaf_smooth_resolution E' = filter_non_top_ideals_ideal_sheaf_smooth_resolution E →
    ∃ g : ℕ → ℕ,
      (∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?) ∧
      (∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
        g i = g j → i = j) := by
  induction n with
  | zero =>
    intro E E' hlen _
    have h0 : E'.length = 0 := by omega
    exact ⟨id, fun i hi _ => absurd hi (by omega), fun i j hi _ _ _ _ => absurd hi (by omega)⟩
  | succ n ih =>
    intro E E' hlen h_len_eq_2
    cases E' with
    | nil =>
      exact ⟨id, fun i hi _ => absurd hi (by simp), fun i j hi _ _ _ _ => absurd hi (by simp)⟩
    | cons D T' =>
      by_cases hD : D = ⊤
      · subst hD
        rw [filter_nontrivial_cons_top] at h_len_eq_2
        have hlen' : E.length + T'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨g₀, h1, h2⟩ := ih E T' hlen' h_len_eq_2
        refine ⟨shift_nat_zero_at_zero g₀, ?_, ?_⟩
        · intro i hi kernel_nonzero
          cases i with
          | zero => simp at kernel_nonzero
          | succ i =>
            simp only [List.getElem?_cons_succ] at kernel_nonzero
            simp only [List.length_cons] at hi
            simp only [shift_nat_zero_at_zero, List.getElem?_cons_succ]
            exact h1 i (by omega) kernel_nonzero
        · intro i j hi hj hni hnj hgij
          cases i with
          | zero => simp at hni
          | succ i =>
            cases j with
            | zero => simp at hnj
            | succ j =>
              have e1 : shift_nat_zero_at_zero g₀ (i + 1) = g₀ i := rfl
              have e2 : shift_nat_zero_at_zero g₀ (j + 1) = g₀ j := rfl
              have hij : g₀ i = g₀ j := by omega
              simp only [List.getElem?_cons_succ] at hni hnj
              simp only [List.length_cons] at hi hj
              have := h2 i j (by omega) (by omega) hni hnj hij
              omega
      · rw [filter_nontrivial_cons_ne_top D T' hD] at h_len_eq_2
        cases E with
        | nil =>
          rw [filter_nontrivial_nil] at h_len_eq_2
          exact absurd h_len_eq_2 (List.cons_ne_nil _ _)
        | cons C T =>
          by_cases hC : C = ⊤
          · subst hC
            rw [filter_nontrivial_cons_top] at h_len_eq_2
            have hlen' : T.length + (D :: T').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have smooth_resol_filter_eq : filter_non_top_ideals_ideal_sheaf_smooth_resolution (D :: T') = filter_non_top_ideals_ideal_sheaf_smooth_resolution T := by
              rw [filter_nontrivial_cons_ne_top D T' hD]
              exact h_len_eq_2
            obtain ⟨g₀, h1, h2⟩ := ih T (D :: T') hlen' smooth_resol_filter_eq
            refine ⟨fun i => g₀ i + 1, ?_, ?_⟩
            · intro i hi kernel_nonzero
              obtain ⟨ha, hb⟩ := h1 i hi kernel_nonzero
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simpa using hb
            · intro i j hi hj hni hnj hgij
              have h_g_eq : g₀ i + 1 = g₀ j + 1 := hgij
              exact h2 i j hi hj hni hnj (by omega)
          · rw [filter_nontrivial_cons_ne_top C T hC] at h_len_eq_2
            simp only [List.cons.injEq] at h_len_eq_2
            obtain ⟨h_irred_poly, h_indep_family⟩ := h_len_eq_2
            have hlen' : T.length + T'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨g₀, h1, h2⟩ := ih T T' hlen' h_indep_family
            refine ⟨shift_nat_succ_at_zero g₀, ?_, ?_⟩
            · intro i hi kernel_nonzero
              cases i with
              | zero =>
                simp only [shift_nat_succ_at_zero]
                refine ⟨by simp, ?_⟩
                simp [h_irred_poly]
              | succ i =>
                simp only [List.getElem?_cons_succ] at kernel_nonzero
                simp only [List.length_cons] at hi
                obtain ⟨ha, hb⟩ := h1 i (by omega) kernel_nonzero
                simp only [shift_nat_succ_at_zero, List.getElem?_cons_succ]
                exact ⟨by simp only [List.length_cons]; omega, hb⟩
            · intro i j hi hj hni hnj hgij
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have e1 : shift_nat_succ_at_zero g₀ 0 = 0 := rfl
                  have e2 : shift_nat_succ_at_zero g₀ (j + 1) = g₀ j + 1 := rfl
                  omega
              | succ i =>
                cases j with
                | zero =>
                  have e1 : shift_nat_succ_at_zero g₀ 0 = 0 := rfl
                  have e2 : shift_nat_succ_at_zero g₀ (i + 1) = g₀ i + 1 := rfl
                  omega
                | succ j =>
                  have e1 : shift_nat_succ_at_zero g₀ (i + 1) = g₀ i + 1 := rfl
                  have e2 : shift_nat_succ_at_zero g₀ (j + 1) = g₀ j + 1 := rfl
                  have hij : g₀ i = g₀ j := by omega
                  simp only [List.getElem?_cons_succ] at hni hnj
                  simp only [List.length_cons] at hi hj
                  have := h2 i j (by omega) (by omega) hni hnj hij
                  omega

open Classical in
private def reindex_coloring {m : ℕ} (E' : List X.IdealSheafData) (a : ℕ → Option (Fin m))
    (g : ℕ → ℕ) : ℕ → Option (Fin m) :=
  fun i => if E'[i]? = some ⊤ then none else a (g i)

private theorem reindex_coloring_top_is_none {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? = some ⊤) :
    reindex_coloring E' a g i = none := by
  simp [reindex_coloring, h]

private theorem reindex_coloring_non_top_is_a_g {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? ≠ some ⊤) :
    reindex_coloring E' a g i = a (g i) := by
  simp [reindex_coloring, h]

private theorem reindex_coloring_preserves_properties {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (E E' : List X.IdealSheafData) (a : ℕ → Option (Fin m)) (g : ℕ → ℕ)
    (hg1 : ∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?)
    (hg2 : ∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
      g i = g j → i = j)
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → ideal_sheaf_data_restrict E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      ideal_sheaf_data_restrict E[i] U = c.pullback_ideal {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        reindex_coloring E' a g i = some t → reindex_coloring E' a g j = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < E'.length), reindex_coloring E' a g i = none →
        ideal_sheaf_data_restrict E'[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < E'.length) (t : Fin m), reindex_coloring E' a g i = some t →
        ideal_sheaf_data_restrict E'[i] U = c.pullback_ideal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    have hni : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [reindex_coloring_top_is_none E' a g i hc] at hti
      simp at hti
    have hnj : E'[j]? ≠ some ⊤ := by
      intro hc
      rw [reindex_coloring_top_is_none E' a g j hc] at main_theorem_conjugation_vanishing
      simp at main_theorem_conjugation_vanishing
    rw [reindex_coloring_non_top_is_a_g E' a g i hni] at hti
    rw [reindex_coloring_non_top_is_a_g E' a g j hnj] at main_theorem_conjugation_vanishing
    obtain ⟨hgi, -⟩ := hg1 i hi hni
    obtain ⟨h_gj_eq_zero, -⟩ := hg1 j hj hnj
    exact hg2 i j hi hj hni hnj (hinj (g i) hgi (g j) h_gj_eq_zero t hti main_theorem_conjugation_vanishing)
  · intro i hi hn
    by_cases hc : E'[i]? = some ⊤
    · have he : E'[i] = ⊤ := by
        rw [List.getElem?_eq_getElem hi] at hc
        exact Option.some_inj.mp hc
      rw [he]
      exact Scheme.IdealSheafData.comap_top U.ι
    · rw [reindex_coloring_non_top_is_a_g E' a g i hc] at hn
      obtain ⟨hgi, hb⟩ := hg1 i hi hc
      have he : E[g i] = E'[i] := by
        rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
        exact Option.some_inj.mp hb
      rw [← he]
      exact hnone (g i) hgi hn
  · intro i hi t hti
    have hc : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [reindex_coloring_top_is_none E' a g i hc] at hti
      simp at hti
    rw [reindex_coloring_non_top_is_a_g E' a g i hc] at hti
    obtain ⟨hgi, hb⟩ := hg1 i hi hc
    have he : E[g i] = E'[i] := by
      rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
      exact Option.some_inj.mp hb
    rw [← he]
    exact hsome (g i) hgi t hti

theorem smooth_top_satisfies_property (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] :
    ideal_sheaf_smooth_over_field p (⊤ : X.IdealSheafData) := by
  refine ideal_sheaf_data_property_from_local_condition (p := p) ⊤ ?_
  intro x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p x
  exact ⟨U, hxU, m, c, Or.inl (Scheme.IdealSheafData.comap_top U.ι)⟩

theorem property_invariant_under_filter_nontrivial (p : X ⟶ Spec (CommRingCat.of k))
    (E E' : List X.IdealSheafData) (h : filter_non_top_ideals_ideal_sheaf_smooth_resolution E = filter_non_top_ideals_ideal_sheaf_smooth_resolution E') (x : X)
    (hE : locally_split_by_chart p E x) : locally_split_by_chart p E' x := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hE.elim_2
  obtain ⟨g, hg1, hg2⟩ :=
    filter_nontrivial_injective_embedding (E.length + E'.length) E E' le_rfl h.symm
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := reindex_coloring_preserves_properties c E E' a g hg1 hg2 hinj hnone hsome
  exact intro_2 ⟨U, hxU, m, c, reindex_coloring E' a g, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩

theorem smooth_property_invariant_under_filter (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E E' : List X.IdealSheafData)
    (h : filter_non_top_ideals_ideal_sheaf_smooth_resolution E = filter_non_top_ideals_ideal_sheaf_smooth_resolution E') (hE : tale_covering_condition p E) :
    tale_covering_condition p E' := by
  rw [tale_covering_condition_iff] at hE ⊢
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, hpos⟩ := hE
  refine ⟨?_, fun x => property_invariant_under_filter_nontrivial p E E' h x (hpos x)⟩
  intro D hD
  by_cases h_diff_det : D = ⊤
  · rw [h_diff_det]
    exact smooth_top_satisfies_property p
  · have h1 : D ∈ filter_non_top_ideals_ideal_sheaf_smooth_resolution E' := filter_nontrivial_mem_of_ne_top hD h_diff_det
    rw [← h] at h1
    exact aeval_homogeneous_scaling_span_integrality_transcendence D (filter_nontrivial_mem_of_mem h1)

theorem relative_property_invariant_under_filter (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E E' : List X.IdealSheafData)
    (h : filter_non_top_ideals_ideal_sheaf_smooth_resolution E = filter_non_top_ideals_ideal_sheaf_smooth_resolution E') (hE : locally_generated_by_chart p Z E) :
    locally_generated_by_chart p Z E' := by
  obtain ⟨g, hg1, hg2⟩ :=
    filter_nontrivial_injective_embedding (E.length + E'.length) E E' le_rfl h.symm
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, morphism_evaluation_at_points⟩ := hE.elim_2 hx
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := reindex_coloring_preserves_properties c E E' a g hg1 hg2 hinj hnone hsome
  exact ⟨U, hxU, m, c, reindex_coloring E' a g, S, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, morphism_evaluation_at_points⟩

end ideal_sheaf_smooth_resolution
