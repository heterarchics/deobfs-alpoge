import Mathlib
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem chart_map_compatibility {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (V : U.toScheme.Opens) :
    (V.ι ≫ c.map) ≫ affine_space_structure_morphism k m = V.ι ≫ (U.ι ≫ p) := by
  rw [Category.assoc, c.tale_chart_commute]

private theorem chart_map_etale {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (V : U.toScheme.Opens) :
    AlgebraicGeometry.Etale (V.ι ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.etale_map
  infer_instance

def tale_chart_data.chart_restrict_ideal_sheaf_smooth_resolution_2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (V : U.toScheme.Opens) : tale_chart_data (U.ι ≫ p) V m where
  map := V.ι ≫ c.map
  tale_chart_commute := chart_map_compatibility c V
  etale_map := chart_map_etale c V

@[simp]
theorem tale_chart_data.chart_restrict_map_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (V : U.toScheme.Opens) :
    (c.chart_restrict_ideal_sheaf_smooth_resolution_2 V).map = V.ι ≫ c.map := rfl

theorem tale_chart_data.chart_restrict_index_commute {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (V : U.toScheme.Opens) (T : Finset (Fin m)) :
    ideal_sheaf_data_restrict (c.pullback_ideal T) V = (c.chart_restrict_ideal_sheaf_smooth_resolution_2 V).pullback_ideal T := by
  simp only [ideal_sheaf_data_restrict_eq_comap, tale_chart_data.pullback_ideal_eq, tale_chart_data.chart_restrict_map_eq,
    Scheme.IdealSheafData.comap_comp]

theorem tale_chart_data.chart_restrict_ideal_span {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (T : Finset (Fin m)) :
    (c.pullback_ideal T).ideal ⟨V, hV⟩ = Ideal.span ((c.chart_restrict_ideal_sheaf_smooth_resolution_2 V).mv_polynomial_var_image '' ↑T) := by
  exact tale_chart_data.ideal_sheaf_data_span (c.chart_restrict_ideal_sheaf_smooth_resolution_2 V) hV (c.pullback_ideal T) T
    (c.chart_restrict_index_commute V T)

theorem tale_chart_data.chart_restrict_single_ideal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (i : Fin m) :
    (c.pullback_ideal {i}).ideal ⟨V, hV⟩ = Ideal.span {(c.chart_restrict_ideal_sheaf_smooth_resolution_2 V).mv_polynomial_var_image i} := by
  rw [c.chart_restrict_ideal_span hV {i}, Finset.coe_singleton, Set.image_singleton]

theorem tale_chart_data.chart_cross_term_vanishes {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (difference_morphism (c.pullback_ideal {s})
      (c.pullback_ideal {j} * c.pullback_ideal {s}))] :
    difference_ideal_sheaf (c.pullback_ideal {s}) (c.pullback_ideal {j} * c.pullback_ideal {s}) = c.pullback_ideal {j} := by
  have key : ∀ V : U.toScheme.affineOpens,
      (difference_ideal_sheaf (c.pullback_ideal {s}) (c.pullback_ideal {j} * c.pullback_ideal {s})).ideal V =
        (c.pullback_ideal {j}).ideal V := by
    intro V
    have ht : (c.pullback_ideal {s}).ideal V = Ideal.span {(c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image s} :=
      c.chart_restrict_single_ideal V.2 s
    have hu : (c.pullback_ideal {j}).ideal V = Ideal.span {(c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image j} :=
      c.chart_restrict_single_ideal V.2 j
    have h_bilinear_action : (c.pullback_ideal {j} * c.pullback_ideal {s}).ideal V =
        Ideal.span {(c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image s} * (c.pullback_ideal {j}).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ht]
      exact mul_comm _ _
    have left_kernel_of_one_minus_eps : ∀ g : Γ(U.toScheme, V.1),
        (c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image s * g ∈ (c.pullback_ideal {j}).ideal V →
          g ∈ (c.pullback_ideal {j}).ideal V := by
      intro g hg
      rw [hu] at hg ⊢
      exact covering_X_j_absorbs_X_s_times_x V.2 (c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1) hjs g hg
    exact colon_ideal_eq_of_factorization _ _ V _ ht _ h_bilinear_action left_kernel_of_one_minus_eps
  exact Scheme.IdealSheafData.ext (funext key)

theorem tale_chart_data.chart_diag_term_top {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (s : Fin m)
    [QuasiCompact (difference_morphism (c.pullback_ideal {s}) (c.pullback_ideal {s}))] :
    difference_ideal_sheaf (c.pullback_ideal {s}) (c.pullback_ideal {s}) = ⊤ := by
  have key : ∀ V : U.toScheme.affineOpens,
      (difference_ideal_sheaf (c.pullback_ideal {s}) (c.pullback_ideal {s})).ideal V = ⊤ := by
    intro V
    have ht : (c.pullback_ideal {s}).ideal V = Ideal.span {(c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image s} :=
      c.chart_restrict_single_ideal V.2 s
    exact colon_ideal_top_of_pow_in_T (c.pullback_ideal {s}) (c.pullback_ideal {s}) V
      ((c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image s) ht 1 (by simp [ht])
  ext V
  simp [key V, Scheme.IdealSheafData.ideal_top, Pi.top_apply]

private theorem integral_dependence_ideal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : tale_chart_data p U m) {j s : Fin m} (hjs : j ≠ s) :
    ∀ (n : ℕ) (x : ↑(X.presheaf.obj (op U))),
      c.mv_polynomial_var_image s ^ n * x ∈ Ideal.span {c.mv_polynomial_var_image j} → x ∈ Ideal.span {c.mv_polynomial_var_image j} := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      refine covering_X_j_absorbs_X_s_times_x hU c hjs x (ih (c.mv_polynomial_var_image s * x) ?_)
      have h : c.mv_polynomial_var_image s ^ n * (c.mv_polynomial_var_image s * x) = c.mv_polynomial_var_image s ^ (n + 1) * x := by ring
      rw [h]
      exact hx

theorem tale_chart_data.chart_cross_term_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (difference_morphism (c.pullback_ideal {s}) (c.pullback_ideal {j}))] :
    difference_ideal_sheaf (c.pullback_ideal {s}) (c.pullback_ideal {j}) = c.pullback_ideal {j} := by
  ext V f
  have hVs : (c.pullback_ideal {s}).ideal V = Ideal.span {(c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image s} :=
    c.chart_restrict_single_ideal V.2 s
  have h_pullback_ideal : (c.pullback_ideal {j}).ideal V = Ideal.span {(c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image j} :=
    c.chart_restrict_single_ideal V.2 j
  rw [colon_ideal_membership_iff_pow_mul (c.pullback_ideal {s}) (c.pullback_ideal {j}) V
      ((c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1).mv_polynomial_var_image s) hVs f, h_pullback_ideal]
  constructor
  · rintro ⟨n, hn⟩
    exact integral_dependence_ideal V.2 (c.chart_restrict_ideal_sheaf_smooth_resolution_2 V.1) hjs n f hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

namespace lifted_chart_data

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : tale_chart_data p U m} {S : Finset (Fin m)} {s : Fin m}

theorem blowup_ideal_sheaf_compat (B : lifted_chart_data π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain = B.local_deriv_bound.pullback_ideal {j} := by
  have h_coeff_zero_eq_2 : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (complement_support_inclusion_morphism π Z D))
  have hE : ideal_sheaf_data_restrict (Z.comap π) B.domain = B.local_deriv_bound.pullback_ideal {s} := by
    have h := B.comap_domain_singleton Z hs morphism_evaluation_at_points
    rwa [ideal_sheaf_data_comap_eq] at h
  have hdc_2 : ideal_sheaf_data_restrict (D.comap π) B.domain =
      B.local_deriv_bound.pullback_ideal {j} * B.local_deriv_bound.pullback_ideal {s} :=
    B.comap_domain_product D j hj hjs hD
  have hq := difference_quasi_compact_localize (Z.comap π) (D.comap π) B.domain
  rw [hE, hdc_2] at hq
  have := hq
  rw [difference_ideal_commutes_with_comap, ideal_sheaf_restrict_commutes (Z.comap π) (D.comap π) B.domain,
    hE, hdc_2]
  exact B.local_deriv_bound.chart_cross_term_vanishes j s hjs

theorem ideal_sheaf_map_domain_eq_top (B : lifted_chart_data π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {s}) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain = ⊤ := by
  have h_coeff_zero_eq_2 : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (complement_support_inclusion_morphism π Z D))
  have hE : ideal_sheaf_data_restrict (Z.comap π) B.domain = B.local_deriv_bound.pullback_ideal {s} := by
    have h := B.comap_domain_singleton Z hs morphism_evaluation_at_points
    rwa [ideal_sheaf_data_comap_eq] at h
  have hdc_2 : ideal_sheaf_data_restrict (D.comap π) B.domain = B.local_deriv_bound.pullback_ideal {s} :=
    B.comap_domain_eq_singleton D hD
  have hq := difference_quasi_compact_localize (Z.comap π) (D.comap π) B.domain
  rw [hE, hdc_2] at hq
  have := hq
  rw [difference_ideal_commutes_with_comap, ideal_sheaf_restrict_commutes (Z.comap π) (D.comap π) B.domain,
    hE, hdc_2]
  exact B.local_deriv_bound.chart_diag_term_top s

theorem ideal_sheaf_map_domain_eq_singleton (B : lifted_chart_data π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (j : Fin m) (hj : j ∉ S)
    (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain = B.local_deriv_bound.pullback_ideal {j} := by
  have h_coeff_zero_eq_2 : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (complement_support_inclusion_morphism π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : ideal_sheaf_data_restrict (Z.comap π) B.domain = B.local_deriv_bound.pullback_ideal {s} := by
    have h := B.comap_domain_singleton Z hs morphism_evaluation_at_points
    rwa [ideal_sheaf_data_comap_eq] at h
  have hdc_2 : ideal_sheaf_data_restrict (D.comap π) B.domain = B.local_deriv_bound.pullback_ideal {j} :=
    B.comap_ideal_sheaf_singleton_index D j hj hD
  have hq := difference_quasi_compact_localize (Z.comap π) (D.comap π) B.domain
  rw [hE, hdc_2] at hq
  have := hq
  rw [difference_ideal_commutes_with_comap, ideal_sheaf_restrict_commutes (Z.comap π) (D.comap π) B.domain,
    hE, hdc_2]
  exact B.local_deriv_bound.chart_cross_term_eq j s hjs

theorem ideal_sheaf_map_domain_ite (B : lifted_chart_data π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (j : Fin m) (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain =
      if j = s then ⊤ else B.local_deriv_bound.pullback_ideal {j} := by
  by_cases hj : j = s
  · rw [if_pos hj]
    have hD' : ideal_sheaf_data_restrict D U = c.pullback_ideal {s} := by rw [hD, hj]
    exact B.ideal_sheaf_map_domain_eq_top Z D hs morphism_evaluation_at_points hD'
  · rw [if_neg hj]
    by_cases h_mem_filter_10 : j ∈ S
    · exact B.blowup_ideal_sheaf_compat Z D hs morphism_evaluation_at_points j h_mem_filter_10 hj hD
    · exact B.ideal_sheaf_map_domain_eq_singleton Z D hs morphism_evaluation_at_points j h_mem_filter_10 hD

theorem ideal_sheaf_map_domain_top_hypothesis (B : lifted_chart_data π c S s)
    (Z D : X.IdealSheafData) (hD : ideal_sheaf_data_restrict D U = ⊤) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain = ⊤ := by
  have h1 : ideal_sheaf_data_restrict (D.comap π) B.domain = ⊤ := B.comap_ideal_sheaf_trivial D hD
  have h2 : D.comap π ≤ ideal_sheaf_data_ker_of_morphism π Z D := comap_ideal_le_ideal_sheaf_map π Z D
  have h3 : ideal_sheaf_data_restrict (D.comap π) B.domain ≤
      ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain := by
    rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3

end lifted_chart_data

end ideal_sheaf_smooth_resolution

end
