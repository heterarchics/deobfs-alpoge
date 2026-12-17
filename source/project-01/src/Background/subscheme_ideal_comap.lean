import Mathlib
import Background.variable_ideal_rees_algebra
import Background.sheaf_domain_restriction
import Background.constant_rank_morphism
import Background.affine_open_ideal_vars
import Background.ideal_sheaf_localization_4
import Background.closed_immersion_pullback
import Background.blowup_resolution_smooth
import Background.atlas_chart_immersions
import Background.divisor_cover_construction

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_subscheme_eq_bot {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem erase_card_eq_pred (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (filter_indices_removing_element m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => fin_compl_order_embedding m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [mem_filter_indices_iff_ideal_sheaf_smooth_resolution_3] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (fin_compl_order_embedding_notin_S m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ q_exists
    exact (fin_compl_order_embedding m ({a} : Finset (Fin m))).injective q_exists
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := fin_compl_order_embedding_surjective_onto_compl m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, mem_filter_indices_of_preimage_in_S m S a hb2 ht, ht⟩

namespace adapted_cover_data

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem comap_subscheme_ideal_is_bot_for_chain (C : adapted_cover_data p τ I c) :
    C.finite_open_cover_data_2.divisor_ideal_sheaf_data.comap C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι = ⊥ :=
  comap_subscheme_eq_bot C.finite_open_cover_data_2.divisor_ideal_sheaf_data

theorem ker_eq_comap_subscheme_ideal (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.closed_immersion_factorization_morphism =
      (Scheme.Hom.ker C.pullback_snd_x).comap C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι := by
  have h := Scheme.Hom.ker_comp C.closed_immersion_factorization_morphism C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
  rw [C.closed_immersion_factorization_commutes] at h
  rw [h, ideal_sheaf_data_map_comap_eq]

theorem opacity_bound_at_c_minus_one (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    constant_rank_condition (C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι ≫ C.proj ≫ p) C.closed_immersion_factorization_morphism
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    divisor_cover_construction.finite_open_cover_data.exists_covering_point C.finite_open_cover_data_2 (C.pullback_snd_x.base x)
  have param_in_u : C.pullback_snd_x.base x ∈ C.finite_open_cover_data_2.atlas_chart_opens_range i := by
    rw [← hy]
    exact Set.mem_range_self y
  have divisor_morphism_mem : C.finite_open_cover_data_2.divisor_structure_morphism.base (C.pullback_snd_x.base x) ∈ C.finite_open_cover_data_2.open_cover_sets i := by
    rw [← hy]
    exact divisor_cover_construction.finite_open_cover_data.atlas_chart_base_image_in_subscheme C.finite_open_cover_data_2 i y
  have h1 : τ.base (C.pullback_fst_x.base x)
      = C.finite_open_cover_data_2.divisor_structure_morphism.base (C.pullback_snd_x.base x) := by
    have h0 : C.pullback_fst_x ≫ τ = C.pullback_snd_x ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.pullback_scheme_adapted_cover_pullback_factorization ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, h_integrable_10⟩ | ⟨n, ch, S, j, hcard, h_mem_filter_12, existence_of_differentiable_determinant_function, hloc⟩
  · exfalso
    refine h_integrable_10 (C.pullback_fst_x.base x) ?_
    rw [h1]
    exact divisor_morphism_mem
  · have h_affine_open_5 : IsAffineOpen (C.finite_open_cover_data_2.atlas_chart_opens_range i) :=
      divisor_cover_construction.finite_open_cover_data.is_affine_open_transfer C.finite_open_cover_data_2 i (C.is_affine_open_3 i)
    have h_ker_pullback : Scheme.Hom.ker C.pullback_snd_x
        = (Scheme.Hom.ker τ).comap C.finite_open_cover_data_2.divisor_structure_morphism := C.ker_pullback_snd_eq_comap
    have hH : ideal_sheaf_data_restrict C.finite_open_cover_data_2.divisor_ideal_sheaf_data (C.finite_open_cover_data_2.atlas_chart_opens_range i) =
        (C.finite_open_cover_data_2.pullback_affine_chart i ch).pullback_ideal {j} := by
      rw [divisor_cover_construction.finite_open_cover_data.structure_sheaf_comap_iso C.finite_open_cover_data_2 i,
        divisor_cover_construction.finite_open_cover_data.comap_composition_with_inverse C.finite_open_cover_data_2 i ch {j}, hloc]
    have h2 := divisor_cover_construction.finite_open_cover_data.ideal_sheaf_comap_structure
      C.finite_open_cover_data_2 i (Scheme.Hom.ker τ)
    have h3 := divisor_cover_construction.finite_open_cover_data.comap_composition_with_inverse C.finite_open_cover_data_2 i ch S
    have morphism_evaluation_at_points : ideal_sheaf_data_restrict (Scheme.Hom.ker C.pullback_snd_x) (C.finite_open_cover_data_2.atlas_chart_opens_range i) =
        (C.finite_open_cover_data_2.pullback_affine_chart i ch).pullback_ideal S := by
      rw [h_ker_pullback, h3]
      exact h2.trans (by rw [existence_of_differentiable_determinant_function])
    have hb : C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι.base (C.closed_immersion_factorization_morphism.base x)
        = C.pullback_snd_x.base x := by
      have h4 := congrArg (fun f : C.pullback_scheme_adapted_cover_pullback_factorization ⟶ C.finite_open_cover_data_2.divisor_total_space => f.base x)
        C.closed_immersion_factorization_commutes
      simpa using h4
    refine ⟨C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι ⁻¹ᵁ C.finite_open_cover_data_2.atlas_chart_opens_range i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.finite_open_cover_data_2.pullback_affine_chart i ch).chart_restrict_ideal_sheaf_smooth_resolution_3 h_affine_open_5 C.finite_open_cover_data_2.divisor_ideal_sheaf_data {j} hH,
      filter_indices_removing_element n S j, ?_, ?_⟩
    · show C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι.base (C.closed_immersion_factorization_morphism.base x) ∈
        C.finite_open_cover_data_2.atlas_chart_opens_range i
      rw [hb]
      exact param_in_u
    · rw [erase_card_eq_pred n S j h_mem_filter_12, hcard]
    · rw [C.ker_eq_comap_subscheme_ideal]
      exact comap_subscheme_ideal_eq_filter (C.finite_open_cover_data_2.pullback_affine_chart i ch)
        h_affine_open_5 (Scheme.Hom.ker C.pullback_snd_x) C.finite_open_cover_data_2.divisor_ideal_sheaf_data S j morphism_evaluation_at_points hH

theorem iso_when_c_eq_one (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.closed_immersion_factorization_morphism := by
  have h_ker_pullback : Scheme.Hom.ker C.pullback_snd_x
      = (Scheme.Hom.ker τ).comap C.finite_open_cover_data_2.divisor_structure_morphism := C.ker_pullback_snd_eq_comap
  have v_le_bound_expr : Scheme.Hom.ker C.pullback_snd_x = C.finite_open_cover_data_2.divisor_ideal_sheaf_data := by
    rw [h_ker_pullback]
    refine divisor_cover_construction.finite_open_cover_data.ideal_sheaf_data_eq_of_diagram C.finite_open_cover_data_2 (fun i => ?_)
    have e1 : C.finite_open_cover_data_2.divisor_ideal_sheaf_data.comap (C.finite_open_cover_data_2.chart_inclusion i)
        = C.finite_open_cover_data_2.span_of_evaluated_polys i :=
      divisor_cover_construction.finite_open_cover_data.atlas_ideal_sheaf_comap_via_global C.finite_open_cover_data_2 i
    have e2 : ((Scheme.Hom.ker τ).comap C.finite_open_cover_data_2.divisor_structure_morphism).comap
          (C.finite_open_cover_data_2.chart_inclusion i)
        = ideal_sheaf_data_restrict (Scheme.Hom.ker τ) (C.finite_open_cover_data_2.open_cover_sets i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        divisor_cover_construction.finite_open_cover_data.atlas_chart_composite_factors_through_subscheme C.finite_open_cover_data_2 i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, h_integrable_10⟩ | ⟨n, ch, S, j, hcard, h_mem_filter_12, existence_of_differentiable_determinant_function, hloc⟩
    · rw [hloc]
      exact ker_is_top_outside_image τ (C.finite_open_cover_data_2.open_cover_sets i) h_integrable_10
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at h_mem_filter_12
        rw [h_mem_filter_12]
      rw [existence_of_differentiable_determinant_function, hloc, hS]
  have h_ker_ne_bot : Scheme.Hom.ker C.closed_immersion_factorization_morphism = ⊥ := by
    rw [C.ker_eq_comap_subscheme_ideal, v_le_bound_expr, C.comap_subscheme_ideal_is_bot_for_chain]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr h_ker_ne_bot

end adapted_cover_data

end ideal_sheaf_smooth_resolution

end
