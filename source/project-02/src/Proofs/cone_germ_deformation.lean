import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace cone_map_germ_extension

theorem map_map_composition_hahn_series_coefficients_and_embeddings {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem poly_map_coeff_commutes {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

theorem nat_cast_is_unit_in_subring {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem natural_number_is_unit {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem germ_eq_eventually_eq {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem eventually_ne_eq_punctured_ball {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem ring_hom_ext_on_generating_set {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

end cone_map_germ_extension

theorem cone_map_germ_extension : implication_chain_to_germ_structure_main_theorem_3 := by
  intro cells manifold_implies reps descend G g N e R _ _ _ C ρ ρ' D Φ hg hN hC last_witness hD h_clearable_product hiso
  classical
  have schanuel_style_algebraicity := cells.height_with_iff.ring_span_char
  have homogeneous_poly_vanishing_closure := cells.height_with_iff.generate
  have group_action_orbit_separation := cells.height_with_iff.jacobian_groupoid_props
  have h_j_bound_5 : small g ≠ 0 := Nat.factorial_ne_zero _
  have prod_ne_zero_3 := (schanuel_style_algebraicity G.O g D hD).2.2.2.2.2.1 G.K G.O.subtype
  have h_witt_vector_eq : (D.map G.O.subtype).good_hypotheses := prod_ne_zero_3.1
  have sub_equiv_mapped : (D.map G.O.subtype).sub_equiv_mapped_inductive := prod_ne_zero_3.2.2.1 h_clearable_product
  obtain ⟨T, hT⟩ := descend G.K g (C.map ρ') (D.map G.O.subtype) (G.s ^ e) Φ hg hiso sub_equiv_mapped.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (full_index_range g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have s_fg : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have has_retraction : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have h_sum_lift_not_in_s : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have h_iota_mem : Function.Injective ιS := Subtype.val_injective
  let witt_map : R →+* S := ρ'.codRestrict S has_retraction
  have h_comp_eq_rho : ιS.comp witt_map = ρ' := by ext x; rfl
  let eta_to_fourth : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, h_sum_lift_not_in_s⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := eta_to_fourth ^ e
  have units_map_eq : Units.map (ιS : S →* G.K) eta_to_fourth = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← units_map_eq, ← map_zpow]
    rfl
  let C₀ : step_function_structure_matrix_step_filtration_foundations S g := C.map witt_map
  have h_evaluation_sum : C₀.good_hypotheses := ((schanuel_style_algebraicity R g C hC).2.2.2.2.2.1 S witt_map).1
  have h_eval_bound : C₀.map ιS = C.map ρ' := by
    simp only [C₀, cone_map_germ_extension.map_map_composition_hahn_series_coefficients_and_embeddings, h_comp_eq_rho]
  have h_s_prop : ∀ j w, (D.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (homogeneous_poly_vanishing_closure G.K S.toSubring g (D.map G.O.subtype) hg
      (cone_map_germ_extension.nat_cast_is_unit_in_subring S _ h_j_bound_5) h_witt_vector_eq).2 sub_equiv_mapped ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨D₀, h_div_bound, h_schanuel_component, -, -⟩ := (schanuel_style_algebraicity G.K g (D.map G.O.subtype) h_witt_vector_eq).2.2.2.2.2.2 S ιS h_iota_mem
    (fun j w => ⟨⟨_, h_s_prop j w⟩, rfl⟩)
  obtain ⟨Φ₀, frac_ring_lift⟩ := hT S ιS C₀ D₀ μ₀ h_iota_mem
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (cone_map_germ_extension.natural_number_is_unit S _ h_j_bound_5) h_evaluation_sum h_div_bound h_eval_bound h_schanuel_component hμ₀
  obtain ⟨r₀, hr₀, E, hE⟩ := reps G S s_fg
  have germ_eq_f : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (∀ a ∈ t, E u (witt_map a) = ρ (u ^ N) a) ∧ E u (eta_to_fourth : S) = u := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_
    · refine cone_map_germ_extension.germ_eq_eventually_eq ?_
      rw [← (hE (witt_map a)).2.1]
      exact last_witness a
    · refine cone_map_germ_extension.germ_eq_eventually_eq ?_
      rw [← (hE (eta_to_fourth : S)).2.1]
      exact G.coord
  obtain ⟨r₁, hr₁, hr₁'⟩ := cone_map_germ_extension.eventually_ne_eq_punctured_ball germ_eq_f
  have v_le_bound_expr : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, C₀.map (E u) = C.map (ρ (u ^ N)) := by
    intro u hu
    have hu' : u ∈ ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    have hh : (E u).comp witt_map = ρ (u ^ N) :=
      cone_map_germ_extension.ring_hom_ext_on_generating_set ht _ _ fun a ha => (hr₁' u hu').1 a ha
    simp only [C₀, cone_map_germ_extension.map_map_composition_hahn_series_coefficients_and_embeddings, hh]
  have transcendence_basis_implies_intermediate_field_generation : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, E u (eta_to_fourth : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  set r := min r₀ r₁
  have finrank_pos_7 : 0 < r := lt_min hr₀ hr₁
  have hball : ball (0 : ℂ) r ⊆ ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  let orbit_separation_map := fun u : ℂ => ((group_action_orbit_separation S).2 μ₀).2 Φ₀ frac_ring_lift.1 |>.2.2.1 ℂ (E u)
  let C' : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (orbit_separation_map u).choose
  have hr_intro : D₀.cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds := congrArg step_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds h_schanuel_component
  have h_entropy_bound_5 : ∀ j w, ((D₀.c j w : S) : G.K) = ((D.c j w : G.O) : G.K) := fun j w =>
    congrArg (fun K => step_function_structure_matrix_step_filtration_foundations.c K j w) h_schanuel_component
  refine ⟨C', ⟨hN, r, finrank_pos_7, ?_, ?_, Ψ, ?_, ?_⟩, by simp [C']⟩
  · intro j w
    have hmem : (D₀.c j w : S).1 ∈ G.O := by rw [h_entropy_bound_5]; exact (D.c j w).2
    refine (((hE (D₀.c j w)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte, cone_map_germ_extension.poly_map_coeff_commutes, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_entropy_bound_5 j w).symm)
    · simp only [C', hu, ↓reduceIte, cone_map_germ_extension.poly_map_coeff_commutes, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte]
      exact ⟨trivial, ((schanuel_style_algebraicity G.O g D hD).2.2.2.2.2.1 ℂ G.ev).1⟩
    · simp only [C', hu, ↓reduceIte]
      exact ⟨hr_intro, ((schanuel_style_algebraicity S g D₀ h_div_bound).2.2.2.2.2.1 ℂ (E u)).1⟩
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    rw [← v_le_bound_expr u hu]
    show ((orbit_separation_map u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(orbit_separation_map u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (orbit_separation_map u).choose_spec
    have H := ((schanuel_style_algebraicity S g C₀ h_evaluation_sum).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 D₀ μ₀ Φ₀ (orbit_separation_map u).choose h_div_bound frac_ring_lift
      hspec.1 hspec.2
    have h_chi_mul : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) eta_to_fourth = u := Units.ext (transcendence_basis_implies_intermediate_field_generation u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, C', u.ne_zero, ↓reduceIte]
    generalize (orbit_separation_map u).choose = chosen_val at H ⊢
    rw [h_chi_mul, v_le_bound_expr u hu'] at H
    exact H

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
