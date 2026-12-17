import Proofs.hahn_series_algebra_map
import Proofs.cell_complex_implication_chain

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation

open integral_covering_and_lifting.germ_structure_main_theorem
open integral_covering_and_lifting.germ_structure_main_theorem Set Cone integral_covering_and_lifting
open scoped LaurentSeries

namespace local_analytic_independence

open Filter Topology Metric

theorem map_map_composition_hahn_series_coefficients_and_embeddings {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.map, integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : extended_curve_data R g n)
    (ρ : R →+* R') (p : index_type_resolution_approximation_system n) : (M.map ρ).indicator_map p = ρ (M.indicator_map p) := by
  rcases p with p | q <;> rfl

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

theorem natural_number_is_unit {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S) := by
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

theorem local_analytic_independence_2 (G : germ_structure) {R S : Type} [CommRing R] [CommRing S]
    (t : Finset R) (witt_map : R →+* S) (ιS : S →+* G.K) (E : ℂ → S →+* ℂ) (ρ : ℂ → R →+* ℂ) (N : ℕ)
    (eta_to_fourth : S) (hE : ∀ a, G.ι (ιS a) = (fun s => E s a : ℂ → ℂ))
    (last_witness : ∀ a, G.ι (ιS (witt_map a)) = (fun s => ρ (s ^ N) a : ℂ → ℂ))
    (hs : G.ι (ιS eta_to_fourth) = (id : ℂ → ℂ)) :
    ∃ r > (0 : ℝ), ∀ u ∈ ball (0 : ℂ) r \ {0},
      (∀ a ∈ t, E u (witt_map a) = ρ (u ^ N) a) ∧ E u eta_to_fourth = u := by
  refine eventually_ne_eq_punctured_ball (Filter.Eventually.and
    ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_)
  · refine germ_eq_eventually_eq ?_
    rw [← hE (witt_map a)]
    exact last_witness a
  · refine germ_eq_eventually_eq ?_
    rw [← hE eta_to_fourth]
    exact hs

end local_analytic_independence

theorem local_analytic_independence : cell_structure_implies_opaque_prop := by
  intro stalk_ring_hom_compatibility G g n N e R _ _ _ M ρ ρ' D Φ hg hN hM last_witness hD h_clearable_product hiso
  classical
  have cells := stalk_ring_hom_compatibility.cells
  have bounded_complexity_polynomial_closure := stalk_ring_hom_compatibility.embedding_structure_valuation_independence_properties
  have schanuel_style_algebraicity := cells.height_with_iff.ring_span_char
  have homogeneous_poly_vanishing_closure := cells.height_with_iff.generate
  have group_action_orbit_separation := cells.height_with_iff.jacobian_groupoid_props
  have h_j_bound_5 : small g ≠ 0 := Nat.factorial_ne_zero _
  have prod_ne_zero_3 := (schanuel_style_algebraicity G.O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2.2.2.2.2.1 G.K G.O.subtype
  have h_witt_vector_eq : (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype).good_hypotheses := prod_ne_zero_3.1
  have sub_equiv_mapped : (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype).sub_equiv_mapped_inductive := prod_ne_zero_3.2.2.1 h_clearable_product
  have kt_bound : (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ').good_hypotheses := ((schanuel_style_algebraicity R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.2.1 G.K ρ').1
  obtain ⟨T, hT⟩ := stalk_ring_hom_compatibility.hahn_liftability G.K g (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ') (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype)
    (G.s ^ e) Φ hg hiso.1 sub_equiv_mapped.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (integral_covering_and_lifting.full_index_range g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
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
  let C₀ : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations S g := M.tostep_function_structure_matrix_step_filtration_foundations.map witt_map
  have h_evaluation_sum : C₀.good_hypotheses := ((schanuel_style_algebraicity R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.2.1 S witt_map).1
  have h_eval_bound : C₀.map ιS = M.tostep_function_structure_matrix_step_filtration_foundations.map ρ' := by
    simp only [C₀, local_analytic_independence.map_map_composition_hahn_series_coefficients_and_embeddings, h_comp_eq_rho]
  have h_s_prop : ∀ j w, (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (homogeneous_poly_vanishing_closure G.K S.toSubring g (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype) hg
      (local_analytic_independence.nat_cast_is_unit_in_subring S _ h_j_bound_5) h_witt_vector_eq).2 sub_equiv_mapped ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨h_first_3, h_div_bound, h_schanuel_component, -, -⟩ :=
    (schanuel_style_algebraicity G.K g (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype) h_witt_vector_eq).2.2.2.2.2.2 S ιS h_iota_mem
      (fun j w => ⟨⟨_, h_s_prop j w⟩, rfl⟩)
  obtain ⟨Φ₀, frac_ring_lift⟩ := hT S ιS C₀ h_first_3 μ₀ h_iota_mem
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (local_analytic_independence.natural_number_is_unit S _ h_j_bound_5) h_evaluation_sum h_div_bound h_eval_bound h_schanuel_component hμ₀
  obtain ⟨Φ', h_phi_exists_3, endomorphism_result⟩ := (((group_action_orbit_separation S).2 μ₀).2 Φ₀ frac_ring_lift.1).2.2.1 G.K ιS
  have mul_u_le_mul_mu : Units.map (ιS : S →* G.K) μ₀ = G.s ^ e := Units.ext hμ₀
  have matroid_iso_4 : (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ').matroid_isomorphism (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype) (G.s ^ e) Φ' := by
    have H := ((schanuel_style_algebraicity S g C₀ h_evaluation_sum).2.2.2.2.2.1 G.K ιS).2.2.2.2 h_first_3 μ₀ Φ₀ Φ' h_div_bound frac_ring_lift h_phi_exists_3 endomorphism_result
    rw [h_eval_bound, h_schanuel_component, mul_u_le_mul_mu] at H
    exact H
  have h_isometric_emb : Φ' = Φ := (cells.automorphism_ext_field G.K g (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ') (G.s ^ e) kt_bound).1 _ Φ' Φ hg
    (Nat.cast_ne_zero.2 h_j_bound_5) matroid_iso_4 hiso.1
  have existence_special_eigenvector : ∀ i, ∃! p' : ℕ → S, resolution_approximation_system.is_cone_point h_first_3 p' ∧
      ∀ j, (witt_map ∘ M.val i) j = resolution_approximation_system.gen_element_of_index_schanuel_main_existence p' (Φ₀ (C₀.f j)) := by
    intro i
    have hp := (((bounded_complexity_polynomial_closure R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 S witt_map).1
    exact (((bounded_complexity_polynomial_closure S g C₀ h_evaluation_sum).2 (witt_map ∘ M.val i) hp).2.2.2.2.2 h_first_3 μ₀ Φ₀ h_div_bound frac_ring_lift).1
  choose residue_field_eval h_selector_def _ using existence_special_eigenvector
  let D₀ : extended_curve_data S g n := ⟨h_first_3, residue_field_eval⟩
  have h_intro_var_30 : ∀ i, ιS ∘ residue_field_eval i = G.O.subtype ∘ D.val i := by
    intro i
    have hp_w := (((bounded_complexity_polynomial_closure R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 G.K ρ').1
    have hU := (((bounded_complexity_polynomial_closure G.K g (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ') kt_bound).2 (ρ' ∘ M.val i) hp_w).2.2.2.2.2
      (D.tostep_function_structure_matrix_step_filtration_foundations.map G.O.subtype) (G.s ^ e) Φ h_witt_vector_eq hiso.1).1
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h := (((bounded_complexity_polynomial_closure S g h_first_3 h_div_bound).2 (residue_field_eval i) (h_selector_def i).1).2.2.2.2.1 G.K ιS).1
      rwa [h_schanuel_component] at h
    · intro j
      have h1 := (h_selector_def i).2 j
      have h2 := (((bounded_complexity_polynomial_closure S g h_first_3 h_div_bound).2 (residue_field_eval i) (h_selector_def i).1).2.2.2.2.1 G.K ιS).2 (Φ₀ (C₀.f j))
      rw [← h_isometric_emb, ← h_eval_bound]
      show ρ' (M.val i j) = resolution_approximation_system.gen_element_of_index_schanuel_main_existence (ιS ∘ residue_field_eval i) (Φ' ((C₀.f j).map ιS))
      rw [endomorphism_result, h2, ← h1]
      rfl
    · exact (((bounded_complexity_polynomial_closure G.O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 G.K G.O.subtype).1
    · exact hiso.2 i
  have h_p_divides : ∀ p, ((D₀.indicator_map p : S) : G.K) = ((D.indicator_map p : G.O) : G.K) := by
    intro p
    rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · exact congrArg (fun K => integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.c K j w) h_schanuel_component
    · exact congrFun (h_intro_var_30 i) j
  obtain ⟨r₀, hr₀, E, hE⟩ := stalk_ring_hom_compatibility.lattice_approximation_2 G S s_fg
  obtain ⟨r₁, hr₁, hr₁'⟩ := local_analytic_independence.local_analytic_independence_2 G t witt_map ιS E ρ N (eta_to_fourth : S)
    (fun a => (hE a).2.1) (fun a => last_witness a) G.coord
  set r := min r₀ r₁
  have finrank_pos_7 : 0 < r := lt_min hr₀ hr₁
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have log_height_bound_4 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, (E u).comp witt_map = ρ (u ^ N) := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    exact local_analytic_independence.ring_hom_ext_on_generating_set ht _ _ fun a ha => (hr₁' u hu').1 a ha
  have v_le_bound_expr : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, C₀.map (E u) = M.tostep_function_structure_matrix_step_filtration_foundations.map (ρ (u ^ N)) := by
    intro u hu
    simp only [C₀, local_analytic_independence.map_map_composition_hahn_series_coefficients_and_embeddings, log_height_bound_4 u hu]
  have transcendence_basis_implies_intermediate_field_generation : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, E u (eta_to_fourth : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  let orbit_separation_map := fun u : ℂ => ((group_action_orbit_separation S).2 μ₀).2 Φ₀ frac_ring_lift.1 |>.2.2.1 ℂ (E u)
  let M' : ℂ → extended_curve_data ℂ g n := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (orbit_separation_map u).choose
  have hr_intro : h_first_3.cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds := congrArg integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds h_schanuel_component
  refine ⟨M', ⟨hN, r, finrank_pos_7, ?_, ?_, Ψ, ?_, ?_⟩, by simp [M']⟩
  · intro p
    have hmem : (D₀.indicator_map p : S).1 ∈ G.O := by rw [h_p_divides]; exact (D.indicator_map p).2
    refine (((hE (D₀.indicator_map p)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte, local_analytic_independence.map_coeff_composition, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_p_divides p).symm)
    · simp only [M', hu, ↓reduceIte, local_analytic_independence.map_coeff_composition, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte]
      refine ⟨trivial, ((schanuel_style_algebraicity G.O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2.2.2.2.2.1 ℂ G.ev).1, fun i => ?_⟩
      exact (((bounded_complexity_polynomial_closure G.O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 ℂ G.ev).1
    · simp only [M', hu, ↓reduceIte]
      refine ⟨hr_intro, ((schanuel_style_algebraicity S g h_first_3 h_div_bound).2.2.2.2.2.1 ℂ (E u)).1, fun i => ?_⟩
      exact (((bounded_complexity_polynomial_closure S g h_first_3 h_div_bound).2 (residue_field_eval i) (h_selector_def i).1).2.2.2.2.1 ℂ (E u)).1
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    show ((orbit_separation_map u).choose ((M.tostep_function_structure_matrix_step_filtration_foundations.map (ρ (u ^ N))).f j)).coeff l = _
    rw [← v_le_bound_expr u hu]
    show ((orbit_separation_map u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(orbit_separation_map u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (orbit_separation_map u).choose_spec
    have H := ((schanuel_style_algebraicity S g C₀ h_evaluation_sum).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 h_first_3 μ₀ Φ₀ (orbit_separation_map u).choose h_div_bound frac_ring_lift
      hspec.1 hspec.2
    have complex_sign_to_zmod2 : ∀ i j, ρ ((u : ℂ) ^ N) (M.val i j) =
        resolution_approximation_system.gen_element_of_index_schanuel_main_existence (E u ∘ residue_field_eval i) ((orbit_separation_map u).choose ((C₀.f j).map (E u))) := by
      intro i j
      have h1 := (h_selector_def i).2 j
      have h2 := (((bounded_complexity_polynomial_closure S g h_first_3 h_div_bound).2 (residue_field_eval i) (h_selector_def i).1).2.2.2.2.1 ℂ (E u)).2 (Φ₀ (C₀.f j))
      rw [hspec.2, h2, ← h1, ← log_height_bound_4 u hu']
      rfl
    have h_chi_mul : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) eta_to_fourth = u := Units.ext (transcendence_basis_implies_intermediate_field_generation u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, M', u.ne_zero, ↓reduceIte]
    generalize (orbit_separation_map u).choose = chosen_val at H complex_sign_to_zmod2 ⊢
    rw [h_chi_mul, v_le_bound_expr u hu'] at H
    refine ⟨H, fun i j => ?_⟩
    show ρ ((u : ℂ) ^ N) (M.val i j) =
      resolution_approximation_system.gen_element_of_index_schanuel_main_existence (E u ∘ residue_field_eval i) (chosen_val ((M.tostep_function_structure_matrix_step_filtration_foundations.map (ρ ((u : ℂ) ^ N))).f j))
    rw [← v_le_bound_expr u hu']
    exact complex_sign_to_zmod2 i j

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation
