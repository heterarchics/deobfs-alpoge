import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.module_map_coefficient_extension
open integral_covering_and_lifting
open HahnSeries (single)

theorem module_map_map_compat {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g n : ℕ} (M : extended_curve_data R g n)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := by
  rfl

theorem existence_of_coefficient_extension (main_hypothesis_bundle_assembled : core_hypotheses_bundle) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms)
    {R ι : Type} [CommRing R] {g n : ℕ} (M : extended_curve_data R g n) (C' : ι → step_function_structure_matrix_step_filtration_foundations R g) (hg : 0 < g)
    (h_j_bound_5 : IsUnit (small g : R)) (hM : M.good_hypotheses) (group_action_jet_smoothness : M.tostep_function_structure_matrix_step_filtration_foundations.parametrizes_all C') :
    ∃ p : ι → Fin n → ℕ → R, M.parametrizes_all fun a => ⟨C' a, p a⟩ := by
  have hS := main_hypothesis_bundle_assembled.cells.height_with_iff
  have key : ∀ a, ∃ (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), M.tostep_function_structure_matrix_step_filtration_foundations.valid_transition (C' a).cardinality_delta_norm_bounds b (C' a) ∧
      M.tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism (C' a) 1 Φ ∧ Φ (M.snd_via_image b) = single (-(2 * g : ℕ) : ℤ) 1 := by
    intro a
    obtain ⟨b, hb⟩ := group_action_jet_smoothness.1 a
    obtain ⟨Φ, hΦ, chosen_prop⟩ := hb.1.2.2.2
    exact ⟨b, Φ, hb, hΦ, chosen_prop⟩
  choose b Φ h_solution_exists hiso chosen_prop using key
  have graded_eigenvector_fixed : ∀ a (i : Fin n), ∃ q : ℕ → R, is_cone_point (C' a) q ∧ ∀ j, M.val i j = gen_element_of_index_schanuel_main_existence q (Φ a (M.f j)) := by
    intro a i
    obtain ⟨q, hq, -⟩ := ((embedding_structure_valuation_independence_properties R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 (C' a) 1 (Φ a)
      (h_solution_exists a).1.2.1 (hiso a) |>.1
    exact ⟨q, hq⟩
  choose q hq hqv using graded_eigenvector_fixed
  refine ⟨q, fun a => ⟨b a, h_solution_exists a, ⟨(h_solution_exists a).1.2.1, fun i => hq a i⟩, Φ a, ⟨hiso a, fun i j => hqv a i j⟩, chosen_prop a⟩,
    fun L _ ρ S b' D hD => ?_⟩
  obtain ⟨a, algebra_map_prod⟩ := group_action_jet_smoothness.2 L ρ S b' D.tostep_function_structure_matrix_step_filtration_foundations hD.1
  refine ⟨a, ?_⟩
  have hva : (C' a).good_hypotheses := (h_solution_exists a).1.2.1
  have hML := (hS.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.2.1 L ρ
  have orbit_separation := (hS.ring_span_char R g (C' a) hva).2.2.2.2.2.1 L ρ
  obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((hS.jacobian_groupoid_props R).2 1).2 (Φ a) (hiso a).1).2.2.1 L ρ
  have i1_heq_i2 : (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).matroid_isomorphism ((C' a).map ρ) (Units.map (ρ : R →* L) 1) Φ' :=
    hML.2.2.2.2 (C' a) 1 (Φ a) Φ' hva (hiso a) diagonalize_cover_result hcomm
  rw [map_one] at i1_heq_i2
  obtain ⟨Φ₁, hΦ₁, -⟩ := hD.2.2
  have h_small_g_unit : (small g : L) ≠ 0 := by
    have := (h_j_bound_5.map ρ).ne_zero
    simpa using this
  have h_isometric_emb : Φ₁ = Φ' := by
    have h1 : (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).matroid_isomorphism ((C' a).map ρ) 1 Φ₁ := by
      rw [← algebra_map_prod]
      exact hΦ₁.1
    exact (main_hypothesis_bundle_assembled.cells.automorphism_ext_field L g (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ) 1 hML.1).1 _ _ _ hg h_small_g_unit h1 i1_heq_i2
  have complex_sign_to_zmod2 : ∀ i, D.val i = ρ ∘ q a i := by
    intro i
    have hP := (embedding_structure_valuation_independence_properties R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)
    have hPL := (embedding_structure_valuation_independence_properties L g (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ) hML.1).2 (ρ ∘ M.val i) (hP.2.2.2.2.1 L ρ).1
    have huniq := (hPL.2.2.2.2.2 ((C' a).map ρ) 1 Φ' orbit_separation.1 i1_heq_i2).1
    have hQ := (embedding_structure_valuation_independence_properties R g (C' a) hva).2 (q a i) (hq a i)
    refine huniq.unique ⟨?_, fun j => ?_⟩ ⟨(hQ.2.2.2.2.1 L ρ).1, fun j => ?_⟩
    · rw [← algebra_map_prod]
      exact hD.2.1.2 i
    · rw [← h_isometric_emb]
      exact hΦ₁.2 i j
    · change ρ (M.val i j) = _
      rw [hqv a i j, ← (hQ.2.2.2.2.1 L ρ).2, ← hcomm]
      rfl
  cases D with
  | mk C v =>
    change C = (C' a).map ρ at algebra_map_prod
    subst algebra_map_prod
    change (⟨(C' a).map ρ, v⟩ : extended_curve_data L g n) = ⟨(C' a).map ρ, fun i => ρ ∘ q a i⟩
    congr 1
    funext i
    exact complex_sign_to_zmod2 i

theorem curve_family_map_preserves (implication_a_b_to_e_2 : matrix_completeness_property) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g n : ℕ} (hg : 0 < g) {M : extended_curve_data K g n} {M' : ι → extended_curve_data K g n} (hM : M.good_hypotheses)
    (h : M.parametrizes_all M') : (M.map ρ).parametrizes_all (fun a => (M' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨ρ ∘ b, ((implication_a_b_to_e_2 K g n M hg hM).2.2.2.2.2.2 K' ρ).2.1 _ _ _ hb⟩
  · rw [module_map_map_compat] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, module_map_map_compat]⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.module_map_coefficient_extension
