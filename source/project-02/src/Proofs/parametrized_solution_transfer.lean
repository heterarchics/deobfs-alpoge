import Proofs.frame_pullback_construction

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.frame_solution_construction

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scoped Classical

variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pointwise_bounded {P : Type} [has_nat_size P] (n₀ n₁ : P → ℕ) : uniform_measure_bound fun π => weight_set (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (admissible_growth.const 5).weight_dominate fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_five⟩

variable (H : main_hypotheses_bundle_transcendence_main_implications)
include H

theorem global_map {r N : Γ.P → ℕ} {f} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (hr : admissible_growth r) (hN : admissible_growth N)
    (hf : bounded_and_interpolates_with_type Γ C (fun π => Fin (r π)) f) : norm_decomposition Γ fun π x => ∃ J : Fin (r π) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, weighted_step_sum (X π x) (C π x).z (J j) (f π x i) = if i = j then 1 else 0 := by
  refine norm_decomposition.congr ?_ fun π x => frame_interpolation_equivalence _ _ _ _ _
  refine H.defs.h_defs_field (.fin hr) fun Γ₁ ρ₁ j => ?_
  have N₁ := hN.comp ρ₁.chain_from_atTop_convergence
  refine H.defs.h_def_8 (.finprod_2 (fin_succ_nonempty N₁) (.finprod_2 (fin_succ_nonempty N₁) (fin_succ_nonempty N₁))) fun Γ₂ ρ₂ t => ?_
  have N₂ := N₁.comp ρ₂.chain_from_atTop_convergence
  have P₂ := pull (pull P ρ₁) ρ₂
  have t₁ := fin_val_bounded N₂ fun π => (t π).1
  have t₂ := fin_val_bounded N₂ fun π => (t π).2.1
  have t₃ := fin_val_bounded N₂ fun π => (t π).2.2
  refine H.defs.and (H.defs.not (a_in_range_of_b H P₂ (H.cutoff_function_def.nat t₁)))
    (H.defs.h_defs_field (.fin ((hr.comp ρ₁.chain_from_atTop_convergence).comp ρ₂.chain_from_atTop_convergence)) fun symplectic_preserves_det h_rho_result_2 i => ?_)
  exact H.cutoff_function_def.eq (property_for_triple_weighted_function H (pull P₂ h_rho_result_2) (t₁.comp h_rho_result_2.chain_from_atTop_convergence) (t₂.comp h_rho_result_2.chain_from_atTop_convergence) (t₃.comp h_rho_result_2.chain_from_atTop_convergence)
    (((hf.pull ρ₁).pull ρ₂).forget_2 h_rho_result_2 i)) (H.cutoff_function_def.nat ((admissible_growth.const 1).weight_dominate fun π => by split_ifs <;> simp))

theorem degree_threshold_bound {N : Γ.P → ℕ} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (hN : admissible_growth N) : norm_decomposition Γ fun π x =>
    ∃ (j : Fin 2) (l l' : ℕ), l ≤ N π ∧ l' ≤ N π ∧ (X π x).x = l' + ((C π x).z j - l)⁻¹ := by
  refine norm_decomposition.congr (R := fun π x => ∃ t : Fin 2 × Fin (N π + 1) × Fin (N π + 1),
    (X π x).x = (t.2.2 : ℕ) + ((C π x).z t.1 - (t.2.1 : ℕ))⁻¹) ?_ fun π x =>
      ⟨fun ⟨j, l, l', h, h', e⟩ => ⟨(j, ⟨l, Nat.lt_succ_of_le h⟩, ⟨l', Nat.lt_succ_of_le h'⟩), e⟩,
        fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.1.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩
  refine H.defs.h_def_8 (.finprod_2 (.const _) (.finprod_2 (fin_succ_nonempty hN) (fin_succ_nonempty hN))) fun Γ' ρ t => ?_
  have c := P.cur.pull ρ
  have N' := hN.comp ρ.chain_from_atTop_convergence
  exact H.fn.eq c (P.x.pull ρ) (H.fn.add c (H.fn.nat c (fin_val_bounded N' fun π => (t π).2.2)) (H.fn.inv c
    (H.fn.sub c (H.fn.gen (fun π => (t π).1) c) (H.fn.nat c (fin_val_bounded N' fun π => (t π).2.1)))))

theorem greedy_fix {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b)
    (hg : admissible_growth g) (h₀ : admissible_growth n₀) (h₁ : admissible_growth n₁) (hN : admissible_growth N)
    (he : bounded_and_interpolates_with_type Γ C (fun π => graded_index_type (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) :
    norm_decomposition Γ fun π x => frame_branch_basis_condition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x) := by
  have ne : norm_decomposition Γ fun π x => ∀ i, b π x i ≠ 0 :=
    H.defs.h_defs_field (.fin P.card) fun _ ρ i => H.cutoff_function_def.ne (P.adjoin_element_of_sequence.forget_2 ρ i) H.cutoff_function_def.zero
  have bs : norm_decomposition Γ fun π x => ∀ w : weight_set (n₀ π) (n₁ π), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X π x) w (e π x w) ∧
      ∃ J : Fin (dim (g π) w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, weighted_step_sum (X π x) (C π x).z (J j) (e π x w i) = if i = j then 1 else 0 := by
    refine H.defs.h_defs_field (pointwise_bounded n₀ n₁) fun Γ' ρ w => ?_
    have hw : admissible_growth fun π => ((w π).1 : ℕ) := (((((admissible_growth.const 2).mul h₀).add h₁).add (.const 2)).comp ρ.chain_from_atTop_convergence).weight_dominate
      fun π => leading_exponent_weight_max (w π).2
    have hr : admissible_growth fun π => dim (g (ρ.par π)) (w π) := ((admissible_growth.const 2).mul hw).sub_2.mul (hg.comp ρ.chain_from_atTop_convergence).sub_2
    have hf : bounded_and_interpolates_with_type Γ' (ρ.pull_2 C) (fun π => Fin (dim (g (ρ.par π)) (w π))) fun π x => e _ (ρ.pt x) (w π) :=
      bounded_and_interpolates_with_type.intro fun Γ'' ρ' i => (he.pull ρ).forget_2 ρ' fun π => ⟨w _, i π⟩
    exact H.defs.and (basis_extension H (pull P ρ) hw hr hf) (global_map H (pull P ρ) hr (hN.comp ρ.chain_from_atTop_convergence) hf)
  refine (H.defs.and (H.defs.pure fun π => 2 ≤ g π ∧ 2 ≤ n₀ π ∧ 2 ≤ n₁ π) (H.defs.and (H.pl.genus_2 P.cur hg)
    (H.defs.and (degree_threshold_bound H P hN) (H.defs.and (frame_implies_derivative_nonvanishing H P) (H.defs.and ne (H.defs.and
      (submodule_family_from_aux H (w := fun π => 2 * n₀ π + n₁ π + 1) P hN) bs)))))).congr fun π x => ?_
  exact ⟨fun h => ⟨h.low, h.genus_2, h.x, h.branch, h.ne, h.submodule_family_from_aux.1, fun w => h.basis w w.2⟩,
    fun ⟨a, a', c, d, d', f, f'⟩ => ⟨a, a', c, d, d', ⟨f, le_rfl⟩, fun w hw => f' ⟨w, hw⟩⟩⟩

theorem forcing_parametrized_solution_with_property {g n₀ n₁ N : Γ.P → ℕ}
    {R : ∀ π x, Frame ℂ (C π x).K → (graded_index_type (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hs : admissible_growth s)
    (hb : is_section_with_fiber Γ (fun π => Fin (s π)) b) (hg : admissible_growth g) (h₀ : admissible_growth n₀) (h₁ : admissible_growth n₁) (hN : admissible_growth N)
    (hR : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.pull_2 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.pull_2 C π x).K),
      (bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => (X π x).x) → (bounded_and_interpolates_with_type Γ' (ρ.pull_2 C)
        (fun π => graded_index_type (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, frame_branch_basis_condition (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.pull_2 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → norm_decomposition Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) :
    norm_decomposition Γ fun π x => ∃ X e, frame_branch_basis_condition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
      R π x X fun j => e j.1 j.2 := by
  refine norm_decomposition.congr (R := fun π x => ∃ X, ∃ f : graded_index_type (g π) (n₀ π) (n₁ π) → (C π x).K,
    frame_branch_basis_condition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) (local_data_update f) ∧ R π x X fun j => local_data_update f j.1 j.2) ?_
    fun π x => exists_congr fun X => ⟨fun ⟨e, h, r⟩ => ⟨_, zero_extension_preserves_condition h, by simpa only [extend_by_zero_agrees] using r⟩,
      fun ⟨f, h⟩ => ⟨_, h⟩⟩
  refine H.fn.h_fn_construction N hC hN (fun π x X h => ⟨X, ?_, h⟩) fun Γ₁ ρ₁ X hX => ?_
  · obtain ⟨f, h, -⟩ := h
    rw [frame_sum_formula H.element_degree_as_nat]
    exact (Nat.le_add_right _ _).trans h.card
  have P₁ : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ₁ (ρ₁.pull_2 C) X (fun π => s (ρ₁.par π)) fun _ x => b _ (ρ₁.pt x) :=
    ⟨hC.pull ρ₁, hX, hs.comp ρ₁.chain_from_atTop_convergence, hb.pull ρ₁⟩
  have build_step_result : admissible_growth fun π => (2 * n₀ π + n₁ π + 2) * (2 * g π + 2 * N π) := by fun_prop
  refine H.fn.ex _ P₁.cur (build_step_result.comp ρ₁.chain_from_atTop_convergence) (fun π x f h => ⟨f, height_bound_in_frame H.element_degree_as_nat H.form h.1, h⟩)
    fun Γ₂ ρ₂ f hf => ?_
  have P₂ := pull P₁ ρ₂
  have t := ρ₁.chain_from_atTop_convergence.comp ρ₂.chain_from_atTop_convergence
  have hf' : bounded_and_interpolates_with_type Γ₂ (ρ₂.pull_2 (ρ₁.pull_2 C)) (fun π => graded_index_type (g (ρ₁.par (ρ₂.par π))) (n₀ (ρ₁.par (ρ₂.par π)))
      (n₁ (ρ₁.par (ρ₂.par π)))) fun π x j => local_data_update (f π x) j.1 j.2 := by simpa only [extend_by_zero_agrees] using hf
  refine H.defs.h_greedy_fix (greedy_fix H (e := fun π x => local_data_update (f π x)) P₂ (hg.comp t) (h₀.comp t) (h₁.comp t) (hN.comp t)
    hf') fun symplectic_preserves_det h_rho_result_2 h => ?_
  exact hR symplectic_preserves_det ((h_rho_result_2.trans ρ₂).trans ρ₁) (fun π x => X _ (ρ₂.pt (h_rho_result_2.pt x))) (fun π x => local_data_update (f _ (h_rho_result_2.pt x)))
    (P₂.x.pull h_rho_result_2) (hf'.pull h_rho_result_2) h

end bounded_height_framework.algebraic_independence_bounding.frame_solution_construction

namespace bounded_height_framework.algebraic_independence_bounding

open frame_solution_construction

theorem opaque_main_transfer_properties_instance : degree_injection_augmented_domain_implies_transfer := fun O H =>
  { model := make_instance H
    branch := frame_implies_derivative_nonvanishing H
    exact := constructible_via_nat_valued_function H
    clamped_quantized_step := range_eq_construction_for_two_functions H
    submodule_family_from_aux := submodule_family_from_aux H
    basis := basis_extension H
    pair := property_for_bounded_element H O.val
    fixed := greedy_fix H
    forcing_parametrized_solution_with_property := forcing_parametrized_solution_with_property H
    construction_for_polynomial_evaluation := construction_for_polynomial_evaluation H }

end bounded_height_framework.algebraic_independence_bounding
