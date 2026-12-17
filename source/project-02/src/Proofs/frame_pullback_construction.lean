import Proofs.frame_partial_fractions

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.frame_solution_construction

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scoped Classical

variable {Γ Γ' : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pull (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (ρ : Hom Γ' Γ) : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ' (ρ.pull_2 C) (fun _ x => X _ (ρ.pt x))
    (fun π => s (ρ.par π)) fun _ x => b _ (ρ.pt x) :=
  ⟨P.cur.pull ρ, P.x.pull ρ, P.card.comp ρ.chain_from_atTop_convergence, P.adjoin_element_of_sequence.pull ρ⟩

theorem fin_val_bounded {P : Type} [has_nat_size P] {n : P → ℕ} (h : admissible_growth n) (j : ∀ π, Fin (n π + 1)) : admissible_growth fun π => (j π : ℕ) :=
  h.weight_dominate fun π => Nat.le_of_lt_succ (j π).2

theorem fin_succ_nonempty {P : Type} [has_nat_size P] {n : P → ℕ} (h : admissible_growth n) : uniform_measure_bound fun π => Fin (n π + 1) :=
  .fin (h.add (.const 1))

theorem finset_card_bounded {P : Type} [has_nat_size P] {n : P → ℕ} (h : admissible_growth n) :
    admissible_growth fun π => (Finset.univ : Finset (Fin (n π))).card := by simpa using h

variable (H : main_hypotheses_bundle_transcendence_main_implications)
include H

theorem make_instance {n : Γ.P → ℕ} {a} (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hn : admissible_growth n)
    (ha : is_section_with_fiber Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a) : norm_decomposition Γ fun π x => auxiliary_polynomial_system_height_bound_transcendence (a π x) (C π x).z := by
  have lower_bound_on_true_count := (fin_succ_nonempty hn).finprod_2 (fin_succ_nonempty hn)
  refine H.defs.and ?_ (H.fn.eq hC (H.fn.sum hC lower_bound_on_true_count (bounded_and_interpolates_with_type.intro fun Γ' ρ t => ?_)) (H.fn.zero hC))
  · refine norm_decomposition.congr (R := fun π x => ∃ t, a π x t ≠ 0) ?_ fun π x => Function.ne_iff
    exact H.defs.h_def_8 lower_bound_on_true_count fun Γ' ρ t => H.cutoff_function_def.ne (ha.forget_2 ρ t) H.cutoff_function_def.zero
  · have c := hC.pull ρ
    have hn' := hn.comp ρ.chain_from_atTop_convergence
    exact H.fn.smul c (ha.forget_2 ρ t) (H.fn.mul c (H.fn.pow c (H.fn.gen (fun _ => 0) c) (fin_val_bounded hn' fun π => (t π).1))
      (H.fn.pow c (H.fn.gen (fun _ => 1) c) (fin_val_bounded hn' fun π => (t π).2)))

theorem a_in_range_of_b (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) {a} (ha : is_section_transcendence_main_implications Γ a) : norm_decomposition Γ fun π x => a π x ∈ Set.range (b π x) :=
  H.defs.h_def_8 (R := fun π x i => b π x i = a π x) (.fin P.card) fun _ ρ i => H.cutoff_function_def.eq (P.adjoin_element_of_sequence.forget_2 ρ i) (ha.pull ρ)

theorem frame_implies_derivative_nonvanishing (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) : norm_decomposition Γ fun π x => tower_solution (X π x) (b π x) := by
  refine norm_decomposition.congr (R := fun π x => (∀ t : Fin (s π) × Fin (s π), b π x t.1 = b π x t.2 → t.1 = t.2) ∧ 2 ≤ s π ∧
    ∀ y : valuation_subring_data_reduced_basis_valuation ℂ (C π x).K, (y.upper_tail_sup 0 (X π x).x → ¬(X π x).K y = 0 → y.val (X π x).x ∈ Set.range (b π x)) ∧
      y.upper_tail_sup (-1) (X π x).x) ?_ fun π x => ⟨fun h => ⟨fun t e => h.inj e, h.two, fun y => ⟨h.restricted_degree y, h.inf y⟩⟩,
        fun h => ⟨fun i j => h.1 (i, j), h.2.1, fun y => (h.2.2 y).1, fun y => (h.2.2 y).2⟩⟩
  refine H.defs.and (H.defs.h_defs_field (.finprod_2 (.fin P.card) (.fin P.card)) fun Γ' ρ t => ?_)
    (H.defs.and (H.defs.pure _) (H.pl.h_congr P.cur fun Γ' ρ Q hQ => ?_))
  · exact H.defs.imp (H.cutoff_function_def.eq (P.adjoin_element_of_sequence.forget_2 ρ fun π => (t π).1) (P.adjoin_element_of_sequence.forget_2 ρ fun π => (t π).2)) (H.defs.pure _)
  · have P' := pull P ρ
    exact H.defs.and (H.defs.imp (H.pl.ge P'.cur (.const 0) hQ P'.x) (H.defs.imp
      (H.defs.not (H.pl.formally_unramified_quotient_subalgebra P'.cur P'.x hQ)) (a_in_range_of_b H P' (H.pl.val P'.cur hQ P'.x))))
      (H.pl.ge P'.cur (.const (-1)) hQ P'.x)

theorem constructible_via_nat_valued_function {N : Γ.P → ℕ} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (hN : admissible_growth N) :
    norm_decomposition Γ fun π x => bounded_coefficient_condition_transcendence_main_implications (N π) (X π x) (b π x) := by
  unfold bounded_coefficient_condition_transcendence_main_implications
  refine H.defs.h_defs_field (.fin P.card) fun Γ' ρ i => ?_
  have P' := pull P ρ
  have hb := P.adjoin_element_of_sequence.forget_2 ρ i
  refine H.defs.or (H.defs.bracket_action_comp (hN.comp ρ.chain_from_atTop_convergence) fun Γ'' ρ' n hn => H.cutoff_function_def.eq (hb.pull ρ') (H.cutoff_function_def.nat hn))
    (H.pl.h_zero_result P'.cur fun Γ'' ρ' Q hQ => ?_)
  have P'' := pull P' ρ'
  exact H.defs.and (H.pl.ge P''.cur (.const 0) hQ P''.x) (H.defs.and (H.defs.not (H.pl.formally_unramified_quotient_subalgebra P''.cur P''.x hQ))
    (H.cutoff_function_def.eq (H.pl.val P''.cur hQ P''.x) (hb.pull ρ')))

theorem range_eq_construction_for_two_functions {L M : Γ.P → ℕ} {Q} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (hL : admissible_growth L) (hM : admissible_growth M)
    (hQ : vanishes_with_type Γ C (fun π => Fin (M π)) Q) : norm_decomposition Γ fun π x => Set.range (Q π x) = clamped_quantized_step (X π x) (b π x) (L π) := by
  refine norm_decomposition.congr (R := fun π x => ∀ y : valuation_subring_data_reduced_basis_valuation ℂ (C π x).K, (∃ j, Q π x j = y) ↔ y.upper_tail_sup 0 (X π x).x ∧
    ¬y.val (X π x).x ∈ Set.range (b π x) ∧ ∃ t : Fin (s π) × Fin (s π) × Fin (L π + 1),
      y.val (X π x).x = b π x t.1 + (t.2.2 : ℕ) * (b π x t.2.1 - b π x t.1)) ?_ fun π x => ?_
  · refine H.pl.h_congr P.cur fun Γ' ρ y hy => ?_
    have P' := pull P ρ
    have frame_derivative_formula := H.pl.val P'.cur hy P'.x
    have hL' := hL.comp ρ.chain_from_atTop_convergence
    refine H.defs.iff (H.defs.h_def_8 (.fin (hM.comp ρ.chain_from_atTop_convergence)) fun Γ'' ρ' j => ?_) (H.defs.and
      (H.pl.ge P'.cur (.const 0) hy P'.x) (H.defs.and (H.defs.not (a_in_range_of_b H P' frame_derivative_formula))
        (H.defs.h_def_8 (.finprod_2 (.fin P'.card) (.finprod_2 (.fin P'.card) (fin_succ_nonempty hL'))) fun Γ'' ρ' t => ?_)))
    · exact H.pl.eq (P'.cur.pull ρ') ((hQ.pull ρ).forget_2 ρ' j) (hy.pull ρ')
    · have h1 := P'.adjoin_element_of_sequence.forget_2 ρ' fun π => (t π).1
      exact H.cutoff_function_def.eq (frame_derivative_formula.pull ρ') (H.cutoff_function_def.add h1 (H.cutoff_function_def.mul (H.cutoff_function_def.nat (fin_val_bounded (hL'.comp ρ'.chain_from_atTop_convergence)
        fun π => (t π).2.2)) (H.cutoff_function_def.sub (P'.adjoin_element_of_sequence.forget_2 ρ' fun π => (t π).2.1) h1)))
  · rw [Set.ext_iff]
    refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    exact ⟨fun ⟨i, j, l, h, e⟩ => ⟨(i, j, ⟨l, Nat.lt_succ_of_le h⟩), e⟩,
      fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩

theorem submodule_family_from_aux {w L : Γ.P → ℕ} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (hL : admissible_growth L) :
    norm_decomposition Γ fun π x => approximation_conditions_one_point_action_gl_transform (X π x) (s π) (w π) (L π) := by
  refine norm_decomposition.congr (R := fun π x => ∃ d ≤ L π, element_degree_as_nat ℂ (X π x).x ≤ d ∧ s π * w π * d + s π + d ≤ L π) ?_
    fun π x => by rw [agrees_on_finset_iff, frame_sum_formula H.element_degree_as_nat]
  exact H.defs.bracket_action_comp hL fun Γ' ρ d hd => H.defs.and (H.pl.degree_bounded (P.cur.pull ρ) hd (P.x.pull ρ)) (H.defs.pure _)

theorem basis_extension {w r : Γ.P → ℕ} {f} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (hw : admissible_growth w) (hr : admissible_growth r)
    (hf : bounded_and_interpolates_with_type Γ C (fun π => Fin (r π)) f) : norm_decomposition Γ fun π x => dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X π x) (w π) (f π x) :=
  H.defs.and (H.fn.indep P.cur (.fin hr) hf) (H.pl.triple_from_pair P.cur P.x hw (.fin hr) hf)

theorem descent_of_complex_function_property (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) {c} (hc : is_section_transcendence_main_implications Γ c) {ψ : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K → ℂ}
    (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q, vanishes_at_ratio Γ' (ρ.pull_2 C) Q → is_section_transcendence_main_implications Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    is_section_transcendence_main_implications Γ fun π x => fiber_sum_evaluation (X π x) (c π x) (ψ π x) :=
  H.pl.fiber_sum_evaluation P.cur (H.fn.sub P.cur P.x (H.fn.const P.cur hc)) (fun _ _ => sub_ne_zero.2 (frame_x_not_in_image _ _)) h

theorem property_for_triple_weighted_function (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) {l m n : Γ.P → ℕ} (hl : admissible_growth l) (hm : admissible_growth m) (hn : admissible_growth n) {φ}
    (hφ : bounded_and_interpolates Γ C φ) : is_section_transcendence_main_implications Γ fun π x => weighted_step_sum (X π x) (C π x).z (l π, m π, n π) (φ π x) := by
  refine descent_of_complex_function_property H P (H.cutoff_function_def.nat hl) (ψ := fun π x y => y.val (φ π x) * y.val ((C π x).z 0) ^ m π *
    y.val ((C π x).z 1) ^ n π) fun Γ' ρ Q hQ => ?_
  have c := P.cur.pull ρ
  exact H.cutoff_function_def.mul (H.cutoff_function_def.mul (H.pl.val c hQ (hφ.pull ρ)) (H.cutoff_function_def.pow (H.pl.val c hQ (H.fn.gen (fun _ => 0) c))
    (hm.comp ρ.chain_from_atTop_convergence))) (H.cutoff_function_def.pow (H.pl.val c hQ (H.fn.gen (fun _ => 1) c)) (hn.comp ρ.chain_from_atTop_convergence))

theorem property_for_bounded_element (frame_derivative_formula : Val.entropy_admissibility) {u φ} (P : algebraic_independence_bounding.frame_data_structure_transcendence_main_implications Γ C X s b) (hu : is_section_with_fiber Γ (fun π => Fin (s π)) u)
    (hφ : bounded_and_interpolates Γ C φ) (h : ∀ π x, tower_solution (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) :
    is_section_transcendence_main_implications Γ fun π x => prod_mk_2 (X π x) (b π x) (u π x) (φ π x) := by
  refine H.cutoff_function_def.graph fun Γ₁ ρ₁ a ha => norm_decomposition.congr ?_ fun π x => frame_coefficient_characterization frame_derivative_formula (h _ _).1 (h _ _).2 _ _
  refine H.defs.h_congr_2 fun Γ₂ ρ₂ r hr => ?_
  have P₂ := pull (pull P ρ₁) ρ₂
  have sum_problem_instance_parameters := (hu.pull ρ₁).pull ρ₂
  have φ₂ := (hφ.pull ρ₁).pull ρ₂
  refine H.defs.and (H.defs.h_congr fun symplectic_preserves_det h_rho_result_2 c hc => ?_) (H.cutoff_function_def.eq (ha.pull ρ₂)
    (H.cutoff_function_def.sum (finset_card_bounded P₂.card) fun symplectic_preserves_det h_rho_result_2 i _ => H.cutoff_function_def.mul (sum_problem_instance_parameters.forget_2 h_rho_result_2 i) (hr.forget_2 h_rho_result_2 i)))
  have P₃ := pull P₂ h_rho_result_2
  refine H.defs.imp (H.defs.not (a_in_range_of_b H P₃ hc)) (H.cutoff_function_def.eq (descent_of_complex_function_property H P₃ hc fun h_cutoff_contra h_cutoff Q hQ => ?_)
    (H.cutoff_function_def.sum (finset_card_bounded P₃.card) fun h_cutoff_contra h_cutoff i _ => ?_))
  · exact H.pl.val (P₃.cur.pull h_cutoff) hQ ((φ₂.pull h_rho_result_2).pull h_cutoff)
  · exact H.cutoff_function_def.div ((hr.pull h_rho_result_2).forget_2 h_cutoff i) (H.cutoff_function_def.sub (hc.pull h_cutoff) (P₃.adjoin_element_of_sequence.forget_2 h_cutoff i))

theorem construction_for_polynomial_evaluation {r n' a : Γ.P → ℕ} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) (hs : admissible_growth s) (hr : admissible_growth r) (hn : admissible_growth n') (ha : admissible_growth a)
    (hp : ∀ π j, mv_poly_size (p π j) ≤ a π) (hb : is_section_with_fiber Γ (fun π => Fin (s π)) b)
    (hu : is_section_with_fiber Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) :
    norm_decomposition Γ fun π x => singular_system_condition (p π) (b π x) (u π x) := by
  have d : is_section_with_fiber Γ (fun π => Fin (n' π) × Fin (s π)) fun π x j =>
      MvPolynomial.aeval (b π x) (MvPolynomial.pderiv j.2 (p π j.1)) := is_section_with_fiber.intro fun Γ' ρ j =>
    H.cutoff_function_def.aeval _ (((ha.add (ha.mul ha)).comp ρ.chain_from_atTop_convergence).weight_dominate fun π => partial_derivative_degree_bound_frame_solution_construction _ _ (hp _ _)) (hb.pull ρ)
  unfold singular_system_condition
  refine H.defs.and (H.defs.pure _) (H.defs.and (H.cutoff_function_def.indep (.fin hr) (.fin hs) hu) (H.defs.and
    (H.cutoff_function_def.indep (.fin hn) (.fin hs) d) (H.defs.h_defs_field (.fin hn) fun Γ₁ ρ₁ j => ?_)))
  refine H.defs.and (H.cutoff_function_def.eq (H.cutoff_function_def.aeval _ ((ha.comp ρ₁.chain_from_atTop_convergence).weight_dominate fun π => hp _ _) (hb.pull ρ₁)) H.cutoff_function_def.zero)
    (H.defs.h_defs_field (.fin (hr.comp ρ₁.chain_from_atTop_convergence)) fun Γ₂ ρ₂ l => ?_)
  refine H.cutoff_function_def.eq (H.cutoff_function_def.sum (finset_card_bounded ((hs.comp ρ₁.chain_from_atTop_convergence).comp ρ₂.chain_from_atTop_convergence)) fun symplectic_preserves_det h_rho_result_2 i _ => ?_) H.cutoff_function_def.zero
  exact H.cutoff_function_def.mul (((hu.pull ρ₁).pull ρ₂).forget_2 h_rho_result_2 fun π => (l _, i π))
    (((d.pull ρ₁).pull ρ₂).forget_2 h_rho_result_2 fun π => (j _, i π))

end bounded_height_framework.algebraic_independence_bounding.frame_solution_construction
