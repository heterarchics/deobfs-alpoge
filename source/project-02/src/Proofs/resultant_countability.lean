import Proofs.pullback_section_construction
import Proofs.frame_implication_chain

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.indexed_bundle_construction

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework MvPolynomial
open scoped Classical

section
variable {P : Type} [has_nat_size P] {S : P → hyperbolic_graph_data} {n : P → ℕ}

theorem multivariate_resultant_decomposition (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (hS : admissible_growth S) (hn : admissible_growth n) :
    uniformly_definable ((reduction_problem_data.lift_to_extended_index P).color_count fun π => independent_pair_structure (S π) (n π) ⊕ configuration_type_transcendence_size_parameter_2 (S π)) fun _ x C =>
      is_pull_family (x.2 ∘ .inl) (x.2 ∘ .inr) C.z := fun _ ρ _ hC =>
  have h := (perturbation_weight.defs.var (Γ := .lift_to_extended_index P) fun π => independent_pair_structure (S π) (n π) ⊕ configuration_type_transcendence_size_parameter_2 (S π)).pull ρ
  nonvanishing_indexed_bundle_construction perturbation_weight wl hC (hS.comp ρ.chain_from_atTop_convergence) (hn.comp ρ.chain_from_atTop_convergence) (.intro fun _ ρ' j => (h.forget_2 ρ' fun π => .inl (j π) :))
    (.intro fun _ ρ' j => (h.forget_2 ρ' fun π => .inr (j π) :))

theorem bounded_degree_multivariate_construction (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (hS : admissible_growth S) (hn : admissible_growth n) {n' a : P → ℕ} (hn' : admissible_growth n') (ha : admissible_growth a)
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (S π).s) ℤ) (hp : ∀ π j, mv_poly_size (p π j) ≤ a π) :
    bundle_section_predicate (fun π => independent_pair_structure (S π) (n π) ⊕ configuration_type_transcendence_size_parameter_2 (S π)) fun π => uniform_shift_bound_section_bundle_quotient (p π) := by
  have h := perturbation_weight.defs.var (Γ := .lift_to_extended_index P) fun π => independent_pair_structure (S π) (n π) ⊕ configuration_type_transcendence_size_parameter_2 (S π)
  have hc : is_section_with_fiber ((reduction_problem_data.lift_to_extended_index P).color_count fun π => independent_pair_structure (S π) (n π) ⊕ configuration_type_transcendence_size_parameter_2 (S π)) (fun π => independent_pair_structure (S π) (n π))
      fun _ x => x.2 ∘ .inl := .intro fun _ ρ j => (h.forget_2 ρ fun π => .inl (j π) :)
  have h1 := wl.construction_for_polynomial_evaluation (Γ := (reduction_problem_data.lift_to_extended_index P).color_count fun π => independent_pair_structure (S π) (n π) ⊕ configuration_type_transcendence_size_parameter_2 (S π)) p (closure_and_parts hS).s (closure_and_parts hS).r hn'
    ha hp (section_to_fin_index hc) (section_to_product_fin_index hc)
  have h2 := perturbation_weight.cur.ex (Γ := (reduction_problem_data.lift_to_extended_index P).color_count fun π => independent_pair_structure (S π) (n π) ⊕ configuration_type_transcendence_size_parameter_2 (S π)) ((admissible_growth.const 2).mul hn)
    (multivariate_resultant_decomposition perturbation_weight wl hS hn)
  exact perturbation_weight.defs.and h1 h2

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem box_injective_x : Function.Injective (box (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (DFunLike.congr_fun h 0)) (Fin.ext (DFunLike.congr_fun h 1))

theorem aeval_monomial_expansion_indexed_bundle_construction (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) :
    aeval z (∑ t, monomial (box t) (a t)) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Algebra.smul_def]
  rfl

theorem monomial_sum_coefficient_extraction_indexed_bundle_construction (a : Fin (n + 1) × Fin (n + 1) → k) (t) :
    (∑ t, monomial (box t) (a t) : MvPolynomial (Fin 2) k).coeff (box t) = a t := by
  simp [coeff_monomial, box_injective_x.eq_iff]

theorem coefficients_satisfy_vanishing_predicate {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : smooth_proper_integral_curve.quadratic_extension_data n z G) :
    auxiliary_polynomial_system_height_bound_transcendence (fun t : Fin (n + 1) × Fin (n + 1) => G.coeff (box t)) z := by
  have e : G = ∑ t : Fin (n + 1) × Fin (n + 1), monomial (box t) (G.coeff (box t)) := by
    ext μ
    by_cases hμ : ∃ t : Fin (n + 1) × Fin (n + 1), box t = μ
    · obtain ⟨t, rfl⟩ := hμ
      rw [monomial_sum_coefficient_extraction_indexed_bundle_construction]
    · have h0 : G.coeff μ = 0 := by
        by_contra h0
        have h1 (j) : μ j ≤ n := (monomial_le_degreeOf j (mem_support_iff.mpr h0)).trans
          ((degreeOf_le_totalDegree G j).trans h.2.2.2)
        exact hμ (box_surjective μ (h1 0) (h1 1))
      push Not at hμ
      simp [h0, coeff_monomial, hμ]
  refine ⟨fun h0 => h.2.1 ?_, ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun t _ => by rw [show G.coeff (box t) = 0 from congrFun h0 t, map_zero]
  · rw [← aeval_monomial_expansion_indexed_bundle_construction, ← e]
    exact h.2.2.1

variable {S : hyperbolic_graph_data}

theorem core_set_countability [alg_closed_char_zero_with_transcendental_ext k K] (mv_poly_add_coeff : permutation_agreement_data) (c : independent_pair_structure S n → k) {z : Fin 2 → K} {X : Frame k K}
    {e : ∀ w, Fin (dim S.g w) → K} (hf : frame_branch_basis_condition S.g S.n₀ S.n₁ S.L S.L z X (adjoin_element_of_sequence c) e) : {t | Core c X e t}.Countable := by
  rcases Set.eq_empty_or_nonempty {t | Core c X e t} with h | ⟨_, f, Q, o, -⟩
  · rw [h]
    exact Set.countable_empty
  obtain ⟨Z, morphism_evaluation_at_points⟩ := mv_poly_add_coeff k K S.g S.n₀ S.n₁ S.m S.s S.r S.L S.L S.L' S.L₁ z X _ e (extract_r_s_component c) hf o.low.2.2.2 o.submodule_family_from_aux.2.1
    o.submodule_family_from_aux.2.2 _ _ o.basis.1 o.basis.2
  let T := Subfield.closure ((Z : Set k) ∪ Set.range c)
  have hT : (T : Set k).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr
      (Z.countable_toSet.union (Set.countable_range c))) le_rfl))
  have hc (i) : c i ∈ T := Subfield.subset_closure (.inr ⟨i, rfl⟩)
  refine (Set.countable_pi fun _ : configuration_type_transcendence_size_parameter_2 S => hT).mono ?_
  rintro _ ⟨f', Q', o', rfl⟩ i
  refine xi_l_in_extended_set (morphism_evaluation_at_points T (fun a ha => Subfield.subset_closure (.inl ha)) S.A _ (image_subalgebra_adjoin c) S.M S.M' S.M₁ S.σ S.σ' S.σ₁
    _ _ _ _ _ (fun _ => hc _) (fun ν w i j => ?_) (build_structured_object c X e f' Q') rfl o').1 i
  unfold image_subalgebra_adjoin
  split_ifs
  exacts [hc _, T.zero_mem]

theorem solution_set_countability [alg_closed_char_zero_with_transcendental_ext k K] (mv_poly_add_coeff : permutation_agreement_data) (reflection_fixes_v : countability_condition) (c : independent_pair_structure S n → k) (z : Fin 2 → K) :
    {t | is_pull_family c t z}.Countable := by
  obtain ⟨h1, h2⟩ := reflection_fixes_v k K z S.g S.n₀ S.n₁ S.L S.s
  refine (h1.biUnion fun X _ => ((h2 X).2 (adjoin_element_of_sequence c)).biUnion (t := fun f _ => {t | Core c X (local_data_update f) t}) ?_).mono ?_
  · rintro _ ⟨e, hf, rfl⟩
    rw [core_invariant_under_extension]
    exact core_set_countability mv_poly_add_coeff c hf
  · rintro t ⟨-, X, e, hf, ht⟩
    obtain ⟨j, l, l', -, -, hx⟩ := hf.x
    refine Set.mem_iUnion₂.mpr ⟨X, ⟨j, l, l', hx⟩, Set.mem_iUnion₂.mpr ⟨_, ⟨e, hf, rfl⟩, ?_⟩⟩
    rwa [core_invariant_under_extension]

theorem exists_frame_bound (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (mv_poly_add_coeff : permutation_agreement_data) (reflection_fixes_v : countability_condition) {n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) :
    thin_condition Sum.inl (uniform_shift_bound_section_bundle_quotient (n := n) p) := by
  intro c
  by_cases h0 : (fun i => c (.inl i)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨-, C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := perturbation_weight.cur.list (∑ t, monomial (box t) (c (.inl t))) fun h => h0 (funext fun t => by
    have := monomial_sum_coefficient_extraction_indexed_bundle_construction (fun i => c (.inl i)) t
    rw [h] at this
    exact this.symm)
  refine (Set.countable_iUnion fun i => (solution_set_countability mv_poly_add_coeff reflection_fixes_v c (T i).z).image (Sum.elim c)).mono ?_
  rintro y ⟨⟨-, C, -, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((aeval_monomial_expansion_indexed_bundle_construction _ _).trans h.1.2)
  exact Set.mem_iUnion.mpr ⟨i, y ∘ .inr, (hi _ _ (multivariate_resultant_decomposition (P := Unit) perturbation_weight wl (.const S) (.const n)) () (⟨⟩, y)).mp h,
    Sum.elim_comp_inl_inr y⟩

end

theorem ring_homomorphism_existence_for_evaluation (li : Lift) (eval_composed_with_w_nonzero : base_change_mth_power) (instance_schmidt_bass_valuation_theory_3 : ultraproduct_pushforward_property) (ta : trivial_square_zero_spec) {S : hyperbolic_graph_data} {n n' : ℕ} {K : Type} [Field K]
    [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] {p : Fin n' → MvPolynomial (Fin S.s) ℤ} {c : independent_pair_structure S n → dual_algebraic_closure_Q} {t : configuration_type_transcendence_size_parameter_2 S → dual_algebraic_closure_Q}
    {z : Fin 2 → K} (hz : adjoin dual_algebraic_closure_Q (Set.range z) = ⊤) (ht : singular_system_condition p (adjoin_element_of_sequence c) (extract_r_s_component c)) (h : is_pull_family c t z) :
    ∃ σ : dual_algebraic_closure_Q →+* ℂ, uniform_shift_bound_section_bundle_quotient p (σ ∘ Sum.elim c t) := by
  obtain ⟨hm, X, e, hf, f, Q, o, rfl⟩ := h
  obtain ⟨σ, C, j, X', sp, h1, h2, hl, hs, h3, -⟩ := li K z X hz
  obtain ⟨h4, h5⟩ := h3 n _ hm
  have reduction_coordinate_height_dichotomy := eval_composed_with_w_nonzero Unit _ dual_algebraic_closure_Q K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs _ _ _ _ _ z _ _ e hf
  have h7 := instance_schmidt_bass_valuation_theory_3 Unit _ dual_algebraic_closure_Q K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs S _ rfl o
  have z_sub_x_ne_zero := (ta dual_algebraic_closure_Q _ _ _ p (adjoin_element_of_sequence c) (extract_r_s_component c)).2 Unit ℂ _ _ hl.const
  obtain ⟨_, reduction_coordinate_height_dichotomy, ⟨h7, mul_le_scaled_4⟩, z_sub_x_ne_zero⟩ := (reduction_coordinate_height_dichotomy.and (h7.and z_sub_x_ne_zero)).exists
  have h_sub_ne_zero : (build_structured_object c X e f Q).push X' σ j sp = build_structured_object (σ ∘ c) X' (fun w i => j (e w i)) (j ∘ f) (sp ∘ Q) := by
    unfold build_structured_object geometric_setup_linear_recurrence_and_polynomial_bounds.push
    congr 1
    funext ν w i
    obtain ⟨_, h⟩ := (structure_good_function.bounded_hull hl (image_subalgebra_adjoin c ν w i) (e w)).exists
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    unfold image_subalgebra_adjoin
    split_ifs <;> simp
  rw [h_sub_ne_zero] at h7 mul_le_scaled_4
  refine ⟨σ, z_sub_x_ne_zero.mpr ht, C, h5, h4, X', fun w i => j (e w i), h1 ▸ reduction_coordinate_height_dichotomy, j ∘ f, sp ∘ Q, h7, ?_⟩
  exact ((congrArg mv_polynomial_var_image mul_le_scaled_4).trans (eval_index_naturality _ _)).symm

theorem dependent_sequence_existence (sp : ultraproduct_transfer_framework.entropy_admissibility) (en : range_finiteness_condition) (no : sub_equiv_mapped_inductive) : uniform_property_scheme_main_conjecture_and_valuation_frame fun k _ _ _ _ g n₀ n₁ m s r L L' L₁ X b e u =>
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k),
    (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ weight_set n₀ n₁, (c ν w).det ≠ 0) → ∃ M ≤ s * s * (L + 1) * degree_2 X,
      ∃ M' ≤ s * s * (L' + 1) * degree_2 X, ∃ M₁ ≤ s * s * (L₁ + 1) * degree_2 X, ∃ σ σ' σ₁ f f₁ Q Q' Q₁,
        geometric_setup_linear_recurrence_and_polynomial_bounds.frame_data_conditions (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
          ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ := by
  intro k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, hM, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', hM', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, hM₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := exists_power_basis sp X hf.genus_2 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h) h).1
  obtain ⟨σ₁, f₁', exponential_size_bound, product_le_exponential⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h₁) h₁).1
  have hw := (weight_ge_two n₀ n₁).2.2.2.2
  have shift_two_2 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.submodule_family_from_aux.1 hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h) h
  obtain ⟨σ, e', c1, c2⟩ := (shift_two_2 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ weight_set n₀ n₁) := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.genus_2,
    hf.branch, ⟨hQ, hQ', hQ₁⟩, ⟨hf.submodule_family_from_aux.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((shift_two_2 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩,
    ⟨a1, exponential_size_bound⟩, a2, product_le_exponential⟩

end bounded_height_framework.algebraic_independence_bounding.indexed_bundle_construction
