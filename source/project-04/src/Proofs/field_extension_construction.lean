import Proofs.valuation_submodule_constructions
import Proofs.transcendence_derivation_ext
import Proofs.derivation_wronskian_transfer

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.derivation_wronskian_transfer.C
open IntermediateField Set Submodule transcendence_bounded_freeness.dual_pair_separation.J derivation_approximation_framework.graph_ring_hom_valuation derivation_approximation_framework.filtered_submodule_leading_term_transcendence
open derivation_approximation_framework (tangent_space_structure field_extension_finitely_generated cone_small_valuation derivation_on_ideal_derivation_extension_algebraic Box sl2_triple_quadratic_forms algebraic_elements_in_bottom ht project_2 char_zero_extension transcendence_basis_glue)
open transcendence_main_conjectures.C (digit_decomposition_quadratic_forms C_valuation_submodule_constructions_2 filtration_structure_valuation_submodule_constructions C_valuation_submodule_constructions_5 finite_trivializing_set_exists pull det_valuation)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem main_extension_construction (main_conjecture_implies_lifting_approximation : derivation_approximation_framework.lifting_and_approximation_property) (witt_vector_axioms_from_structural_hypotheses : transcendence_main_conjectures.C.witt_vector_compatibility_under_map) (valuation_characterization_via_subrings_gauss_valuation_construction_2 : transcendence_main_conjectures.C.valuation_characterization_via_subrings_valuation_submodule_constructions) (filtration_existence_under_valuation_hypotheses : transcendence_main_conjectures.C.filtration_existence_under_map) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (coepp_transfer : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) {k K M F σ β κ : Type} [Field k] [CharZero k] [Field K] [Field M] [Field F]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra k F] [Algebra F M] [IsScalarTower k F M] [Algebra dual_algebraic_closure_Q k] [Algebra dual_algebraic_closure_Q F] [IsScalarTower dual_algebraic_closure_Q k F]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {z : σ → K} {D : σ → Derivation k K K} {y : M} {E : Option σ → Derivation k M M} (f : tangent_space_structure z D)
    (top : adjoin K {y} = ⊤) (lift_to_zmod_p_pow : tangent_space_structure (Option.elim · y (algebraMap K M ∘ z)) E) (monotone_in_g_independence_valuation : field_extension_finitely_generated dual_algebraic_closure_Q k) (ge : algebraic_elements_in_bottom k K) {μ : ValuationSubring K → ℕ} (pull_preserves_finite_type : finite_trivializing_set_exists k μ) {n N : ℕ}
    (bounded_function_finset : Box k F (digit_decomposition_quadratic_forms D μ y n : Set M) N) {s : β → F} {v : κ → M} {is_special_valuation_point : κ → Derivation F M M} (main_composite_result_from_isomorphism : IsTranscendenceBasis dual_algebraic_closure_Q s) (integrated_slice_measure : tangent_space_structure v is_special_valuation_point) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra M S) (_ : Algebra F S) (_ : Algebra dual_algebraic_closure_Q S) (_ : IsScalarTower F M S) (_ : IsScalarTower dual_algebraic_closure_Q F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation dual_algebraic_closure_Q S S) (a c : M), tangent_space_structure (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap M S ∘ v))) Δ ∧ a ≠ 0 ∧ (y ^ 2)⁻¹ * c ≠ 0 ∧
      (∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ m g, cone_small_valuation E O m g 1 → cone_small_valuation is_special_valuation_point O m (g * c ^ m) 1) ∧ ∀ p (x : Fin p → M), ∃ Ψ : ℕ → ℕ → Submodule F S,
        filtration_structure_valuation_submodule_constructions Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ ∧ sl2_triple_quadratic_forms (Ψ n 0) (algebraMap M S a) ξ N ∧ (∀ w, ∀ g ∈ digit_decomposition_quadratic_forms D μ y w, algebraMap M S g ∈ Ψ w 0) ∧
        (IsEmpty κ → ∀ w, (∀ i, ξ i ∈ Ψ w 0) → Algebra.IsAlgebraic (adjoin k (digit_decomposition_quadratic_forms D μ y w : Set M)) M) ∧
        ∀ w, ∀ q ∈ digit_decomposition_quadratic_forms D μ y w, (∀ i, q * x i ∈ digit_decomposition_quadratic_forms D μ y w) → ∀ w' d g, algebraMap M S g ∈ Ψ w' d → q ^ d * g ∈ span F (digit_decomposition_quadratic_forms D μ y (w' + w * d) : Set M) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, index_map_x, j, a, fr, poly_size_bound, hξ, finite_index_sup_implies_fg, tt, transcendence_basis_valuation_lt_one, un, value_group_s, lo, hc, hs, hx, hj, hF, independent_2, hV, a0, hγ⟩ :=
    main_conjecture_implies_lifting_approximation k F M monotone_in_g_independence_valuation lift_to_zmod_p_pow.fg (property_transfer_to_module f.tb ge top lift_to_zmod_p_pow.tb) _ N bounded_function_finset β κ s v main_composite_result_from_isomorphism integrated_slice_measure.tb
  have := char_zero_extension k Ω
  obtain ⟨formal_etale_algebraic_uniqueness, next_n_formula, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q L finite_index_sup_implies_fg _ _ transcendence_basis_valuation_lt_one.1).1
  obtain ⟨c, E', c0, g', tr, tg⟩ := main_wronskian_valuation_bound lifted_char_poly_eval coepp_transfer lift_to_zmod_p_pow poly_size_bound integrated_slice_measure fr tt hξ next_n_formula
  obtain ⟨K', j', fr', h_sub_3, hj', top'⟩ := sub_2 j f.tb top fr.1 (g'.tb.1.comp some (Option.some_injective σ))
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval Ω K' (finite_gen_transfer_via_alg_hom j' f.fg fr'.1) _ _ h_sub_3).1
  obtain ⟨𝒱, I, good_subring_from_det_bound, index_embedding_x, mU⟩ := valuation_characterization_via_subrings_gauss_valuation_construction_2 Ω K' L σ _ D' (j y) E' f' top' (by rw [opt j j' hj' y z]; exact g') (pull μ j'.toRingHom)
  have R : ∀ w, digit_decomposition_quadratic_forms D' (pull μ j'.toRingHom) (j y) w = span Ω (j '' digit_decomposition_quadratic_forms D μ y w) := span_set j hj' (fun m => (witt_vector_axioms_from_structural_hypotheses k Ω K' K j' ge fr' σ z D D' f f').1 μ m pull_preserves_finite_type) y
  simp only [R] at mU
  have h_theta_ne_zero : (y ^ 2)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (lift_to_zmod_p_pow.tb.1.ne_zero none))) c0
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ v) i, h⟩ = Sum.elim index_map_x (algebraMap M S ∘ v) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨adjoin_finset_is_finitely_generated, h_adjugate_property⟩ := transcendence_basis_preservation valuation_extension_property_instance finite_index_sup_implies_fg transcendence_basis_valuation_lt_one value_group_s lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, lifted_char_poly_result, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q S adjoin_finset_is_finitely_generated _ _ h_adjugate_property).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, index_map_x, Δ, a, c, lifted_char_poly_result, a0, h_theta_ne_zero, tr, fun p x => ?_⟩
  obtain ⟨ε, hε⟩ := ring_hom_sum_decomposition (u := algebraMap Ω L ∘ t) (s := algebraMap F S ∘ s) hs hY
  have gj : ∀ g, (j g, algebraMap M S g) ∈ A_is_normal φ := fun g => projection_in_sort.2 (hj g)
  obtain ⟨hΘ, h_grid_option⟩ : ∃ h, φ ⟨algebraMap Ω L (t none) * ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)), h⟩ = algebraMap M S ((y ^ 2)⁻¹ * c) :=
    projection_in_sort.1 (by rw [mul_inv_cancel_left₀ un.1]; exact gj _)
  obtain ⟨Ψ, index_map_fin2_to_fin7, hΨ⟩ := filtration_existence_under_valuation_hypotheses L S (Option β ⊕ τ ⊕ κ) (β ⊕ τ ⊕ κ) O φ (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) (Sum.inl none) formal_etale_algebraic_uniqueness ε _ Δ value_group_s lo hc next_n_formula transcendence_basis_valuation_lt_one un hε lifted_char_poly_result 𝒱 I ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)) (j y) hΘ F (Fin p)
    (fun i => ⟨j (x i), (hj (x i)).1⟩) (fun U m => ⟨derivation_approximation_framework.derivation_on_ideal_derivation_extension_algebraic.val_tendsto_inf (good_subring_from_det_bound U m).1, tg U y _ (tt.1.ne_zero none) (good_subring_from_det_bound U m).1 (good_subring_from_det_bound U m).2⟩) index_embedding_x (h_grid_option.trans_ne ((map_ne_zero _).2 h_theta_ne_zero))
    (hF.le.trans (image_mono fun g q U m => by
      obtain ⟨r, q⟩ := q
      rw [← q]
      exact (good_subring_from_det_bound U m).1.2 r))
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap M S ∘ x := funext fun i => (hj (x i)).2
  replace index_map_fin2_to_fin7 : filtration_structure_valuation_submodule_constructions Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ := by rw [← ex, ← h_grid_option]; exact index_map_fin2_to_fin7
  have psi_iff_exists_g : ∀ w d b, b ∈ Ψ w d ↔ ∃ g, ((∀ U ∈ 𝒱, U.valuation g ≤ ht (j ∘ x) U ^ d) ∧ I.valuation g ≤ I.valuation (j y) ^ w * ht (j ∘ x) I ^ d) ∧ (g, b) ∈ A_is_normal φ := fun w d b => by
    rw [← SetLike.mem_coe, hΨ, mem_val_image_iff_exists_pair]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' digit_decomposition_quadratic_forms D μ y w), (g, b) ∈ A_is_normal φ := fun w b => by
    simp only [psi_iff_exists_g, pow_zero, mul_one, mU, ValuationSubring.valuation_le_one_iff]
  refine ⟨Ψ, index_map_fin2_to_fin7, ⟨(map_ne_zero _).2 a0, fun γ l => (m0 _ _).2 (mem_val_image_iff_exists_pair.1 (hγ γ l))⟩, fun w g m => (m0 _ _).2 ⟨j g, subset_span ⟨g, m, rfl⟩, gj g⟩, fun _ w h => ?_, fun w q q_bracket_bound pm_identity w' d g h => ?_⟩
  · choose G m e' using fun i => (m0 _ _).1 (h i)
    refine algebraic_extension_from_transcendence j _ (transcendence_basis_glue poly_size_bound integrated_slice_measure.tb) (up (φ := φ) (E := M) (fun c b h => ?_) e' independent_2) (fun i => span_implies_adjoin (m i)) (by simp)
    obtain ⟨d, rfl⟩ := hF.ge (mem_val_image_iff_exists_pair.2 ⟨_, ⟨c, rfl⟩, h⟩)
    exact ⟨_, (IsScalarTower.algebraMap_apply F M S d).symm⟩
  · obtain ⟨G, ⟨box_power, box_scalar_multiple⟩, e'⟩ := (psi_iff_exists_g _ _ _).1 h
    have p1 := (mU w _).1 (subset_span ⟨q, q_bracket_bound, rfl⟩)
    have p2 := fun i => (mU w (j q * (j ∘ x) i)).1 (subset_span ⟨_, pm_identity i, map_mul _ _ _⟩)
    refine reduction_map_lift_addMonoidHom independent_2 (hV _ (mem_val_image_iff_exists_pair.2 ⟨j q ^ d * G, (mU _ _).2 ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩, ?_⟩))
    · exact (filtered_product_with_inverse_valuation ((U.valuation_le_one_iff _).2 (p1.1 U m)) (fun i => (U.valuation_le_one_iff _).2 ((p2 i).1 U m)) ((box_power U m).trans_eq (one_mul _).symm)).trans_eq (by rw [one_pow, one_mul])
    · rw [pow_add, pow_mul]
      exact filtered_product_with_inverse_valuation p1.2 (fun i => (p2 i).2) box_scalar_multiple
    · rw [map_mul, ← map_pow]
      exact mul_mem (gj (q ^ d)) e'
theorem main_result_prop (main_conjecture_implies_lifting_approximation : derivation_approximation_framework.lifting_and_approximation_property) (witt_vector_axioms_from_structural_hypotheses : transcendence_main_conjectures.C.witt_vector_compatibility_under_map) (valuation_characterization_via_subrings_gauss_valuation_construction_2 : transcendence_main_conjectures.C.valuation_characterization_via_subrings_valuation_submodule_constructions) (filtration_existence_under_valuation_hypotheses : transcendence_main_conjectures.C.filtration_existence_under_map) (scalar_tower_composition : transcendence_main_conjectures.C.module_membership_property) (valuation_main_construction_from_hypotheses : transcendence_main_conjectures.C.valuation_subring_implication_valuation_submodule_constructions) (valuation_to_finite_sequence_result : transcendence_main_conjectures.C.valuation_to_finite_sequence) (atom_2 : transcendence_main_conjectures.C.graded_algebra_growth_property) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (coepp_transfer : derivation_approximation_framework.multivariate_polynomial_vanishing_condition)
    (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.C.box_span_membership_property := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top lift_to_zmod_p_pow _ μ l F _ _ _ _ monotone_in_g_independence_valuation ge _ pull_preserves_finite_type lw lam W trivial_type_class bounded_function_finset
  classical
  have := char_zero_extension k F
  let _ : Algebra dual_algebraic_closure_Q F := ((algebraMap k F).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k F := .of_algebraMap_eq fun _ => rfl
  have main_upper_bound_expression : field_extension_finitely_generated k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := bounded_function_finset
    exact T.fg
  have quadratic_form_expr := derivation_approximation_framework.field_extension_finitely_generated.top F lift_to_zmod_p_pow.fg
  obtain ⟨β, _, s, main_composite_result_from_isomorphism⟩ := derivation_approximation_framework.nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer (monotone_in_g_independence_valuation.trans main_upper_bound_expression)
  have := Fintype.ofFinite β
  refine ⟨fun value_group_s => ?_, fun ι κ _ _ b g w m m0 hb hh => ?_⟩
  · let v : Empty → M := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) M := ⟨fun a => by
      obtain ⟨c, rfl⟩ := value_group_s a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range v)) c)⟩
    obtain ⟨is_special_valuation_point, integrated_slice_measure, -⟩ := (lifted_char_poly_eval F M quadratic_form_expr _ _ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v (by simp))).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, lifted_char_poly_result, a0, h_theta_ne_zero, -, H⟩ := main_extension_construction main_conjecture_implies_lifting_approximation witt_vector_axioms_from_structural_hypotheses valuation_characterization_via_subrings_gauss_valuation_construction_2 filtration_existence_under_valuation_hypotheses lifted_char_poly_eval coepp_transfer valuation_extension_property_instance f top lift_to_zmod_p_pow monotone_in_g_independence_valuation ge pull_preserves_finite_type bounded_function_finset main_composite_result_from_isomorphism integrated_slice_measure
    obtain ⟨Ψ, index_map_fin2_to_fin7, main_bounded_result, -, H, -⟩ := H 0 Fin.elim0
    refine H inferInstance _ fun i => ?_
    obtain ⟨g, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := derivation_module_membership rfl lifted_char_poly_result value_group_s h_theta_ne_zero trivial_type_class main_bounded_result.1 main_bounded_result.2 i
    exact four_arg_typed_product _ (index_map_fin2_to_fin7.ext _ 1 g W 1 lam (lam * W) 0 q_bracket_bound trivial_type_class rfl 0 (by simp) (by rwa [mul_comm W lam, mul_zero]) ev_negation_identity)
  · obtain ⟨κ', _, v, instance_transfer⟩ := derivation_approximation_framework.nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer quadratic_form_expr
    have := Fintype.ofFinite κ'
    obtain ⟨is_special_valuation_point, integrated_slice_measure, -⟩ := (lifted_char_poly_eval F M quadratic_form_expr _ _ instance_transfer).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, lifted_char_poly_result, a0, h_theta_ne_zero, tr, H⟩ := main_extension_construction main_conjecture_implies_lifting_approximation witt_vector_axioms_from_structural_hypotheses valuation_characterization_via_subrings_gauss_valuation_construction_2 filtration_existence_under_valuation_hypotheses lifted_char_poly_eval coepp_transfer valuation_extension_property_instance f top lift_to_zmod_p_pow monotone_in_g_independence_valuation ge pull_preserves_finite_type bounded_function_finset main_composite_result_from_isomorphism integrated_slice_measure
    obtain ⟨N, x, h_relation⟩ := valuation_to_finite_sequence_result F M quadratic_form_expr κ' v is_special_valuation_point integrated_slice_measure ι κ _ b g m (valuation_main_construction_from_hypotheses F M quadratic_form_expr κ' v is_special_valuation_point integrated_slice_measure ι κ _ b g m m0 h_theta_ne_zero fun O d j h => ⟨fun π u => by
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact tr O d _ _ ((hh O d j h).1 π u), fun q => by
      rw [mul_pow, ← mul_assoc]
      exact tr O d _ _ ((hh O d j h).2 q)⟩)
    obtain ⟨Ψ, index_map_fin2_to_fin7, main_bounded_result, mem, -, H⟩ := H N x
    obtain ⟨d, hd⟩ := scalar_tower_composition F M S β τ κ' s ξ v is_special_valuation_point Δ main_composite_result_from_isomorphism integrated_slice_measure lifted_char_poly_result N x Ψ ι κ _ a b g m w lam W index_map_fin2_to_fin7 h_theta_ne_zero h_relation (fun i => mem _ _ (hb i)) ⟨main_bounded_result.1, fun γ h => main_bounded_result.2 γ fun i => (h i).trans (by omega)⟩
    obtain ⟨v1, J₀, -, v2, -⟩ := atom_2 k K M σ z D y E f top lift_to_zmod_p_pow μ l pull_preserves_finite_type lw
    obtain ⟨w₀, q, q0, q_bracket_bound, pm_identity⟩ := den (U := digit_decomposition_quadratic_forms D μ y) (subset_span ⟨0, le_rfl, 1, subset_span fun O _ π _ => derivation_approximation_framework.pred_zero_iff.2 (by simp), by simp⟩) (fun c c' => (v1 c c').2) v2 x Finset.univ
    refine ⟨w₀ * d, fun J => ⟨q ^ d * a ^ (m * J), mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0), fun u h => ?_⟩⟩
    rw [mul_assoc (q ^ d)]
    exact H w₀ q q_bracket_bound (fun i => pm_identity i (Finset.mem_univ i)) _ d _ (hd J u h)
end transcendence_main_conjectures.derivation_wronskian_transfer.C
