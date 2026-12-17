module

public import Proofs.parameterized_level_map

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.ultrapower_structure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.ultrapower_structure (group_action_commutes_with_limit)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.ultrapower_structure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule (compatible_pair_structure Tag rank_invariant_under_action hom_commutes_with_weighted_sum basis_vector_is_finite_support sum_of_two_basis_elements_satisfies_property)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule (property_invariant_under_scalar sub_step_sup_def)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule.Tag
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule.Tag (move)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule.Tag
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (basis_eval_at_index_probabilistic_independence_bounds basis_vector_is_finite_support invariant_under_b_change)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule

open normed_smul_metric_space katet_metric_space finite_strict_complete_distance Submodule

section quotient_invertibility_section

variable {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem weighted_sup_split_by_predicate (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : sub_step_sup_def t (fun i => if c i then x i else y i) α =
      sub_step_sup_def (fun k i => if c i then t k i else 0) x α ⊔
        sub_step_sup_def (fun k i => if c i then 0 else t k i) y α := by
  simp only [sub_step_sup_def, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  split_ifs <;> simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing] <;>
    rw [show Matrix.of (fun _ _ => (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot] <;> simp

theorem norm_invariant_under_equiv_evaluation_maps_and_complement_decomposition (ψ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), theta_log_map (M := N) (ψ.app ι S) = theta_log_map S) {a b : N.F}
    (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (ha : lift_filter_from_submodule ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, lift_filter_from_submodule ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, lift_filter_from_submodule ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (x i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (y i))
    (k' : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (x' i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : theta_log_map (sub_step_sup_def t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      theta_log_map (sub_step_sup_def t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a (lift_filter_from_submodule ψ (hψ Unit) b) := ha ▸ finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation ψ _ o
  have scalar_coefficient_map := fun i => finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 ψ (hψ Unit) o (k i).1
  have period_domain_implies_product_expansion := fun i => finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at scalar_coefficient_map period_domain_implies_product_expansion
  rw [← hψ κ (sub_step_sup_def t (fun i => if c i then x i else y i ⊞₂ b) α), hom_commutes_with_weighted_sum ψ (hψ Unit)]
  have e : (fun i => lift_filter_from_submodule ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ lift_filter_from_submodule ψ (hψ Unit) b :=
    funext fun i => by split_ifs <;> simp [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, hx, hy]
  rw [e, weighted_sup_split_by_predicate, weighted_sup_split_by_predicate]
  exact invariant_under_b_change o o' x' y' (fun i => ⟨(k' i).1, scalar_coefficient_map i⟩) (fun i => ⟨(k' i).2, period_domain_implies_product_expansion i⟩) _ _ α α

end quotient_invertibility_section

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem divisibility_monotone_in_degree_evaluation_maps_and_complement_decomposition {R : Type} [CommRing R] {g : eventually_identity_linear_equiv_subgroup R} {d d' : ℕ} (h : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hd : d ≤ d') :
    eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d' := by
  refine ⟨fun l hl => h.1 l (hd.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hl' | hl'
  · exact (h.2 l hl').trans (Finset.range_subset_range.2 hd)
  · rw [h.1 l hl']
    exact Finsupp.support_single_subset.trans (by simpa using hl)

theorem map_of_root_space_le_full {g : eventually_identity_linear_equiv_subgroup (ZMod p)} {d : ℕ} (h : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) :
    (local_data_structure_p_adic_valuation_galois_2 p d).map g.1.toLinearMap ≤ local_data_structure_p_adic_valuation_galois_2 p d := by
  conv_lhs => rw [local_data_structure_p_adic_valuation_galois_2, Finsupp.supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_trunc_iff_support_subset.2 (h.2 i (by simpa using hi))

theorem map_of_root_space_eq_full {g : eventually_identity_linear_equiv_subgroup (ZMod p)} {d : ℕ} (h : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (h' : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g⁻¹ d) :
    (local_data_structure_p_adic_valuation_galois_2 p d).map g.1.toLinearMap = local_data_structure_p_adic_valuation_galois_2 p d := by
  exact le_antisymm (map_of_root_space_le_full h) fun v boolean_component_weight =>
    ⟨(g⁻¹).1 v, map_of_root_space_le_full h' ⟨v, boolean_component_weight, rfl⟩, g.1.apply_symm_apply v⟩

theorem span_join_identity (d d' : finsupp_zmod_p p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self d))
      (mem_sup_right (mem_span_singleton_self d'))
  · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (d + d')))
      (mem_sup_right (mem_span_singleton_self d'))

private theorem span_of_nonzero_and_zero_are_trivial_intersection {u v : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hu : φ u ≠ 0) (boolean_component_weight : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ => ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, boolean_component_weight, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.sub_2 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (finsupp_zmod_p p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ local_data_structure_p_adic_valuation_galois_2 p d₀

def Tag.morphism_structure (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ local_data_structure_p_adic_valuation_galois_2 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.tag_stabilizes_eventually : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.morphism_structure d₀ := by
  rintro (d | ⟨φ, hφ⟩)
  · exact eventually_in_trunc d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with d₀ hd i hi using hN i (hd.trans hi)

theorem Tag.morphism_structure.tag_submodule_bounded_by_filtration {d₀ : ℕ} : ∀ {τ : Tag p}, τ.morphism_structure d₀ → τ.sub_2 d₀ ≤ local_data_structure_p_adic_valuation_galois_2 p d₀ := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.tag_submodule_commutes_with_move {d₀ : ℕ} {g : eventually_basis_fixing_subgroup p} (hg : (local_data_structure_p_adic_valuation_galois_2 p d₀).map g.1.toLinearMap = local_data_structure_p_adic_valuation_galois_2 p d₀) :
    ∀ τ : Tag p, (τ.move g).sub_2 d₀ = (τ.sub_2 d₀).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.sub_2, Submodule.map_span]
  · rw [Tag.move, Tag.sub_2, Tag.sub_2, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : divisibility_structure W j} (T : ultrapower_structure (chosen_scalar_action_map W j) (mf_truncation G)) [W.IsDense] {D : dense_data_structure W} {η l : ℝ}
  (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)

include h hG

theorem transfer_construction_under_lift {d₀ : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d₀) {g' : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p}
    (lift : ∀ a, g' (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a)) {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)}
    (hB : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (hB' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d₀) (e : h_cartan_matrix = cartan_matrix_condition.map g'.toLinearMap) :
    T.b.to_module_map g (low_level_map_evaluation_maps_and_complement_decomposition_3 T cartan_matrix_condition) = low_level_map_evaluation_maps_and_complement_decomposition_3 T h_cartan_matrix ∧ T.b.to_module_map g (parameterized_level_map T d₀ cartan_matrix_condition) = parameterized_level_map T d₀ h_cartan_matrix := by
  have hρ : ∀ d, d₀ ≤ d → (chosen_scalar_action_map W j).to_module_map g (select_good_mf G cartan_matrix_condition d) = select_good_mf G h_cartan_matrix d := fun d hd => by
    rw [scalar_action_homomorphism_evaluation]
    exact scalar_action h hG (hB.trans (trunc_monotone hd)) (divisibility_monotone_in_degree_evaluation_maps_and_complement_decomposition hg hd) fun a => by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop d₀).mono hρ
  refine ⟨?_, by rw [parameterized_level_map, parameterized_level_map, ultrapower_structure.group_action_commutes_with_limit, hρ d₀ le_rfl]⟩
  rw [low_level_map_evaluation_maps_and_complement_decomposition_3, low_level_map_evaluation_maps_and_complement_decomposition_3, T.h_module_map_compat g _ (monotone_submodule_construction h hG hB)]
  exact T.limit_respects_eventual_equality ((monotone_submodule_construction h hG hB').congr (ev.mono fun _ e => e.symm)) ev

theorem elim_tag_construction_formula {d₀ : ℕ} : ∀ {τ : Tag p}, τ.morphism_structure d₀ →
    Sum.elim (fun d => low_level_map_evaluation_maps_and_complement_decomposition_3 T (span (ZMod p) {d})) (fun φ => T.to_onnf_abbrev.to_module_map (eventually_vanishing_lift D η l G φ.1)) τ =
      if τ.isLeft then low_level_map_evaluation_maps_and_complement_decomposition_3 T (τ.sub_2 d₀) else parameterized_level_map T d₀ (τ.sub_2 d₀) ⊞₂ evaluation_map_with_params T D η l d₀ := by
  rintro (d | φ) hb
  · rfl
  · exact projection_decomposition_via_kernel T h hG φ.2 hb

theorem elim_tag_construction_is_admissible :
    rank_invariant_under_action (Sum.elim (fun d => low_level_map_evaluation_maps_and_complement_decomposition_3 T (span (ZMod p) {d})) fun φ => T.to_onnf_abbrev.to_module_map (eventually_vanishing_lift D η l G φ.1))
      (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  obtain ⟨d₀, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i => Tag.tag_stabilizes_eventually (a i)).and
    ((eventually_all.2 fun i => Tag.tag_stabilizes_eventually (Tag.move g (a i))).and
    ((eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually (⟨g.1, g.2⟩ : eventually_identity_linear_equiv_subgroup (ZMod p))).and
      (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually (⟨g.1, g.2⟩ : eventually_identity_linear_equiv_subgroup (ZMod p))⁻¹)))).exists
  have normalized_cross_term := map_of_root_space_eq_full hi hi'
  obtain ⟨b, -, hb, hl⟩ := exists_surjective_renaming_reduction (p := p) (n := j)
  obtain ⟨G', hG', opaque_X_property_from_group_data⟩ := hl _ d₀ hi
  have lift : ∀ a, g.1 (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (G'.1 a) := fun a => by rw [← hb, hG']
  have s := fun i => Tag.morphism_structure.tag_submodule_bounded_by_filtration (ha i)
  have s' := fun i => Tag.morphism_structure.tag_submodule_bounded_by_filtration (ha' i)
  have mv := fun i => transfer_construction_under_lift T h hG opaque_X_property_from_group_data lift (s i) (s' i) (Tag.tag_submodule_commutes_with_move normalized_cross_term (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  have pe' := fun i => elim_tag_construction_formula T h hG (ha' i)
  simp only [left] at pe'
  simp only [fun i => elim_tag_construction_formula T h hG (ha i), pe']
  exact norm_invariant_under_equiv_evaluation_maps_and_complement_decomposition (T.b.hom G') (T.b.theta_log_map G') (relation_for_canonical_submodule T h hG d₀)
    (transfer_construction_under_lift T h hG opaque_X_property_from_group_data lift le_rfl le_rfl normalized_cross_term.symm).2 (fun i => (mv i).1) (fun i => (mv i).2)
    (fun i => ⟨relation_for_low_level_sub_le_canonical T h hG (s i), relation_for_sub_le_canonical T h hG (s i)⟩)
    (fun i => ⟨relation_for_low_level_sub_le_canonical T h hG (s' i), relation_for_sub_le_canonical T h hG (s' i)⟩)
    (fun i => (a i).isLeft = true) t α

theorem span_and_functional_constructions_are_disjoint {d : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (low_level_map_evaluation_maps_and_complement_decomposition_3 T (span (ZMod p) {d})) (T.to_onnf_abbrev.to_module_map (eventually_vanishing_lift D η l G φ)) := by
  obtain ⟨d₀, hd₀, hb⟩ := ((eventually_in_trunc d).and (Tag.tag_stabilizes_eventually (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hd₀
  rw [projection_decomposition_via_kernel T h hG hφ hb]
  refine orthogonality_of_complement_projection_and_fixed T h hG hB inf_le_right (eq_bot_iff.2 ?_)
    (sup_ker_eq_trunc hB (mem_span_singleton_self d) hd)
  rintro v ⟨boolean_component_weight, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 boolean_component_weight
  simp_all [LinearMap.mem_ker]

theorem span_and_functional_constructions_are_independent :
    compatible_pair_structure (fun d => low_level_map_evaluation_maps_and_complement_decomposition_3 T (span (ZMod p) {d})) fun φ => T.to_onnf_abbrev.to_module_map (eventually_vanishing_lift D η l G φ) := by
  have z : (0 : ℕ) < 2 := two_pos
  have w : (1 : ℕ) < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → dual_eval_map p k (Finsupp.single i 1) = 0 :=
    fun k hk i hi => (basis_eval_at_index_probabilistic_independence_bounds k i).trans (if_neg (by omega))
  have H0 := projection_decomposition_via_kernel T h hG (basis_vector_is_finite_support 0) (hb 0 z)
  have H1 := projection_decomposition_via_kernel T h hG (basis_vector_is_finite_support 1) (hb 1 w)
  have h0_left := projection_decomposition_via_kernel T h hG sum_of_two_basis_elements_satisfies_property (d₀ := 2) fun i hi => by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ local_data_structure_p_adic_valuation_galois_2 p 2 :=
    fun i hi => (span_singleton_le_iff_mem _ _).2 (single_mem_trunc hi)
  have lift_affine_point : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (dual_eval_map p i) ⊓ local_data_structure_p_adic_valuation_galois_2 p 2 :=
    fun i k hik hk => ⟨by simp [LinearMap.mem_ker, basis_eval_at_index_probabilistic_independence_bounds, hik], single_mem_trunc hk⟩
  have extend_scalars_submodule_theta_series_lie_algebra := sup_ker_eq_trunc inf_le_right (lift_affine_point 0 1 zero_ne_one w) (φ := dual_eval_map p 1) (by simp [basis_eval_at_index_probabilistic_independence_bounds])
  have leading_coeff_det := span_of_nonzero_and_zero_are_trivial_intersection (φ := dual_eval_map p 0) (u := e p 0) (v := e p 1) (by simp [basis_eval_at_index_probabilistic_independence_bounds])
    (by simp [basis_eval_at_index_probabilistic_independence_bounds])
  have d_dx2 := orthogonal_projections_are_orthogonal T h hG (m 0 z) (m 1 w) leading_coeff_det
  refine ⟨?_, elim_tag_construction_is_admissible T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_, projection_of_small_subspace_has_zero_component T h hG (m 0 z),
    span_and_functional_constructions_are_disjoint T h hG (basis_vector_is_finite_support 0) (by simp [basis_eval_at_index_probabilistic_independence_bounds]), d_dx2, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, projection_of_bottom_is_zero_evaluation_maps_and_complement_decomposition_3 T h hG]
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨d₀, hd⟩ := (Tag.tag_stabilizes_eventually (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0 := hd
    rw [projection_decomposition_via_kernel T h hG ((property_invariant_under_scalar hc).2 hφ) (fun i hi => by simp [hd i hi]), projection_decomposition_via_kernel T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · have o := span_and_functional_constructions_are_disjoint T h hG (basis_vector_is_finite_support 1) (d := e p 1) (by simp [basis_eval_at_index_probabilistic_independence_bounds])
    have n0 : 0 ≤ fin_sum_inclusion (low_level_map_evaluation_maps_and_complement_decomposition_3 T (span (ZMod p) {e p 0})) (T.to_onnf_abbrev.to_module_map (eventually_vanishing_lift D η l G (dual_eval_map p 1))) := by
      rw [H1]
      exact nonnegativity_of_pairing_evaluation_maps_and_complement_decomposition T h hG
        ((span_singleton_le_iff_mem _ _).2 (lift_affine_point 1 0 one_ne_zero z)) inf_le_right
    linarith [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.determinant_increases_distance o (low_level_map_evaluation_maps_and_complement_decomposition_3 T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact complementary_pairing_vanishes T h hG inf_le_right inf_le_right extend_scalars_submodule_theta_series_lie_algebra
  · have m_zero_one_eq_zero : span (ZMod p) {e p 0 + e p 1} ≤ local_data_structure_p_adic_valuation_galois_2 p 2 :=
      (span_singleton_le_iff_mem _ _).2 (add_mem (single_mem_trunc z) (single_mem_trunc w))
    rw [projection_preserves_direct_sum T h hG m_zero_one_eq_zero (m 1 w) (span_of_nonzero_and_zero_are_trivial_intersection (φ := dual_eval_map p 0) (by simp [basis_eval_at_index_probabilistic_independence_bounds]) (by simp [basis_eval_at_index_probabilistic_independence_bounds])),
      projection_preserves_direct_sum T h hG (m 0 z) (m 1 w) leading_coeff_det, span_join_identity]
  · have indicator_bounded := (sup_comm _ _).trans (sup_ker_eq_trunc inf_le_right (lift_affine_point 1 0 one_ne_zero z)
      (φ := dual_eval_map p 0 + dual_eval_map p 1) (by simp [basis_eval_at_index_probabilistic_independence_bounds]))
    have inverse_entries_bound : LinearMap.ker (dual_eval_map p 0 + dual_eval_map p 1) ⊓ local_data_structure_p_adic_valuation_galois_2 p 2 ⊓ (LinearMap.ker (dual_eval_map p 1) ⊓ local_data_structure_p_adic_valuation_galois_2 p 2)
        = LinearMap.ker (dual_eval_map p 0) ⊓ local_data_structure_p_adic_valuation_galois_2 p 2 ⊓ (LinearMap.ker (dual_eval_map p 1) ⊓ local_data_structure_p_adic_valuation_galois_2 p 2) := by
      ext v
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> simp_all
    rw [h0_left, H1, H0, parallelogram_law_for_projections T h hG inf_le_right inf_le_right,
      parallelogram_law_for_projections T h hG inf_le_right inf_le_right, indicator_bounded, extend_scalars_submodule_theta_series_lie_algebra, inverse_entries_bound]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
