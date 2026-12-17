module

public import Proofs.complement_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open normed_smul_metric_space katet_metric_space finite_strict_complete_distance Submodule

section quotient_invertibility_section
variable {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem weighted_sum_split_by_predicate (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    matrix_step_sub t (fun i => if c i then x i else y i) α =
      matrix_step_sub (fun k i => if c i then t k i else 0) x α ⊔ matrix_step_sub (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun _ : κ => (0 : K)) U = ⊥ := fun U => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_zero U
  simp only [matrix_step_sub, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem weighted_sum_invariant_under_homomorphism (ψ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), log_cubed_bound (M := N) (ψ.app ι S) = log_cubed_bound S) {a b : N.F} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b)
    (ha : cone_maps_to_cone ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, cone_maps_to_cone ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, cone_maps_to_cone ψ (hψ Unit) (y i) = y' i) (k : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b (x i) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b (y i))
    (k' : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b (x' i) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : log_cubed_bound (matrix_step_sub t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      log_cubed_bound (matrix_step_sub t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a (cone_maps_to_cone ψ (hψ Unit) b) := by simpa only [ha] using (preserves_order_relation ψ (hψ Unit)).2 o
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ {z}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b z → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a (cone_maps_to_cone ψ (hψ Unit) b) (cone_maps_to_cone ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using finite_strict_complete_distance.isometry_preserves_ternary_relation_iff ψ (hψ Unit) o hz
  rw [← hψ κ (matrix_step_sub t (fun i => if c i then x i else y i ⊞₂ b) α), hom_preserves_matrix_step_sub ψ (hψ Unit)]
  simp only [apply_ite (cone_maps_to_cone ψ (hψ Unit)), finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, hx, hy, weighted_sum_split_by_predicate]
  exact rank_independent_of_choice o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ indicator_weighted_sum_circuit_complexity_encoding (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ indicator_weighted_sum_circuit_complexity_encoding (k i).2⟩)
    _ _ α α
end quotient_invertibility_section

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem triangular_degree_monotone {R : Type} [CommRing R] {g : eventually_stabilizing_equiv R} {d d' : ℕ} (h : eventually_stabilizing_equiv.stabilized_up_to_n g d) (hd : d ≤ d') : eventually_stabilizing_equiv.stabilized_up_to_n g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | independent_on_Z
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i independent_on_Z]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem zmod_degree_bound_linear_map_image {g : eventually_stabilizing_equiv (ZMod p)} {d : ℕ} (h : eventually_stabilizing_equiv.stabilized_up_to_n g d) : (supported_submodule_probabilistic_independence_bounds_2 p d).map g.1.toLinearMap ≤ supported_submodule_probabilistic_independence_bounds_2 p d := by
  nth_rw 1 [supported_submodule_probabilistic_independence_bounds_2]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_p_adic_ball_iff_support.2 (h.2 i (by simpa using hi))
theorem module_map_invariant_under_group_action {g : eventually_stabilizing_equiv (ZMod p)} {d : ℕ} (h : eventually_stabilizing_equiv.stabilized_up_to_n g d) (h' : eventually_stabilizing_equiv.stabilized_up_to_n g⁻¹ d) :
    (supported_submodule_probabilistic_independence_bounds_2 p d).map g.1.toLinearMap = supported_submodule_probabilistic_independence_bounds_2 p d :=
  le_antisymm (zmod_degree_bound_linear_map_image h) fun v boolean_component_weight => ⟨_, zmod_degree_bound_linear_map_image h' (mem_map_of_mem boolean_component_weight), g.1.apply_symm_apply v⟩

theorem span_join_sum_eq_span_join (d d' : finsupp_zmod_p p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : finsupp_zmod_p p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : finsupp_zmod_p p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.sub_2 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (finsupp_zmod_p p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ supported_submodule_probabilistic_independence_bounds_2 p d₀
def Tag.equiv_structure (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ supported_submodule_probabilistic_independence_bounds_2 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.tag_condition_eventually_holds : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.equiv_structure d₀
  | .inl d => eventually_in_p_adic_balls d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.equiv_structure.le_supr_of_le_singleton {d₀ : ℕ} : ∀ {τ : Tag p}, τ.equiv_structure d₀ → τ.sub_2 d₀ ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.tag_move_commutes_with_submodule {d₀ : ℕ} {g : eventually_basis_fixing_subgroup p} (hg : (supported_submodule_probabilistic_independence_bounds_2 p d₀).map g.1.toLinearMap = supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    ∀ τ : Tag p, (τ.move g).sub_2 d₀ = (τ.sub_2 d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.sub_2, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.sub_2, Tag.sub_2, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : modular_function_space W j} (T : ultraproduct_structure_probabilistic_independence_bounds (chosen_scalar_action_map W j) (mf_truncation G)) [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l)
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG

theorem transport_preserves_bijections {d₀ : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d₀) {g' : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p}
    (lift : ∀ a, g' (reduce_mod_p_probabilistic_independence_bounds_2 a) = reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a)) {term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀)
    (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (e : h_cartan_matrix = term_index_type.map g'.toLinearMap) :
    T.b.to_module_map g (low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type) = low_level_map_evaluation_maps_and_complement_decomposition_2 T h_cartan_matrix ∧ T.b.to_module_map g (degree_shifted_map T d₀ term_index_type) = degree_shifted_map T d₀ h_cartan_matrix := by
  have move : ∀ d, d₀ ≤ d → (chosen_scalar_action_map W j).to_module_map g (choose_good_lift G term_index_type d) = choose_good_lift G h_cartan_matrix d := fun d hd => by
    rw [module_action_eq_smul]
    refine smul_eq_probabilistic_independence_bounds h hG (hB.trans (p_adic_ball_monotone hd)) (triangular_degree_monotone hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [degree_shifted_map, T.action_commutes_with_limit, move d₀ le_rfl, degree_shifted_map]⟩
  rw [low_level_map_evaluation_maps_and_complement_decomposition_2, T.h_module_map_compat g _ (weight_function_monomial_basis_property h hG hB), low_level_map_evaluation_maps_and_complement_decomposition_2,
    T.low_respects_eventual_equality (weight_function_monomial_basis_property h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem tag_elim_equals_submodule_construction {d₀ : ℕ} : ∀ {τ : Tag p}, τ.equiv_structure d₀ →
    Sum.elim (fun d => low_level_map_evaluation_maps_and_complement_decomposition_2 T (span (ZMod p) {d})) (fun φ => T.full_step_window_sub.to_module_map (eventually_vanishing_lift D η l G φ.1)) τ =
      if τ.isLeft then low_level_map_evaluation_maps_and_complement_decomposition_2 T (τ.sub_2 d₀) else degree_shifted_map T d₀ (τ.sub_2 d₀) ⊞₂ evaluation_map_with_params T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => linear_map_kernel_decomposition T h hG φ.2 hφ

theorem holds_for_tag_elim : rank_invariant_under_action (Sum.elim (fun d => low_level_map_evaluation_maps_and_complement_decomposition_2 T (span (ZMod p) {d})) fun φ => T.full_step_window_sub.to_module_map (eventually_vanishing_lift D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : eventually_stabilizing_equiv (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((eventually_stabilizing_equiv.stabilized_up_to_eventually g₀).and (eventually_stabilizing_equiv.stabilized_up_to_eventually g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.tag_condition_eventually_holds (a i)).and (Tag.tag_condition_eventually_holds (Tag.move g (a i))))).exists
  obtain ⟨map_stab, -, scaled_eval_bound, lift⟩ := surjective_ring_hom_lift (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have lift_single_arg : ∀ v, g.1 (reduce_mod_p_probabilistic_independence_bounds_2 v) = reduce_mod_p_probabilistic_independence_bounds_2 (g₁.1 v) := fun v => by rw [← scaled_eval_bound, e]
  have mapA : (supported_submodule_probabilistic_independence_bounds_2 p d₀).map g.1.toLinearMap = supported_submodule_probabilistic_independence_bounds_2 p d₀ := module_map_invariant_under_group_action in₁ in₂
  have move := fun i => transport_preserves_bijections T h hG hg₁ lift_single_arg (below i).1.le_supr_of_le_singleton (below i).2.le_supr_of_le_singleton (Tag.tag_move_commutes_with_submodule mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => tag_elim_equals_submodule_construction T h hG (below i).1, fun i => tag_elim_equals_submodule_construction T h hG (below i).2, left]
  exact weighted_sum_invariant_under_homomorphism (T.b.hom g₁) (T.b.log_cubed_bound g₁) (complement_decomposition_direct_sum T h hG d₀)
    (transport_preserves_bijections T h hG hg₁ lift_single_arg le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨complement_le_projection T h hG (below i).1.le_supr_of_le_singleton, complement_le_main_subspace T h hG (below i).1.le_supr_of_le_singleton⟩)
    (fun i => ⟨complement_le_projection T h hG (below i).2.le_supr_of_le_singleton, complement_le_main_subspace T h hG (below i).2.le_supr_of_le_singleton⟩) _ t α

theorem orthogonality_zeta_span_shifted {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (low_level_map_evaluation_maps_and_complement_decomposition_2 T (span (ZMod p) {d})) (T.full_step_window_sub.to_module_map (eventually_vanishing_lift D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((eventually_in_p_adic_balls d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [linear_map_kernel_decomposition T h hG hφ h₂]
  refine complement_plus_main_direct_sum_full T h hG hB inf_le_right ?_ (submodule_join_ker_eq_top hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem holds_for_family : compatible_pair_structure (fun d => low_level_map_evaluation_maps_and_complement_decomposition_2 T (span (ZMod p) {d})) fun φ => T.full_step_window_sub.to_module_map (eventually_vanishing_lift D η l G φ) := by
  have e₀ := dual_basis_finite_support (p := p) 0
  have e₁ := dual_basis_finite_support (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → dual_eval_map p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → dual_eval_map p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ supported_submodule_probabilistic_independence_bounds_2 p 2 := basis_element_in_ball (by omega)
  have m₁ : e p 1 ∈ supported_submodule_probabilistic_independence_bounds_2 p 2 := basis_element_in_ball (by omega)
  have line : ∀ {v}, v ∈ supported_submodule_probabilistic_independence_bounds_2 p 2 → span (ZMod p) {v} ≤ supported_submodule_probabilistic_independence_bounds_2 p 2 := (span_singleton_le_iff_mem _ _).2
  have and_subspace_intersection_trivial : ∀ {v : finsupp_zmod_p p}, dual_eval_map p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} boolean_component_weight => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at boolean_component_weight)).2 fun hm => boolean_component_weight ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [dual_eval_map, e]
  have h_subspace_trivial := and_subspace_intersection_trivial (v := e p 0) (by simp [dual_eval_map, e])
  have sup : ∀ {φ : monic_homogeneous_degree_condition p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ supported_submodule_probabilistic_independence_bounds_2 p 2 ⊔ LinearMap.ker (dual_eval_map p 1) ⊓ supported_submodule_probabilistic_independence_bounds_2 p 2 = supported_submodule_probabilistic_independence_bounds_2 p 2 := fun hφ => by
    rw [sup_comm]
    exact submodule_join_ker_eq_top inf_le_right (v := e p 0) ⟨by simp [dual_eval_map, e], m₀⟩ hφ
  have h_sup_bound := sup (φ := dual_eval_map p 0) (by simp [dual_eval_map, e])
  have inner_product_zero := orthogonal_projections_inner_product_zero T h hG (line m₀) (line m₁) h_subspace_trivial
  refine ⟨by simpa using projection_of_bottom_is_zero_evaluation_maps_and_complement_decomposition_2 T h hG, holds_for_tag_elim T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    projection_of_B_has_zero_complement T h hG (line m₀), orthogonality_zeta_span_shifted T h hG e₀ (by simp [dual_eval_map, e]), inner_product_zero, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [linear_map_kernel_decomposition T h hG hφ hd, linear_map_kernel_decomposition T h hG ((scalar_mult_preserves_property_evaluation_maps_and_complement_decomposition hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [inner_product_zero, zero_add] using
      (orthogonality_zeta_span_shifted T h hG e₁ (d := e p 1) (by simp [dual_eval_map, e])).mirror_inner_product_nonpos (low_level_map_evaluation_maps_and_complement_decomposition_2 T (span (ZMod p) {e p 0}))
  · rw [linear_map_kernel_decomposition T h hG e₁ s₁]
    exact inner_product_nonnegativity_evaluation_maps_and_complement_decomposition T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [dual_eval_map, e], m₀⟩) inf_le_right
  · rw [linear_map_kernel_decomposition T h hG e₀ s₀, linear_map_kernel_decomposition T h hG e₁ s₁]
    exact orthogonality_of_shifted_pairs T h hG inf_le_right inf_le_right h_sup_bound
  · rw [projection_of_join_equals_direct_sum T h hG (line (add_mem m₀ m₁)) (line m₁) (and_subspace_intersection_trivial (by simp [dual_eval_map, e])),
      projection_of_join_equals_direct_sum T h hG (line m₀) (line m₁) h_subspace_trivial, span_join_sum_eq_span_join]
  · rw [linear_map_kernel_decomposition T h hG e₀ s₀, linear_map_kernel_decomposition T h hG e₁ s₁, linear_map_kernel_decomposition T h hG is_nonzero_vanishing_eventually_dual_eval_sum (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], meet_join_decomposition_shifted T h hG inf_le_right inf_le_right,
      meet_join_decomposition_shifted T h hG inf_le_right inf_le_right, h_sup_bound, sup (by simp [dual_eval_map, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
