module

public import Proofs.norm_compatibility_structure

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_4.Sub

variable {r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} {I I' : Finset Nat_index_type} (w : product_extension_data r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem rank_multiplicative_on_kronecker_product : product_rank_multiplicativity w.A.r w.B.r w.r := w.mul

theorem pair_membership_transfer_submodule_rank_relation {u : w.A.C} (hu : approximation_data_approximation_hypotheses_valuation_definitions_2 w.A u) (u' : w.B.C) :
    w.r.column_monotone_in_tag (u, u') (w.A.pc path_x.integrable_zero_2, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_2 _, w.pair_membership_transfer_submodule_rank_relation x b u' hx hs]

theorem pair_with_fixed_second_component_in_relation (u : w.A.C) {u' : w.B.C} (hu : approximation_data_approximation_hypotheses_valuation_definitions_2 w.B u') :
    w.r.column_monotone_in_tag (u, u') (u, w.B.pc path_x.integrable_zero_2) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_2 _, w.pair_with_fixed_second_component_in_relation x b u hx hs]

theorem relation_eval_first_component {τ : w.A.R} (hτ : is_valid_r w.A τ) (τ' : w.B.R) :
    w.r.row_monotone_in_tag (τ, τ') (w.A.pr path_x.integrable_zero_2, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_3 _, w.relation_eval_first_component x b τ' hx hs]

theorem relation_eval_second_component (τ : w.A.R) {τ' : w.B.R} (hτ : is_valid_r w.B τ') :
    w.r.row_monotone_in_tag (τ, τ') (τ, w.B.pr path_x.integrable_zero_2) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_3 _, w.relation_eval_second_component x b τ hx hs]

theorem determinant_of_trivial_matrix_eq_one {I : Finset Nat_index_type} (F : indexed_extension_data r₀ I) :
    F.r.N (tag_of 0 fun _ => F.pr path_x.integrable_zero_2) (tag_of 0 fun _ => F.pc path_x.integrable_zero_2)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using unit_card_cubed_bounded F Unit

theorem compatibility_maps_A_to_B :
    embedding_data_automorphic_transfer_framework w.A w.r (fun u => (u, w.B.pc path_x.integrable_zero_2)) fun τ => (τ, w.B.pr path_x.integrable_zero_2) := by
  refine ⟨w.integral_scaling_preserves_relation, fun b a m => ?_, fun u hu => pair_membership_transfer_submodule_rank_relation w hu _, fun τ hτ => relation_eval_first_component w hτ _⟩
  have h := w.mul b a m (tag_of 0 fun _ : Unit => w.B.pr path_x.integrable_zero_2)
    (tag_of 0 fun _ => w.B.pc path_x.integrable_zero_2) (1 : Matrix Unit Unit ℚ)
  rw [determinant_of_trivial_matrix_eq_one, mul_one] at h
  refine .trans ?_ ((matrix_norm_structure_indexed_norm_entropy_fiber.indep_family_reindex _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, tag_of]

theorem compatibility_maps_B_to_A :
    embedding_data_automorphic_transfer_framework w.B w.r (fun u => (w.A.pc path_x.integrable_zero_2, u)) fun τ => (w.A.pr path_x.integrable_zero_2, τ) := by
  refine ⟨w.integral_scaling_preserves_relation, fun b a m => ?_, fun u hu => pair_with_fixed_second_component_in_relation w _ hu, fun τ hτ => relation_eval_second_component w _ hτ⟩
  have h := w.mul (tag_of 0 fun _ : Unit => w.A.pr path_x.integrable_zero_2) (tag_of 0 fun _ => w.A.pc path_x.integrable_zero_2)
    (1 : Matrix Unit Unit ℚ) b a m
  rw [determinant_of_trivial_matrix_eq_one, one_mul] at h
  refine .trans ?_ ((matrix_norm_structure_indexed_norm_entropy_fiber.indep_family_reindex _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, tag_of]

variable {w} {ρ : relation_data_indexed_norm_entropy_fiber w.r}
  (W : parameter_conditions ρ (w.A.pc path_x.integrable_zero_2, w.B.pc path_x.integrable_zero_2) (w.A.pr path_x.integrable_zero_2, w.B.pr path_x.integrable_zero_2))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, approximation_data_approximation_hypotheses_valuation_definitions_2 w.A (a i)) (ha' : ∀ i, approximation_data_approximation_hypotheses_valuation_definitions_2 w.B (a' i)) (hb : ∀ k, is_valid_r w.A (b k))
  (hb' : ∀ k, is_valid_r w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem det_mul_column_row : finite_strict_complete_distance.theta_log_map (M := W.N) ((growth_from_cols q fun i => g_S_bound W (a i, w.B.pc path_x.integrable_zero_2)).pair_map_from_product
      (row_at_label p' fun k => equiv_extension_pointwise_iff W (w.A.pr path_x.integrable_zero_2, b' k))) =
    finite_strict_complete_distance.theta_log_map (M := W.N) (growth_from_cols q fun i => g_S_bound W (a i, w.B.pc path_x.integrable_zero_2)) *
      finite_strict_complete_distance.theta_log_map (M := W.N) (row_at_label p' fun k => equiv_extension_pointwise_iff W (w.A.pr path_x.integrable_zero_2, b' k)) := by
  classical
  rw [sub_mul_eq_inf_left_right, left_map_kronecker_right_submodule_rank_relation_3, right_map_kronecker_left_submodule_rank_relation_2, meets_inf_eq_diff (fun i => pair_membership_transfer_submodule_rank_relation w (ha i.1) (w.B.pc _))
    (fun k => relation_eval_second_component w (w.A.pr _) (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (compatibility_maps_A_to_B w).sup_only_eq_rN W ha, (compatibility_maps_B_to_A w).row_sub_norm_eq W hb',
    product_rank_multiplicativity.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    product_rank_multiplicativity.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr _) a q b' (fun _ => w.B.pc _) p', unit_card_cubed_bounded w.B]
  ring

include hb ha' in
theorem det_mul_row_column : finite_strict_complete_distance.theta_log_map (M := W.N) ((row_at_label p fun k => equiv_extension_pointwise_iff W (b k, w.B.pr path_x.integrable_zero_2)).pair_map_from_product
      (growth_from_cols q' fun i => g_S_bound W (w.A.pc path_x.integrable_zero_2, a' i))) =
    finite_strict_complete_distance.theta_log_map (M := W.N) (row_at_label p fun k => equiv_extension_pointwise_iff W (b k, w.B.pr path_x.integrable_zero_2)) *
      finite_strict_complete_distance.theta_log_map (M := W.N) (growth_from_cols q' fun i => g_S_bound W (w.A.pc path_x.integrable_zero_2, a' i)) := by
  classical
  rw [sub_mul_eq_inf_left_right, left_map_kronecker_right_submodule_rank_relation_2, right_map_kronecker_left_submodule_rank_relation_3, inf_comm, meets_inf_eq_diff
    (fun i => pair_with_fixed_second_component_in_relation w (w.A.pc _) (ha' i.2)) (fun k => relation_eval_first_component w (hb k.1) (w.B.pr _)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (compatibility_maps_A_to_B w).row_sub_norm_eq W hb,
    (compatibility_maps_B_to_A w).sup_only_eq_rN W ha',
    product_rank_multiplicativity.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    product_rank_multiplicativity.tag_of (rank_multiplicative_on_kronecker_product w) b (fun _ => w.A.pc _) p (fun _ => w.B.pr _) a' q', unit_card_cubed_bounded w.A]
  ring

include ha ha' in
theorem det_mul_column_column : finite_strict_complete_distance.theta_log_map (M := W.N) ((growth_from_cols q fun i => g_S_bound W (a i, w.B.pc path_x.integrable_zero_2)).pair_map_from_product
      (growth_from_cols q' fun i => g_S_bound W (w.A.pc path_x.integrable_zero_2, a' i))) =
    finite_strict_complete_distance.theta_log_map (M := W.N) (growth_from_cols q fun i => g_S_bound W (a i, w.B.pc path_x.integrable_zero_2)) *
      finite_strict_complete_distance.theta_log_map (M := W.N) (growth_from_cols q' fun i => g_S_bound W (w.A.pc path_x.integrable_zero_2, a' i)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.column_monotone_in_tag (a i.1, w.B.pc path_x.integrable_zero_2) _ := fun i => pair_membership_transfer_submodule_rank_relation w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.column_monotone_in_tag (w.A.pc path_x.integrable_zero_2, a' i.2) _ := fun i => pair_with_fixed_second_component_in_relation w _ (ha' i.2)
  have left_kernel_of_one_minus_eps := sup_only_eq_rN (a := mixed_index_map (w.A.pc path_x.integrable_zero_2) (w.B.pc path_x.integrable_zero_2) a a' μ μ')
    (by rintro (i | i); exacts [hA i, hB i])
    (Matrix.fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation
    (growth_from_cols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => g_S_bound W (a i.1, w.B.pc path_x.integrable_zero_2))
    (growth_from_cols ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => g_S_bound W (w.A.pc path_x.integrable_zero_2, a' i.2))
  rw [show (fun i => g_S_bound W (mixed_index_map (w.A.pc path_x.integrable_zero_2) (w.B.pc path_x.integrable_zero_2) a a' μ μ' i)) =
      Sum.elim (fun i : ι × μ' => g_S_bound W (a i.1, w.B.pc path_x.integrable_zero_2))
        (fun i : μ × ι' => g_S_bound W (w.A.pc path_x.integrable_zero_2, a' i.2)) from
      funext (by rintro (i | i) <;> rfl), span_fromCols_sup, norm_of_tensor_product_formula w.integral_scaling_preserves_relation (rank_multiplicative_on_kronecker_product w)
      (column_norm_nonneg w.A ha q) (column_norm_nonneg w.B ha' q') (unit_card_cubed_bounded w.A μ) (unit_card_cubed_bounded w.B μ')
      (fun i => pair_membership_transfer_submodule_rank_relation w (ha i)) fun u j => pair_with_fixed_second_component_in_relation w u (ha' j)] at left_kernel_of_one_minus_eps
  rw [sup_only_eq_rN hA _ W, sup_only_eq_rN hB _ W,
    product_rank_multiplicativity.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    product_rank_multiplicativity.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    unit_card_cubed_bounded w.A, unit_card_cubed_bounded w.B] at hm
  rw [sub_mul_eq_inf_left_right, left_map_kronecker_right_submodule_rank_relation_3, right_map_kronecker_left_submodule_rank_relation_3, (compatibility_maps_A_to_B w).sup_only_eq_rN W ha, (compatibility_maps_B_to_A w).sup_only_eq_rN W ha']
  linarith

include hb hb' in
theorem det_mul_row_row : finite_strict_complete_distance.theta_log_map (M := W.N) ((row_at_label p fun k => equiv_extension_pointwise_iff W (b k, w.B.pr path_x.integrable_zero_2)).pair_map_from_product
      (row_at_label p' fun k => equiv_extension_pointwise_iff W (w.A.pr path_x.integrable_zero_2, b' k))) =
    finite_strict_complete_distance.theta_log_map (M := W.N) (row_at_label p fun k => equiv_extension_pointwise_iff W (b k, w.B.pr path_x.integrable_zero_2)) *
      finite_strict_complete_distance.theta_log_map (M := W.N) (row_at_label p' fun k => equiv_extension_pointwise_iff W (w.A.pr path_x.integrable_zero_2, b' k)) := by
  classical
  have left_kernel_of_one_minus_eps : ∀ k, w.r.row_monotone_in_tag (mixed_index_map (w.A.pr path_x.integrable_zero_2) (w.B.pr path_x.integrable_zero_2) b b' μ μ' k)
      (w.A.pr path_x.integrable_zero_2, w.B.pr path_x.integrable_zero_2) := by
    rintro (k | k); exacts [relation_eval_first_component w (hb k.1) _, relation_eval_second_component w _ (hb' k.2)]
  rw [sub_mul_eq_inf_left_right, left_map_kronecker_right_submodule_rank_relation_2, right_map_kronecker_left_submodule_rank_relation_2, ← kernel_from_rows_eq_inf, show Sum.elim _ _ =
      fun k => equiv_extension_pointwise_iff W (mixed_index_map (w.A.pr path_x.integrable_zero_2) (w.B.pr path_x.integrable_zero_2) b b' μ μ' k) from
      funext (by rintro (k | k) <;> rfl),
    row_sub_norm_eq left_kernel_of_one_minus_eps, ← Matrix.one_kronecker_one,
    product_rank_multiplicativity.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _)
      (fun _ => w.B.pc _) 1,
    norm_of_tensor_product_rows_formula w.integral_scaling_preserves_relation (rank_multiplicative_on_kronecker_product w) (row_norm_nonneg w.A hb p) (row_norm_nonneg w.B hb' p') (unit_card_cubed_bounded w.A μ)
      (unit_card_cubed_bounded w.B μ') (fun k => relation_eval_first_component w (hb k)) fun τ k => relation_eval_second_component w τ (hb' k),
    (compatibility_maps_A_to_B w).row_sub_norm_eq W hb, (compatibility_maps_B_to_A w).row_sub_norm_eq W hb', unit_card_cubed_bounded w.A, unit_card_cubed_bounded w.B]
  ring

theorem det_mul_submodule_span {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, is_trivial_or_atomic_sub (F := w.A) (fun u => (u, w.B.pc path_x.integrable_zero_2))
      (fun τ => (τ, w.B.pr path_x.integrable_zero_2)) W (U i))
    (hU' : ∀ i, is_trivial_or_atomic_sub (F := w.B) (fun u => (w.A.pc path_x.integrable_zero_2, u))
      (fun τ => (w.A.pr path_x.integrable_zero_2, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = growth_from_cols q U) ∨ ∃ p, S = row_at_label p U)
    (hT : (∃ q, T = growth_from_cols q U') ∨ ∃ p, T = row_at_label p U') :
    finite_strict_complete_distance.theta_log_map (M := W.N) (S.pair_map_from_product T) = finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := exists_column_decomposition hU q
    obtain ⟨a', q', ha', e'⟩ := exists_column_decomposition hU' q'
    rw [e, e', det_mul_column_column W ha ha']
  · obtain ⟨a, q, ha, e⟩ := exists_column_decomposition hU q
    obtain ⟨b', p', hb', e'⟩ := exists_row_decomposition hU' p'
    rw [e, e', det_mul_column_row W ha hb']
  · obtain ⟨b, p, hb, e⟩ := exists_row_decomposition hU p
    obtain ⟨a', q', ha', e'⟩ := exists_column_decomposition hU' q'
    rw [e, e', det_mul_row_column W ha' hb]
  · obtain ⟨b, p, hb, e⟩ := exists_row_decomposition hU p
    obtain ⟨b', p', hb', e'⟩ := exists_row_decomposition hU' p'
    rw [e, e', det_mul_row_row W hb hb']

def tag_morphism {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def height_data_structure_ultrafilter_limit_independence (I I' : Finset Nat_index_type) : Type := {p : path_x Nat_index_type × path_x Nat_index_type // is_valid_indexed_element I p.1 ∧ is_valid_indexed_element I' p.2}

def pullback_sum_measure_submodule_rank_relation_3 (I I' : Finset Nat_index_type) (ρ₀ : relation_data_indexed_norm_entropy_fiber r₀) :=
  ρ₀.pull (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => p.1.1.add p.1.2)
    (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => p.1.1.add p.1.2)

def pullback_product_measure (ρ : relation_data_indexed_norm_entropy_fiber w.r) :=
  ρ.pull (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def height_data_structure_ultrafilter_limit_independence.integrable_zero_2 (I I' : Finset Nat_index_type) : height_data_structure_ultrafilter_limit_independence I I' :=
  ⟨(path_x.integrable_zero_2, path_x.integrable_zero_2), constant_is_step_function I, constant_is_step_function I'⟩

theorem opaque_ext_implies_bound (ρ₀ : relation_data_indexed_norm_entropy_fiber r₀) (ρ : relation_data_indexed_norm_entropy_fiber w.r) :
    canonical_submodule_pair (ρ := pullback_sum_measure_submodule_rank_relation_3 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.integrable_zero_2 I I', 0⟩ ⟨height_data_structure_ultrafilter_limit_independence.integrable_zero_2 I I', 0⟩
      (ρ₀.U ⟨path_x.integrable_zero_2, 0⟩ ⊔ ρ₀.K ⟨path_x.integrable_zero_2, 0⟩) (ρ₀.K ⟨path_x.integrable_zero_2, 0⟩)
      (ρ.U ⟨(w.A.pc path_x.integrable_zero_2, w.B.pc path_x.integrable_zero_2), 0⟩ ⊔
        ρ.K ⟨(w.A.pr path_x.integrable_zero_2, w.B.pr path_x.integrable_zero_2), 0⟩)
      (ρ.K ⟨(w.A.pr path_x.integrable_zero_2, w.B.pr path_x.integrable_zero_2), 0⟩) := by
  have e : path_x.integrable_zero_2.add path_x.integrable_zero_2 = path_x.integrable_zero_2 := (add_zero_eq _).1
  exact ⟨(congrArg (fun z => ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z => ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m => w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k => (b k).c.2) fun i => (a i).c.2⟩

variable {ρ₀ : relation_data_indexed_norm_entropy_fiber r₀} (m : step_readability_data ρ₀)

theorem step_function_measure_read {x : path_x Nat_index_type} (hx : x.chain_of_boxes) (γ : ℝ → height_data_structure_ultrafilter_limit_independence I I') (h₀ : γ 0 = height_data_structure_ultrafilter_limit_independence.integrable_zero_2 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = supported_smul x y) (b : ℝ) :
    bool_eq (ρ := pullback_sum_measure_submodule_rank_relation_3 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.integrable_zero_2 I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.predicate_monotone_in_radius_v2 ⟨(w.A.pr path_x.integrable_zero_2, w.B.pr path_x.integrable_zero_2), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (pullback_sum_measure_submodule_rank_relation_3 I I' ρ₀).predicate_monotone_in_radius_v2 ⟨height_data_structure_ultrafilter_limit_independence.integrable_zero_2 I I', 0⟩ γ 0 b = sub_shifted_pair ρ₀ x 0 b := by
    rw [sub_shifted_pair, ← funext hγ, ← (add_zero_eq path_x.integrable_zero_2).1]; rfl
  rw [m.step x hx b, ← e]
  exact canonical_submodule_pair.predicate_monotone_in_radius_v2 (ρ := pullback_sum_measure_submodule_rank_relation_3 I I' ρ₀) (ρ' := pullback_product_measure ρ) (by rw [h₀]; exact opaque_ext_implies_bound ρ₀ ρ) b

theorem existence_of_span_decomposition (h : compatible_relation r₀) {S : m.W.N.Sub μ} (hS : submodule_matrix_relation (step_function_set path_x.chain_of_boxes m.F I) μ S) :
    ∃ S' : W.N.Sub μ, bool_eq (ρ := pullback_sum_measure_submodule_rank_relation_3 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.integrable_zero_2 I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, is_trivial_or_atomic_sub (F := w.A) (fun u => (u, w.B.pc path_x.integrable_zero_2))
          (fun τ => (τ, w.B.pr path_x.integrable_zero_2)) W (U k)) ∧
        ((∃ q, S' = growth_from_cols q U) ∨ ∃ p, S' = row_at_label p U) := by
  refine (opaque_ext_implies_bound ρ₀ ρ).basic_open_set (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, step_function_measure_read W m hx (fun y => ⟨(supported_smul x y, path_x.integrable_zero_2),
    is_valid_indexed_element.supported_smul ⟨hx, hI⟩ y, constant_is_step_function I'⟩) (Subtype.ext (by simp
    [height_data_structure_ultrafilter_limit_independence.integrable_zero_2, supported_smul])) (fun y => (add_zero_eq _).1) b,
    (compatibility_maps_A_to_B w).read_unit_is_trivial_or_atomic W h ⟨hx, hI⟩ b⟩

theorem exists_covering_subsets_decomposition (h : compatible_relation r₀) {T : m.W.N.Sub μ} (hT : submodule_matrix_relation (step_function_set path_x.chain_of_boxes m.F I') μ T) :
    ∃ T' : W.N.Sub μ, bool_eq (ρ := pullback_sum_measure_submodule_rank_relation_3 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.integrable_zero_2 I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, is_trivial_or_atomic_sub (F := w.B) (fun u => (w.A.pc path_x.integrable_zero_2, u))
          (fun τ => (w.A.pr path_x.integrable_zero_2, τ)) W (U k)) ∧
        ((∃ q, T' = growth_from_cols q U) ∨ ∃ p, T' = row_at_label p U) := by
  refine (opaque_ext_implies_bound ρ₀ ρ).basic_open_set (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, step_function_measure_read W m hx (fun y => ⟨(path_x.integrable_zero_2, supported_smul x y), constant_is_step_function I,
    is_valid_indexed_element.supported_smul ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [height_data_structure_ultrafilter_limit_independence.integrable_zero_2, supported_smul])) (fun y => (add_zero_eq _).2) b,
    (compatibility_maps_B_to_A w).read_unit_is_trivial_or_atomic W h ⟨hx, hI⟩ b⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
