module

public import Proofs.valid_embedding_norm_property

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_2.Sub

variable {r₀ : finite_gen_and_algebraic_trivial (path_x Nat_index_type) (path_x Nat_index_type)} {I I' : Finset Nat_index_type} (w : product_extension_data r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem rank_multiplicative_on_kronecker_product : multiplicative_on_kronecker_product w.A.r w.B.r w.r := w.mul

theorem pair_with_basepoint_left {u : w.A.C} (hu : is_valid_c w.A u) (u' : w.B.C) : w.r.rmk_monotone_in_element (u, u') (w.A.pc path_x.zero_2, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_2 _, w.pair_with_basepoint_left x b u' hx hσ]

theorem pair_with_basepoint_right (u : w.A.C) {u' : w.B.C} (hu : is_valid_c w.B u') : w.r.rmk_monotone_in_element (u, u') (u, w.B.pc path_x.zero_2) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_2 _, w.pair_with_basepoint_right x b u hx hσ]

theorem pair_with_basepoint_left_R {τ : w.A.R} (hτ : is_valid_r w.A τ) (τ' : w.B.R) : w.r.monotone_in_tau (τ, τ') (w.A.pr path_x.zero_2, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_3 _, w.pair_with_basepoint_left_R x b τ' hx hσ]

theorem pair_with_basepoint_right_R (τ : w.A.R) {τ' : w.B.R} (hτ : is_valid_r w.B τ') : w.r.monotone_in_tau (τ, τ') (τ, w.B.pr path_x.zero_2) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [r_reflexive_submodule_rank_relation_3 _, w.pair_with_basepoint_right_R x b τ hx hσ]

theorem normalized_measure_of_basepoint_constant_one {I : Finset Nat_index_type} (F : indexed_extension_data r₀ I) :
    F.r.N (tag_of 0 fun _ => F.pr path_x.zero_2) (tag_of 0 fun _ => F.pc path_x.zero_2) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using unit_rank_bound F Unit)

theorem embedding_A_into_product : compatible_embedding_submodule_rank_relation w.A w.r (fun u => (u, w.B.pc path_x.zero_2)) fun τ => (τ, w.B.pr path_x.zero_2) where
  commutation_preserves_relation := w.commutation_preserves_relation
  S_N_recurrence {ι κ} _ _ b a m := by
    have h := w.mul b a m (tag_of 0 fun _ : Unit => w.B.pr path_x.zero_2) (tag_of 0 fun _ : Unit => w.B.pc path_x.zero_2) 1
    rw [normalized_measure_of_basepoint_constant_one, mul_one,
      ← w.r.sub_reindex_invariant _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, tag_of]
    · funext i; simp [Tag.map, Tag.mul, tag_of]
    · ext k i; simp
  dual_relation_holds_for_inr_element _ hu := pair_with_basepoint_left w hu _
  filter_limit_single_component _ hτ := pair_with_basepoint_left_R w hτ _

theorem embedding_B_into_product : compatible_embedding_submodule_rank_relation w.B w.r (fun u => (w.A.pc path_x.zero_2, u)) fun τ => (w.A.pr path_x.zero_2, τ) where
  commutation_preserves_relation := w.commutation_preserves_relation
  S_N_recurrence {ι κ} _ _ b a m := by
    have h := w.mul (tag_of 0 fun _ : Unit => w.A.pr path_x.zero_2) (tag_of 0 fun _ : Unit => w.A.pc path_x.zero_2) 1 b a m
    rw [normalized_measure_of_basepoint_constant_one, one_mul,
      ← w.r.sub_reindex_invariant _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, tag_of]
    · funext i; simp [Tag.map, Tag.mul, tag_of]
    · ext k i; simp
  dual_relation_holds_for_inr_element _ hu := pair_with_basepoint_right w _ hu
  filter_limit_single_component _ hτ := pair_with_basepoint_right_R w _ hτ

variable {w} {ρ : relation_data_indexed_norm_entropy_fiber w.r}
  (W : parameter_conditions ρ (w.A.pc path_x.zero_2, w.B.pc path_x.zero_2) (w.A.pr path_x.zero_2, w.B.pr path_x.zero_2))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, is_valid_c w.A (a i)) (ha' : ∀ i, is_valid_c w.B (a' i)) (hb : ∀ k, is_valid_r w.A (b k)) (hb' : ∀ k, is_valid_r w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem measure_mul_span_wedge_mixed : finite_strict_complete_distance.log_cubed_bound (M := W.N) ((sup_map_matrix q fun i => mapped_sub W (a i, w.B.pc path_x.zero_2)).rel_prod_x
      (prodLift_x p' fun k => psi_bot_comap W (w.A.pr path_x.zero_2, b' k))) =
    finite_strict_complete_distance.log_cubed_bound (M := W.N) (sup_map_matrix q fun i => mapped_sub W (a i, w.B.pc path_x.zero_2)) *
      finite_strict_complete_distance.log_cubed_bound (M := W.N) (prodLift_x p' fun k => psi_bot_comap W (w.A.pr path_x.zero_2, b' k)) := by
  classical
  rw [(embedding_A_into_product w).cardinality_q_transform W ha, (embedding_B_into_product w).cardinality_p_transform W hb', diag_eq_inf_left_right, left_of_anti_diag_tmul_one, right_of_diag_one_tmul,
    cardinality_norm_difference (a := fun i : ι × μ' => (a i.1, w.B.pc path_x.zero_2))
      (b := fun k : μ × κ' => (w.A.pr path_x.zero_2, b' k.2)) (fun i => pair_with_basepoint_left w (ha i.1) _)
      (fun k => pair_with_basepoint_right_R w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    multiplicative_on_kronecker_product.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr path_x.zero_2) a q (fun _ => w.B.pr path_x.zero_2) (fun _ => w.B.pc path_x.zero_2) 1,
    multiplicative_on_kronecker_product.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr path_x.zero_2) a q b' (fun _ => w.B.pc path_x.zero_2) p', unit_rank_bound, mul_sub]

include hb ha' in
theorem measure_mul_wedge_span_mixed : finite_strict_complete_distance.log_cubed_bound (M := W.N) ((prodLift_x p fun k => psi_bot_comap W (b k, w.B.pr path_x.zero_2)).rel_prod_x
      (sup_map_matrix q' fun i => mapped_sub W (w.A.pc path_x.zero_2, a' i))) =
    finite_strict_complete_distance.log_cubed_bound (M := W.N) (prodLift_x p fun k => psi_bot_comap W (b k, w.B.pr path_x.zero_2)) *
      finite_strict_complete_distance.log_cubed_bound (M := W.N) (sup_map_matrix q' fun i => mapped_sub W (w.A.pc path_x.zero_2, a' i)) := by
  classical
  rw [(embedding_A_into_product w).cardinality_p_transform W hb, (embedding_B_into_product w).cardinality_q_transform W ha', diag_eq_inf_left_right, left_of_diag_tmul_one, right_of_anti_diag_one_tmul, inf_comm,
    cardinality_norm_difference (a := fun i : μ × ι' => (w.A.pc path_x.zero_2, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr path_x.zero_2)) (fun i => pair_with_basepoint_right w _ (ha' i.2))
      (fun k => pair_with_basepoint_left_R w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    multiplicative_on_kronecker_product.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr path_x.zero_2) (fun _ => w.A.pc path_x.zero_2) 1
      (fun _ => w.B.pr path_x.zero_2) a' q',
    multiplicative_on_kronecker_product.tag_of (rank_multiplicative_on_kronecker_product w) b (fun _ => w.A.pc path_x.zero_2) p (fun _ => w.B.pr path_x.zero_2) a' q', unit_rank_bound, sub_mul]

include ha ha' in
theorem measure_mul_span_span : finite_strict_complete_distance.log_cubed_bound (M := W.N) ((sup_map_matrix q fun i => mapped_sub W (a i, w.B.pc path_x.zero_2)).rel_prod_x
      (sup_map_matrix q' fun i => mapped_sub W (w.A.pc path_x.zero_2, a' i))) =
    finite_strict_complete_distance.log_cubed_bound (M := W.N) (sup_map_matrix q fun i => mapped_sub W (a i, w.B.pc path_x.zero_2)) *
      finite_strict_complete_distance.log_cubed_bound (M := W.N) (sup_map_matrix q' fun i => mapped_sub W (w.A.pc path_x.zero_2, a' i)) := by
  classical
  rw [(embedding_A_into_product w).cardinality_q_transform W ha, (embedding_B_into_product w).cardinality_q_transform W ha', diag_eq_inf_left_right, left_of_anti_diag_tmul_one, right_of_anti_diag_one_tmul]
  have h := finite_strict_complete_distance.modular_law (M := W.N)
    (sup_map_matrix (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => mapped_sub W (a i.1, w.B.pc path_x.zero_2))
    (sup_map_matrix ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => mapped_sub W (w.A.pc path_x.zero_2, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => mapped_sub W (a i.1, w.B.pc path_x.zero_2))
      fun i : μ × ι' => mapped_sub W (w.A.pc path_x.zero_2, a' i.2)) =
      fun i => mapped_sub W (product_index_map (w.A.pc path_x.zero_2) (w.B.pc path_x.zero_2) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← fromCols_sup, e, cardinality_q_transform (by rintro (i | i); exacts [pair_with_basepoint_left w (ha i.1) _, pair_with_basepoint_right w _ (ha' i.2)]),
    tensor_rank_product_formula w.commutation_preserves_relation (rank_multiplicative_on_kronecker_product w) (valid_c_implies_N_property _ ha q) (valid_c_implies_N_property _ ha' q') (unit_rank_bound _ μ) (unit_rank_bound _ μ')
      (fun i => pair_with_basepoint_left w (ha i)) fun u j => pair_with_basepoint_right w u (ha' j),
    cardinality_q_transform (a := fun i : ι × μ' => (a i.1, w.B.pc path_x.zero_2)) fun i => pair_with_basepoint_left w (ha i.1) _,
    cardinality_q_transform (a := fun i : μ × ι' => (w.A.pc path_x.zero_2, a' i.2)) fun i => pair_with_basepoint_right w _ (ha' i.2),
    multiplicative_on_kronecker_product.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr path_x.zero_2) a q (fun _ => w.B.pr path_x.zero_2) (fun _ => w.B.pc path_x.zero_2) 1,
    multiplicative_on_kronecker_product.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr path_x.zero_2) (fun _ => w.A.pc path_x.zero_2) 1
      (fun _ => w.B.pr path_x.zero_2) a' q',
    unit_rank_bound, unit_rank_bound] at h
  linarith

include hb hb' in
theorem measure_mul_wedge_wedge : finite_strict_complete_distance.log_cubed_bound (M := W.N) ((prodLift_x p fun k => psi_bot_comap W (b k, w.B.pr path_x.zero_2)).rel_prod_x
      (prodLift_x p' fun k => psi_bot_comap W (w.A.pr path_x.zero_2, b' k))) =
    finite_strict_complete_distance.log_cubed_bound (M := W.N) (prodLift_x p fun k => psi_bot_comap W (b k, w.B.pr path_x.zero_2)) *
      finite_strict_complete_distance.log_cubed_bound (M := W.N) (prodLift_x p' fun k => psi_bot_comap W (w.A.pr path_x.zero_2, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => psi_bot_comap W (b k.1, w.B.pr path_x.zero_2))
      fun k : μ × κ' => psi_bot_comap W (w.A.pr path_x.zero_2, b' k.2)) =
      fun k => psi_bot_comap W (product_index_map (w.A.pr path_x.zero_2) (w.B.pr path_x.zero_2) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(embedding_A_into_product w).cardinality_p_transform W hb, (embedding_B_into_product w).cardinality_p_transform W hb', diag_eq_inf_left_right, left_of_diag_tmul_one, right_of_diag_one_tmul, ← kernel_from_rows, e,
    cardinality_p_transform (by rintro (k | k); exacts [pair_with_basepoint_left_R w (hb k.1) _, pair_with_basepoint_right_R w _ (hb' k.2)]),
    norm_product_formula_submodule_rank_relation w.commutation_preserves_relation (rank_multiplicative_on_kronecker_product w) (valid_r_implies_N_property _ hb p) (valid_r_implies_N_property _ hb' p') (unit_rank_bound _ μ) (unit_rank_bound _ μ')
      (fun k => pair_with_basepoint_left_R w (hb k)) fun τ k => pair_with_basepoint_right_R w τ (hb' k), ← Matrix.one_kronecker_one,
    multiplicative_on_kronecker_product.tag_of (rank_multiplicative_on_kronecker_product w) (fun _ => w.A.pr path_x.zero_2) (fun _ => w.A.pc path_x.zero_2) 1 (fun _ => w.B.pr path_x.zero_2)
      (fun _ => w.B.pc path_x.zero_2) 1, unit_rank_bound, unit_rank_bound]
  ring

theorem smul_submodule_rank {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, is_valid_subspace (F := w.A) (fun u => (u, w.B.pc path_x.zero_2)) (fun τ => (τ, w.B.pr path_x.zero_2)) W (U i))
    (hU' : ∀ i, is_valid_subspace (F := w.B) (fun u => (w.A.pc path_x.zero_2, u)) (fun τ => (w.A.pr path_x.zero_2, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = sup_map_matrix q U) ∨ ∃ p, S = prodLift_x p U)
    (hT : (∃ q, T = sup_map_matrix q U') ∨ ∃ p, T = prodLift_x p U') : finite_strict_complete_distance.log_cubed_bound (M := W.N) (S.rel_prod_x T) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := exists_complex_lift hU q
    obtain ⟨a', q', ha', e'⟩ := exists_complex_lift hU' q'
    rw [e, e']; exact measure_mul_span_span W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := exists_complex_lift hU q
    obtain ⟨b', p', hb', e'⟩ := exists_real_lift hU' p'
    rw [e, e']; exact measure_mul_span_wedge_mixed W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := exists_real_lift hU p
    obtain ⟨a', q', ha', e'⟩ := exists_complex_lift hU' q'
    rw [e, e']; exact measure_mul_wedge_span_mixed W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := exists_real_lift hU p
    obtain ⟨b', p', hb', e'⟩ := exists_real_lift hU' p'
    rw [e, e']; exact measure_mul_wedge_wedge W hb hb' p p'

def tag_morphism {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def height_data_structure_ultrafilter_limit_independence (I I' : Finset Nat_index_type) : Type := {p : path_x Nat_index_type × path_x Nat_index_type // is_valid_indexed_element I p.1 ∧ is_valid_indexed_element I' p.2}

def pullback_sum_measure_submodule_rank_relation_2 (I I' : Finset Nat_index_type) (ρ₀ : relation_data_indexed_norm_entropy_fiber r₀) :=
  ρ₀.pull (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => p.1.1.add p.1.2) (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => p.1.1.add p.1.2)

def pullback_product_measure (ρ : relation_data_indexed_norm_entropy_fiber w.r) :=
  ρ.pull (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tag_morphism fun p : height_data_structure_ultrafilter_limit_independence I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def height_data_structure_ultrafilter_limit_independence.zero_2 (I I' : Finset Nat_index_type) : height_data_structure_ultrafilter_limit_independence I I' := ⟨(path_x.zero_2, path_x.zero_2), zero_step_function I, zero_step_function I'⟩

theorem equivariant_ineq_embedding (ρ₀ : relation_data_indexed_norm_entropy_fiber r₀) (ρ : relation_data_indexed_norm_entropy_fiber w.r) :
    approximation_data_height_comparison_framework (ρ := pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.zero_2 I I', 0⟩ ⟨height_data_structure_ultrafilter_limit_independence.zero_2 I I', 0⟩
      (ρ₀.U ⟨path_x.zero_2, 0⟩ ⊔ ρ₀.K ⟨path_x.zero_2, 0⟩) (ρ₀.K ⟨path_x.zero_2, 0⟩)
      (ρ.U ⟨(w.A.pc path_x.zero_2, w.B.pc path_x.zero_2), 0⟩ ⊔ ρ.K ⟨(w.A.pr path_x.zero_2, w.B.pr path_x.zero_2), 0⟩)
      (ρ.K ⟨(w.A.pr path_x.zero_2, w.B.pr path_x.zero_2), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (add_zero_right path_x.zero_2).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (add_zero_right path_x.zero_2).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : relation_data_indexed_norm_entropy_fiber r₀} (m : step_readability_data ρ₀)

theorem path_integral_bound_submodule_rank_relation {x : path_x Nat_index_type} (hx : x.chain_of_boxes) (γ : ℝ → height_data_structure_ultrafilter_limit_independence I I') (h₀ : γ 0 = height_data_structure_ultrafilter_limit_independence.zero_2 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = truncated_shift x y) (b : ℝ) :
    equivalent_characters (ρ := pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.zero_2 I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨(w.A.pr path_x.zero_2, w.B.pr path_x.zero_2), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := equivariant_ineq_embedding ρ₀ ρ
  rw [← h₀] at L
  have e : (pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀).step_indicator_diff_orthogonal_pair_lattice_steps ⟨γ 0, 0⟩ γ 0 b = sub_shifted_pair ρ₀ x 0 b := by
    rw [sub_shifted_pair, ← funext hγ, ← (add_zero_right path_x.zero_2).1, h₀]
    rfl
  have h := approximation_data_height_comparison_framework.step_indicator_diff_orthogonal_pair_lattice_steps (ρ := pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀) (ρ' := pullback_product_measure ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem existence_of_decomposition_A (h : compatible_relation r₀) {S : m.W.N.Sub μ} (hS : submodule_generation_predicate (step_function_set path_x.chain_of_boxes m.F I) μ S) :
    ∃ S' : W.N.Sub μ, equivalent_characters (ρ := pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.zero_2 I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, is_valid_subspace (F := w.A) (fun u => (u, w.B.pc path_x.zero_2)) (fun τ => (τ, w.B.pr path_x.zero_2)) W (U k)) ∧
        ((∃ q, S' = sup_map_matrix q U) ∨ ∃ p, S' = prodLift_x p U) := by
  refine approximation_data_height_comparison_framework.basic_open_set (ρ := pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀) (ρ' := pullback_product_measure ρ) (equivariant_ineq_embedding ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : is_valid_indexed_element I x := ⟨hx, hI⟩
  exact ⟨_, path_integral_bound_submodule_rank_relation W m hx (fun y => ⟨(truncated_shift x y, path_x.zero_2), hx'.truncated_shift y, zero_step_function I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (add_zero_right _).1) b, (embedding_A_into_product w).read_validity W h hx' b⟩

theorem existence_of_decomposition_B (h : compatible_relation r₀) {T : m.W.N.Sub μ} (hT : submodule_generation_predicate (step_function_set path_x.chain_of_boxes m.F I') μ T) :
    ∃ T' : W.N.Sub μ, equivalent_characters (ρ := pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀) (ρ' := pullback_product_measure ρ) ⟨height_data_structure_ultrafilter_limit_independence.zero_2 I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, is_valid_subspace (F := w.B) (fun u => (w.A.pc path_x.zero_2, u)) (fun τ => (w.A.pr path_x.zero_2, τ)) W (U k)) ∧
        ((∃ q, T' = sup_map_matrix q U) ∨ ∃ p, T' = prodLift_x p U) := by
  refine approximation_data_height_comparison_framework.basic_open_set (ρ := pullback_sum_measure_submodule_rank_relation_2 I I' ρ₀) (ρ' := pullback_product_measure ρ) (equivariant_ineq_embedding ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : is_valid_indexed_element I' x := ⟨hx, hI⟩
  exact ⟨_, path_integral_bound_submodule_rank_relation W m hx (fun y => ⟨(path_x.zero_2, truncated_shift x y), zero_step_function I, hx'.truncated_shift y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (add_zero_right _).2) b, (embedding_B_into_product w).read_validity W h hx' b⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
