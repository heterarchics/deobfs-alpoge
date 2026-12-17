module

public import Proofs.finset_measure_support
public import Proofs.slice_measure_subadditivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space finite_strict_complete_distance

theorem linear_bound_implies_nonpositive_probabilistic_independence_bounds {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem norm_of_partial_sum {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, poly_resultant (z i) = c)
    (h : ∀ N, inner_product_form (partial_sum_in_set z N) (z N) = 0) (N : ℕ) : poly_resultant (partial_sum_in_set z N) = c * √N := by
  have sq : poly_resultant (partial_sum_in_set z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [partial_sum_in_set]
    | succ N ih => rw [partial_sum_in_set, norm_add_sq_x, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem cone_structure_probabilistic_independence_bounds.partial_sum_in_set {𝒦 : Set X} (h : cone_structure_probabilistic_independence_bounds 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : partial_sum_in_set z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
theorem scalar_partial_sum_zero {x : X} (g : ℕ → equiv_relabeling_as_monodromy_matrix) (h : ∀ N, inner_product_form (partial_sum_in_set (fun i => g i • x) N) (g N • x) = 0) : is_nonpositive_on_special_set x := by
  intro p hp
  refine linear_bound_implies_nonpositive_probabilistic_independence_bounds (D := poly_resultant p * poly_resultant x) fun N _ => ?_
  have hn : ∀ i, poly_resultant (g i • x) = poly_resultant x := fun i => by rw [poly_resultant, ← smul_zero_eq_zero_indexed_family_kernel_2 (g i), _root_.dist_smul, poly_resultant]
  have h₁ := norm_partial_sum_le_total p (fun i => g i • x) N
  have h₂ : ∀ i, inner_product_form p (g i • x) = inner_product_form x p := fun i => by rw [← hp (g i), smul_invariant_pairing, hp, dist_symm_normed_cone_structure]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← norm_of_partial_sum (norm_nonneg_normed_cone_structure_2 x) hn h]
  exact h₁.trans ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _))

theorem norm_partial_sum_bound_probabilistic_independence_bounds {I σ J} (h : partition_extension_structure ∅ I σ J) {x : X} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) {N : ℕ}
    (pos : 0 < N) : poly_resultant (partial_sum_in_set (fun i => σ i • x) N) ≤ poly_resultant x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := scaled_avg_cond_exp_distance_bound h (u := x) (by simpa using hx) pos
  rw [cond_exp_empty_is_unconditional hx, (zero_canonical_projection_iff x).1 hN, ← poly_resultant, scaled_partial_sum_probabilistic_independence_bounds_2, norm_smul_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_2 _) (mul_nonneg (norm_nonneg_normed_cone_structure_2 _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι]

theorem vanishing_component {x : W.M.F} (h : is_nonpositive_on_special_set x) : x.step_mean = 0 := by
  have inv : ∀ c, pointwise_stabilizer (step_function_structure_entropy_decomposition_determinant.const c : W.M.F) := fun c g =>
    step_function_structure_entropy_decomposition_determinant.map_const_is_const _ (W.log_bound_invariant g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.pairing_const_left] at h₁ h₂
  linarith

theorem sum_le_partial_sum_norm (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, integrated_slice_measure (z i) S ≤ integrated_slice_measure (partial_sum_in_set z N) S := by
  induction N with
  | zero =>
    have e : slice_measure_difference (0 : W.M.F) S = 0 := funext fun a => by
      rw [slice_measure_difference, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]; split_ifs <;> simp [val_bot_eq_zero_matroid_filtration_valuation]
    simp [partial_sum_in_set, integrated_slice_measure, e]
  | succ N ih => rw [Finset.sum_range_succ, partial_sum_in_set]; linarith [weight_superadditive (partial_sum_in_set z N) (z N) S]

theorem evaluation_invariant_under_group_action_probabilistic_independence_bounds (g : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) (S : W.M.Sub ι) : integrated_slice_measure (g • x) ((W.act.hom g).app ι S) = integrated_slice_measure x S := by
  simp only [integrated_slice_measure, slice_measure_difference, W.admissible_smul_unfold, W.admissible_smul_step_commutes, ← matroid_structure_entropy_decomposition_determinant_2.Hom.hom_commutes_with_pow, ← matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, W.log_bound_invariant]

theorem finite_support_from_indexed_condition {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (W.F x) := fun g _ hg hd => by
  rw [W.admissible_smul_unfold, W.action_commutes_with_embedding_admissible_group_action g ⟨I, h⟩, h.move_disjoint_support_trivial hg hd.symm]

theorem exists_complement_stabilizing_sub {I : Finset pair_index_type_entropy_decomposition_determinant} {S : W.M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (complement_family W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : equiv_relabeling_as_monodromy_matrix) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : equiv_relabeling_as_monodromy_matrix) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : equiv_relabeling_as_monodromy_matrix) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : equiv_relabeling_as_monodromy_matrix) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg left_kernel_of_one_minus_eps => congrArg (step_function_structure_entropy_decomposition_determinant.step · a) (finite_support_from_indexed_condition hx g J hg left_kernel_of_one_minus_eps)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_bot_hom_submodule_lattice_action_2 _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [matroid_structure_entropy_decomposition_determinant_2.Hom.graded_component_homomorphism_compat, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [matroid_structure_entropy_decomposition_determinant_2.Hom.reindex_t_app, h.2 g J hg hd]⟩

theorem evaluation_nonpositive_on_support {I : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) {S : W.M.Sub ι}
    (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (complement_family W I) ι S) : integrated_slice_measure x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := exists_complement_stabilizing_sub hS
  obtain ⟨σ, J, hσ, left_kernel_of_one_minus_eps⟩ := partition_extension_exists (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := weight_bounded_by_norm S
  refine linear_bound_implies_nonpositive_probabilistic_independence_bounds (D := C * poly_resultant x) fun N pos => ?_
  have e : ∀ i, integrated_slice_measure (σ i • x) S = integrated_slice_measure x S := fun i => by
    rw [← evaluation_invariant_under_group_action_probabilistic_independence_bounds (σ i) x S,
      fix (σ i) _ (hσ.depends_on_union_smul i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (left_kernel_of_one_minus_eps i).symm⟩)]
  have h₁ := sum_le_partial_sum_norm (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (norm_partial_sum_bound_probabilistic_independence_bounds hσ hN hx pos) hC))

theorem evaluation_zero_on_vanishing_support {I : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (ind : ∀ U ∈ complement_family W I, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) x = 0) {S : W.M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (complement_family W I) ι S) :
    integrated_slice_measure x S = 0 :=
  weight_vanishing_criterion (vanishing_component hN) (fun _ _ _ h => evaluation_nonpositive_on_support hN hx h) (fun U hU => by rw [integrated_slice_equals_transform, ind U hU]) hS

theorem pairing_step_vanishing {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (ind : ∀ U ∈ complement_family W I, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) x = 0) (hy : all_steps_in_complement_family W I y) : inner_product_form x y = 0 :=
  pairing_vanishing_criterion (vanishing_component hN) (fun _ hS => evaluation_zero_on_vanishing_support hN hx ind hS) hy

theorem pairing_factorization_for_independent_sub {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, log_cubed_bound (U ⊓ x.step a) = log_cubed_bound U * log_cubed_bound (x.step a)) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) x = log_cubed_bound U * x.step_mean := by
  have top : log_cubed_bound (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.step_mean, ← step_function_structure_entropy_decomposition_determinant.pairing_const_left, ← step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula, step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula,
    ← integral_const_mul]
  simp only [val_unfold, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end entropy_decomposition_determinant.probabilistic_independence_bounds
