module

public import Proofs.vojta_zmod_two_decomposition
public import Proofs.slice_measure_rank_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space finite_strict_complete_distance

theorem nonpositive_from_sublinear_growth {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have valuation_bound_submodule_2 : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt valuation_bound_submodule_2.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt valuation_bound_submodule_2.le
  have := h N (by exact_mod_cast valuation_bound_submodule_2)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 valuation_bound_submodule_2)]
section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem norm_of_average_scales_sqrt {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, p_adic_norm_formula (z i) = c)
    (h : ∀ N, fin_sum_inclusion (average_in_convex_set z N) (z N) = 0) (N : ℕ) : p_adic_norm_formula (average_in_convex_set z N) = c * √N := by
  induction N with
  | zero => simp [average_in_convex_set, p_adic_norm_formula]
  | succ n ih =>
    have e : p_adic_norm_formula (average_in_convex_set z (n + 1)) ^ 2 = (c * √(n + 1 : ℕ)) ^ 2 := by
      rw [average_in_convex_set, norm_sq_expansion, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 e
theorem convex_cone_with_addition.average_in_convex_set {𝒦 : Set X} (h : convex_cone_with_addition 𝒦) {z : ℕ → X} {N : ℕ}
    (hz : ∀ i < N, z i ∈ 𝒦) : average_in_convex_set z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ n ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz n (by omega))
variable [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
theorem bounded_orbit_implies_fixed {x : X} (g : ℕ → equiv_relabeling_as_monodromy_matrix)
    (h : ∀ N, fin_sum_inclusion (average_in_convex_set (fun i => g i • x) N) (g N • x) = 0) : is_nonpositive_on_special_set x := fun p hp => by
  have hn : ∀ i, p_adic_norm_formula (g i • x) = p_adic_norm_formula x := fun i => by
    rw [p_adic_norm_formula, p_adic_norm_formula, ← dist_smul (g i) x 0, smul_zero_eq_zero_indexed_family_kernel_3]
  have e : ∀ i, fin_sum_inclusion p (g i • x) = fin_sum_inclusion x p := fun i => by rw [hermitian_trace_form_symmetric, ← smul_preserves_distance (g i) x p, hp]
  refine nonpositive_from_sublinear_growth (D := p_adic_norm_formula x * p_adic_norm_formula p) fun N _ => ?_
  have h₁ := sum_dist_le_dist_midpoint p (fun i => g i • x) N
  have h₂ := inner_le_norm_mul_norm_normed_cone_structure_3 p (average_in_convex_set (fun i => g i • x) N)
  rw [norm_of_average_scales_sqrt (norm_nonneg_normed_cone_structure_3 x) hn h N] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (fin_sum_inclusion p (average_in_convex_set (fun i => g i • x) N))]
theorem scaled_average_norm_bound {I σ J} (h : disjoint_partition_structure ∅ I σ J) {x : X} (hN : is_nonpositive_on_special_set x)
    (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) {N : ℕ} (pos : 0 < N) :
    p_adic_norm_formula (average_in_convex_set (fun i => σ i • x) N) ≤ p_adic_norm_formula x * √N := by
  have hm := scaled_averaging_squared_error_bound h (u := x) (by simpa using hx) pos
  rw [empty_support_proj_eq_base hx, (zero_iff_projection_zero x).1 hN, ← p_adic_norm_formula, scaled_partial_sum_probabilistic_independence_bounds_3, norm_smul_nnreal] at hm
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast pos
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) valuation_bound_submodule_2] at hm
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι]

theorem bounded_element_vanishes {x : W.M.F} (h : is_nonpositive_on_special_set x) : x.step_mean = 0 := by
  have e : ∀ c : ℝ, fin_sum_inclusion x ((0 : W.M.F).translate_step c) = c * x.step_mean := fun c => by
    rw [step_function_structure_entropy_decomposition_determinant.pairing_add_const_left]; simp
  have inv : ∀ c : ℝ, global_stabilizer ((0 : W.M.F).translate_step c) := fun c g => by
    rw [W.smul_eq_smul_def, W.commutes_with_group_action, W.action_fixes_zero]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [e] at h₁ h₂
  linarith
theorem sum_le_average_measure (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, integrated_slice_measure (z i) S ≤ integrated_slice_measure (average_in_convex_set z N) S := by
  have h_slice_measure_zero : integrated_slice_measure (0 : W.M.F) S = 0 := by
    cases isEmpty_or_nonempty ι
    · simp [integrated_slice_measure, slice_measure_empty_index]
    · rw [entropy_integral_formula, norm_eq_zero_iff_normed_cone_structure.1 ((embed_preserves_measure ι 0).trans (norm_eq_zero_iff_normed_cone_structure.2 rfl)), inner_zero_right_normed_cone_structure_3,
        mul_zero]
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact h_slice_measure_zero.symm.le
  | succ n ih =>
    rw [Finset.sum_range_succ, average_in_convex_set]
    linarith [entropy_superadditive (average_in_convex_set z n) (z n) S]
theorem measure_invariance_under_action (g : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) (S : W.M.Sub ι) :
    integrated_slice_measure (g • x) ((W.act.hom g).app ι S) = integrated_slice_measure x S := by
  have e : weighted_sum_f (g • x) ((W.act.hom g).app ι S) = weighted_sum_f x S := funext fun a => by
    rw [weighted_sum_f, weighted_sum_f, step_commutes_with_action_probabilistic_independence_bounds, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_pow, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, W.log_bound_invariant, W.log_bound_invariant]
  simp only [integrated_slice_measure, e]
theorem w_function_preserved_under_condition {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (W.F x) :=
  lifted_element_satisfies_predicate h
theorem existence_of_disjoint_complement {I : Finset pair_index_type_entropy_decomposition_determinant} {S : W.M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (disjoint_complement_family W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : equiv_relabeling_as_monodromy_matrix) J, Renaming g.1 J → Disjoint I' J →
      (W.act.hom g).app ι S = S := by
  have key : ∃ I', Disjoint I I' ∧ matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, Finset.disjoint_empty_right _, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (membership_monotone_in_index_probabilistic_independence_bounds (by simp) hU),
        b.mono fun _ hU => .gen (membership_monotone_in_index_probabilistic_independence_bounds (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨I', hd, hw⟩ := key
  exact ⟨I', hd, fun g J hg left_kernel_of_one_minus_eps => matroid_structure_entropy_decomposition_determinant_4.Hom.hom_eq_of_agree_on_spanning_set (W.act.hom g) (ψ := matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth _)
    (fun U hU => act_fixes_disjoint_membership hg left_kernel_of_one_minus_eps.symm hU) hw⟩
theorem pairing_nonpositive_bound {I : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) {S : W.M.Sub ι}
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (disjoint_complement_family W I) ι S) : integrated_slice_measure x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := existence_of_disjoint_complement hS
  obtain ⟨σ, J, hc, left_kernel_of_one_minus_eps⟩ := flat_measure_construction (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := entropy_bounded_by_norm S
  have e : ∀ i, integrated_slice_measure (σ i • x) S = integrated_slice_measure x S := fun i => by
    rw [← measure_invariance_under_action (σ i) x S, fix (σ i) _ (hc.H_property i).renaming.1
      (Finset.disjoint_union_right.2 ⟨hd.symm, (left_kernel_of_one_minus_eps i).symm⟩)]
  refine nonpositive_from_sublinear_growth (D := C * p_adic_norm_formula x) fun N valuation_bound_submodule_2 => ?_
  have h₁ := sum_le_average_measure (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  linarith [hfv (average_in_convex_set (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (scaled_average_norm_bound hc hN hx valuation_bound_submodule_2) hC]
theorem pairing_zero_under_vanishing {I : Finset pair_index_type_entropy_decomposition_determinant} {x : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (ind : ∀ U ∈ disjoint_complement_family W I, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv U) x = 0) {S : W.M.Sub ι}
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (disjoint_complement_family W I) ι S) : integrated_slice_measure x S = 0 :=
  entropy_vanishing_criterion (bounded_element_vanishes hN) (fun _ _ _ hS' => pairing_nonpositive_bound hN hx hS')
    (fun U hU => (entropy_rank_equivalence x U).trans (ind U hU)) hS
theorem pairing_vanishes_by_induction {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (ind : ∀ U ∈ disjoint_complement_family W I, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv U) x = 0) (hy : all_steps_in_complement_family W I y) : fin_sum_inclusion x y = 0 :=
  entropy_pairing_zero_criterion (bounded_element_vanishes hN) (fun _ hS => pairing_zero_under_vanishing hN hx ind hS) hy
theorem pairing_multiplicative_formula {U : W.M.Sub Unit} {x : W.M.F}
    (h : ∀ a, theta_log_map (U ⊓ x.step a) = theta_log_map U * theta_log_map (x.step a)) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv U) x = theta_log_map U * x.step_mean := by
  have e : ∀ a, weighted_sum_f x U a = theta_log_map U * weighted_sum_f x (⊤ : W.M.Sub Unit) a := fun a => by
    simp only [weighted_sum_f, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, top_inf_eq, h, finite_strict_complete_distance.rank_top_formula, Fintype.card_unit, Nat.cast_one,
      one_mul, W.mass]
    split_ifs <;> ring
  have e' : integrated_slice_measure x U = theta_log_map U * integrated_slice_measure x (⊤ : W.M.Sub Unit) := by simp only [integrated_slice_measure, e, integral_const_mul]
  rw [← entropy_rank_equivalence, e', entropy_top_submodule]
  simp
end entropy_decomposition_determinant.probabilistic_independence_bounds
