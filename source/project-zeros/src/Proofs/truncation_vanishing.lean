module

public import Proofs.approximation_transfer_2
public import Proofs.mapped_points_distance_bound
public import Proofs.sl2_approximation
public import Proofs.step_projection_volume
public import Proofs.pi_map_submodule_rank
public import Proofs.projection_orth_decomp
public import Proofs.lattice_step_functions
public import Proofs.sup_convolution_approximation
public import Proofs.step_function_operations
public import Proofs.normed_cone_structure
public import Proofs.admissible_density_projection
public import Proofs.ball_truncation_lattice
public import Proofs.step_function_norm_bounds
public import Proofs.equidistribution_approximation
public import Proofs.admissible_group_action

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.scaled_lattice_approximation.truncation_vanishing_and_scaled_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem group_action_commutes_with_truncation (g : equiv_relabeling_as_monodromy_matrix) (R : ℕ) (y : w.A.M.F) : g • matrix_step_filtration_foundations.trunc_id_of_bounded R y = matrix_step_filtration_foundations.trunc_id_of_bounded R (g • y) := by
  have e : ∀ u : w.A.M.F, g • u = w.A.cyclic_permutation g u := fun _ => rfl
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [e, e, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  simp only [matrix_step_filtration_foundations.trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact (w.A.act.hom g).hom_map_top_hom_submodule_lattice_action_3
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  · exact (w.A.act.hom g).hom_map_bot_hom_submodule_lattice_action_3

theorem rounding_preserves {Γ : Type} {Z : product_finite_type → Γ} {y : w.A.M.F} (h : stabilizer_of_coloring Z y) (R : ℕ) : stabilizer_of_coloring Z (matrix_step_filtration_foundations.trunc_id_of_bounded R y) :=
  fun g hg => by rw [group_action_commutes_with_truncation, h g hg]

theorem scalar_mult_preserves_vanishing {Γ : Type} {Z : product_finite_type → Γ} {y : w.A.M.F} (h : stabilizer_of_coloring Z y) (c : ℝ≥0) : stabilizer_of_coloring Z (c • y) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.smul c y h

theorem norm_additive (x y : w.A.M.F) : (x ⊞₂ y).is_rat_of = x.is_rat_of ⊞₂ y.is_rat_of := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of]
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add, ← step_function_structure_entropy_decomposition_determinant.step_add_compose, ← step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, op_commutativity, ← step_function_structure_entropy_decomposition_determinant.shift_convolution_commute,
    op_commutativity]

theorem commutes_with_finset_sum {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) : (span_of_finset_pairwise s u).is_rat_of = span_of_finset_pairwise s fun i => (u i).is_rat_of := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simpa using step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, norm_additive, ih]

theorem matrix_construction_vanishing_entry {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) (R : ℕ)
    (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((fun _ => (0 : w.A.M.F)) v) R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun _ => (0 : w.A.M.F)) R h).mk_step_function_data.support_pair p = 0 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  set zero_lt_D_one := build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun _ => (0 : w.A.M.F)) 0 (fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2) with hD0
  have h1 := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun _ => (0 : w.A.M.F)) R h) zero_lt_D_one rfl p hp
  have h_coeff_eq_5 : dist ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun _ => (0 : w.A.M.F)) R h).mk_step_function_data.support_pair p) (zero_lt_D_one.mk_step_function_data.support_pair p) ≤ 0 := by
    refine h1.trans (le_of_eq ?_)
    simp [hD0, build_diophantine_approx_data]
  have h2 := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity zero_lt_D_one hp
  have h_matrix_eq : zero_lt_D_one.total_rank_sum = 0 := by simp [hD0, build_diophantine_approx_data, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
  rw [h_matrix_eq] at h2
  have h2' := additive_combinatorics_sieve.integrality_transfer h2
  rw [Nat.cast_zero] at h2'
  have h3 := lattice_element_bounds_and_evaluations.bound_implies_norm_leq hm le_rfl h2'
  have h4 : zero_lt_D_one.mk_step_function_data.support_pair p = 0 := by
    rw [← norm_eq_zero_iff_normed_cone_structure]
    exact le_antisymm (by exact_mod_cast h3) (dist_nonneg)
  have h5 := dist_le_zero.1 h_coeff_eq_5
  rw [h5, h4]

theorem scaled_vanishing_bound {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) :
    step_function_threshold_probabilistic_independence_bounds (t • u) R := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
    convert h1 using 2
    field_simp
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
    apply h2
    exact (lt_div_iff₀ height_of_finite_family_nonneg).2 (by rw [div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']; exact ha)

theorem dist_scaled_approx_bound {a u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ} (hu : step_function_threshold_probabilistic_independence_bounds u (R / t))
    (hd : dist u a ≤ o) : dist (t • a) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • a)) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hc : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := step_function_threshold_probabilistic_independence_bounds.norm_bound_idempotent (by exact_mod_cast scaled_vanishing_bound ht hu)
  have h1 : dist (t • a) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hd t.2
  have h2 : dist (t • u) ((t • a).is_rat_trunc (R : ℝ≥0)) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • u) (t • a)
    rw [hc] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (by rw [dist_comm]; exact h1)
  have h3 : dist ((t • a).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • a)) ≤ 1 := by
    have h := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • a).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h
    exact h
  have := dist_triangle4 (t • a) (t • u) ((t • a).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • a))
  linarith

theorem finset_sum_approx_scale {σ : Type} (s : Finset σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u α) R) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (span_of_finset_pairwise s u) (s.card * R) := by
  unfold span_of_finset_pairwise
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => simpa using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring


theorem finset_approx_dist_bound {σ : Type} (s : Finset σ) {a u : σ → w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ}
    (h_matrix_eq : s.card * R' ≤ R) {o : ℝ} (hu : ∀ α, step_function_threshold_probabilistic_independence_bounds (u α) (R' / t))
    (hd : ∀ α, dist (u α) (a α) ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • span_of_finset_pairwise s a)) (span_of_finset_pairwise s fun α => matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • a α)) ≤
      s.card * (2 * (t * o) + 3) := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : matrix_step_filtration_foundations.trunc_id_of_bounded R (0 : w.A.M.F) = 0 := (matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2.mono (Nat.zero_le R)).trunc_id_of_bounded
    simp [finsum_empty_is_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, h0]
  · set S := span_of_finset_pairwise s fun α => matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • a α) with h_s_def_2
    set X := t • span_of_finset_pairwise s a with hX
    have hS : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations S R := (finset_sum_approx_scale s fun α => matrix_step_filtration_foundations.trunc_satisfies_bound R' _).mono h_matrix_eq
    have term_nairsn : matrix_step_filtration_foundations.trunc_id_of_bounded R S = S := hS.trunc_id_of_bounded
    have e1 : dist (matrix_step_filtration_foundations.trunc_id_of_bounded R X) (X.is_rat_trunc (R : ℝ≥0)) ≤ 1 := by
      have h := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (X.is_rat_trunc (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      rw [dist_comm]
      exact h
    have e2 : dist (X.is_rat_trunc (R : ℝ≥0)) (S.is_rat_trunc (R : ℝ≥0)) ≤ dist X S := by
      have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul X S
      simpa only [NNReal.coe_one, one_mul] using h
    have eval_rename_sum_inr_eq_aeval_map : dist (S.is_rat_trunc (R : ℝ≥0)) S ≤ 1 := by
      have h := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (S.is_rat_trunc (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      have h' : (S.is_rat_trunc (R : ℝ≥0)).quantize_step 1 0 one_pos = S := term_nairsn
      rw [h'] at h
      exact h
    have bounded_rational_projection_from_linear_map : dist X S ≤ ∑ α ∈ s, dist (t • a α) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • a α)) := by
      rw [hX, scalar_mul_sum_commutes]
      exact dist_weighted_avg_le_sum_dist s _ _
    have bounded_height_and_index_main_implication : ∑ α ∈ s, dist (t • a α) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • a α)) ≤ s.card * (2 * (t * o) + 1) := by
      calc _ ≤ ∑ _α ∈ s, (2 * ((t : ℝ) * o) + 1) :=
            Finset.sum_le_sum fun α _ => dist_scaled_approx_bound ht (hu α) (hd α)
        _ = s.card * (2 * (t * o) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R X) (X.is_rat_trunc (R : ℝ≥0)) (S.is_rat_trunc (R : ℝ≥0)) S
    nlinarith

theorem list_foldr_approx_scale {σ : Type} (l : List σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u α) R) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring

theorem list_foldr_preserves_property {σ Γ : Type} (Z : product_finite_type → Γ) (l : List σ) {u : σ → w.A.M.F} (hu : ∀ α ∈ l, stabilizer_of_coloring Z (u α)) :
    stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (fixed_set_of_cocycle_nonempty_closed Z).1.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (fixed_set_of_cocycle_nonempty_closed Z).1.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

theorem multi_dim_approx_dist_bound {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)] {X : product_finite_type → ∀ α, Γ' α}
    (hX : uniform_random_variable X) {approximation_step_frobenius_approximation_convergence : Fin k → σ → w.A.M.F} {R' : ℕ} (almost_every : ∀ v α, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (approximation_step_frobenius_approximation_convergence v α) R')
    (hfix : ∀ v α, stabilizer_of_coloring (fun o => X o α) (approximation_step_frobenius_approximation_convergence v α)) (l : List σ) (hl : l.Nodup) (respects_quadratic_scaling : ℕ)
    (hR : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((l.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) respects_quadratic_scaling) :
    dist ((build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
          (fun v => (l.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) respects_quadratic_scaling hR).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((l.map fun α => (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
          (fun v => approximation_step_frobenius_approximation_convergence v α) R' (fun v => almost_every v α)).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).foldr (· ⊞₂ ·) 0) ≤
      10 * k * l.length := by
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := existence_special_eigenvector.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  induction l generalizing respects_quadratic_scaling with
  | nil =>
    have h0 := matrix_construction_vanishing_entry (w := w) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) respects_quadratic_scaling hR zero_character_bounded_denominator
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero]
    rw [h0, dist_self]
  | cons a l ih =>
    obtain ⟨implies_hecke_eigenvec_and_sl2_triple_3, hl'⟩ := List.nodup_cons.1 hl
    have hy' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((l.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) (l.length * R') :=
      fun v => list_foldr_approx_scale l (almost_every v)
    have hs : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (approximation_step_frobenius_approximation_convergence v a ⊞₂ (l.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') :=
      fun v => (almost_every v a).box (hy' v)
    have h_mul_le_16 : uniform_random_variable (shifted_pair (fun o => X o a) fun o => fun j : {j // j ≠ a} => X o j) := by
      have := composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.piSplitAt a Γ')) X hX
      exact this
    have hX' : ∀ v, stabilizer_of_coloring (fun o => fun j : {j // j ≠ a} => X o j) ((l.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) := by
      intro v
      refine list_foldr_preserves_property _ l fun β hβ => (hfix v β).mono ?_
      have inductive_bound : β ≠ a := fun h => implies_hecke_eigenvec_and_sl2_triple_3 (h ▸ hβ)
      intro o o' h
      exact congrFun h ⟨β, inductive_bound⟩
    have bound_add_diophantine_approximation_bounds_7 := dist_sum_of_mapped_points_bounded hν existence_special_eigenvector h_mul_le_16 (fun v => almost_every v a) hy' hs (fun v => hfix v a) hX'
    set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
    set F : σ → w.A.M.F := fun α => (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
      (shear_rows_pairwise_independent hν) (fun v => approximation_step_frobenius_approximation_convergence v α) R' (fun v => almost_every v α)).mk_step_function_data.support_pair q with hF
    set D1 := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
      (fun v => ((a :: l).map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) respects_quadratic_scaling hR with hD1
    set D2 := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
      (fun v => approximation_step_frobenius_approximation_convergence v a ⊞₂ (l.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') hs with local_cont_diff_congruence_2
    set ring_hom_valuation_descend := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
      (fun v => (l.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0) (l.length * R') hy' with valuation_descend
    have g_eq : D1.g = D2.g := by rw [hD1, local_cont_diff_congruence_2]; rfl
    have exponent_bound_3 : ∀ v, D1.z v = D2.z v := fun v => by rw [hD1, local_cont_diff_congruence_2]; rfl
    have e0 : dist (D1.mk_step_function_data.support_pair q) (D2.mk_step_function_data.support_pair q) ≤ 0 := by
      refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D1 D2 g_eq q zero_character_bounded_denominator).trans (le_of_eq ?_)
      simp only [exponent_bound_3, dist_self, Finset.sum_const_zero]
    have e1 : dist (ring_hom_valuation_descend.mk_step_function_data.support_pair q) ((l.map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * l.length := ih hl' (l.length * R') hy'
    have e2 := normed_smul_metric_space.op_lipschitz (F a) (ring_hom_valuation_descend.mk_step_function_data.support_pair q) (F a) ((l.map F).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at e2
    have additive : dist (D2.mk_step_function_data.support_pair q) (F a ⊞₂ ring_hom_valuation_descend.mk_step_function_data.support_pair q) ≤ 10 * k := bound_add_diophantine_approximation_bounds_7
    show dist (D1.mk_step_function_data.support_pair q) (((a :: l).map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * ((a :: l).length : ℕ)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (dist_triangle4 (D1.mk_step_function_data.support_pair q) (D2.mk_step_function_data.support_pair q) (F a ⊞₂ ring_hom_valuation_descend.mk_step_function_data.support_pair q)
      (F a ⊞₂ (l.map F).foldr (· ⊞₂ ·) 0)).trans (add_le_add (add_le_add e0 additive) (e2.trans e1))
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end spectral_character_approximation.scaled_lattice_approximation.truncation_vanishing_and_scaled_approximation
