module

public import Proofs.cross_ratio_symmetry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
variable {A B C W X Y Z : full_equivalence_data a}

theorem inner_product_symmetry_inner_product_convergence (A B : full_equivalence_data a) : f_zero_distance A B = f_zero_distance B A := dist_symm_normed_cone_structure _ _
theorem bilinear_form_self_eq_sq (A : full_equivalence_data a) : f_zero_distance A A = norm_from_origin (A.f 0) ^ 2 := inner_self_eq_norm_sq_normed_cone_structure_2 _
theorem inner_product_nonnegativity_inner_product_convergence (A : full_equivalence_data a) : 0 ≤ f_zero_distance A A := by rw [bilinear_form_self_eq_sq]; positivity
theorem inner_product_smul_left_inner_product_convergence (c : ℝ≥0) (A B : full_equivalence_data a) : f_zero_distance (c • A) B = c * f_zero_distance A B := bregman_smul_left c _ _
theorem inner_product_smul_right_inner_product_convergence (c : ℝ≥0) (A B : full_equivalence_data a) : f_zero_distance A (c • B) = c * f_zero_distance A B := bregman_smul_right c _ _
theorem inner_product_respects_equivalence {A' B' : full_equivalence_data a} (h : Eqv A A') (h' : Eqv B B') : f_zero_distance A B = f_zero_distance A' B' := by
  rw [f_zero_distance, h.1, h'.1]
theorem equiv_refl_inner_product_convergence (A : full_equivalence_data a) : Eqv A A := ⟨rfl, rfl⟩
theorem equiv_symm_inner_product_convergence (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem equiv_trans_inner_product_convergence (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem equivalence_preserved_under_scaling (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem between_unique_eqv {Z' : full_equivalence_data a} (h : good_tuple_structure_growth_sequence_moments X Y Z) (h' : good_tuple_structure_growth_sequence_moments X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem le_smul_left (h : all_four_evals_vanish A B) (c : ℝ≥0) : all_four_evals_vanish (c • A) B := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using h.smul c 1
theorem le_smul_right (h : all_four_evals_vanish A B) (c : ℝ≥0) : all_four_evals_vanish A (c • B) := (le_smul_left h.symm c).symm
theorem between_inner_additivity (h : good_tuple_structure_growth_sequence_moments X Y Z) (hX : all_four_evals_vanish X W) (hY : all_four_evals_vanish Y W) : f_zero_distance W Z = f_zero_distance W X + f_zero_distance W Y := by
  rw [inner_product_symmetry_inner_product_convergence W, inner_product_symmetry_inner_product_convergence W, inner_product_symmetry_inner_product_convergence W, h.f_zero_distance hX hY]
theorem between_le_ZX (h : good_tuple_structure_growth_sequence_moments X Y Z) : all_four_evals_vanish Z X := h.Le_implies_mem (equiv_relation_reflexive X) h.1.symm
theorem between_le_ZY (h : good_tuple_structure_growth_sequence_moments X Y Z) : all_four_evals_vanish Z Y := h.Le_implies_mem h.1 (equiv_relation_reflexive Y)

theorem dist_sq_law_of_cosines_inner_product_convergence_2 (A B : full_equivalence_data a) : dist (A.f 0) (B.f 0) ^ 2 = f_zero_distance A A + f_zero_distance B B - 2 * f_zero_distance A B := by
  rw [dist_sq_formula_geodesic_square_embedding, bilinear_form_self_eq_sq, bilinear_form_self_eq_sq]
theorem dual_dist_fh_equal (h : all_four_evals_vanish A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, A.h_phi_norm_eq_f_zero (dual_basis_finite_support 0),
    B.h_phi_norm_eq_f_zero (dual_basis_finite_support 0), h.h_h_invariant_under_relation (dual_basis_finite_support 0)]
theorem equiv_of_le_and_nonpos_inner (h : all_four_evals_vanish A B) (h0 : f_zero_distance A A + f_zero_distance B B - 2 * f_zero_distance A B ≤ 0) : Eqv A B := by
  have hf : dist (A.f 0) (B.f 0) = 0 := by
    rw [← dist_sq_law_of_cosines_inner_product_convergence_2] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((dual_dist_fh_equal h).trans hf)⟩
theorem between_respects_eqv {X' Y' Z' : full_equivalence_data a} (h : good_tuple_structure_growth_sequence_moments X Y Z) (hX : Eqv X X') (hY : Eqv Y Y') (morphism_evaluation_at_points : Eqv Z Z') :
    good_tuple_structure_growth_sequence_moments X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← morphism_evaluation_at_points.1, h.2.1], by rw [← hX.2, ← hY.2, ← morphism_evaluation_at_points.2, h.2.2]⟩
theorem between_from_inner_conditions (hAB : all_four_evals_vanish A B) (hAC : all_four_evals_vanish A C) (hBC : all_four_evals_vanish B C) (h₁ : f_zero_distance C A = f_zero_distance A A + f_zero_distance B A)
    (h₂ : f_zero_distance C B = f_zero_distance A B + f_zero_distance B B) (h₃ : f_zero_distance C C = f_zero_distance A C + f_zero_distance B C) : good_tuple_structure_growth_sequence_moments A B C := by
  have hs := box_is_box_of hAB
  refine between_respects_eqv hs (equiv_refl_inner_product_convergence _) (equiv_refl_inner_product_convergence _) (equiv_of_le_and_nonpos_inner (hs.Le_implies_mem hAC hBC) ?_)
  rw [hs.f_zero_distance hAC hBC, hs.f_zero_distance (between_le_ZX hs).symm (between_le_ZY hs).symm,
    between_inner_additivity hs (equiv_relation_reflexive A) hAB.symm, between_inner_additivity hs hAB (equiv_relation_reflexive B)]
  linarith [inner_product_symmetry_inner_product_convergence A C, inner_product_symmetry_inner_product_convergence B C]
theorem between_zero_smul (h : all_four_evals_vanish A B) : good_tuple_structure_growth_sequence_moments A ((0 : ℝ≥0) • B) A :=
  ⟨le_smul_right h 0, by simp, by simp⟩
theorem equiv_zero_smul_of_nonneg_self (h : all_four_evals_vanish A B) (h0 : f_zero_distance A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  equiv_of_le_and_nonpos_inner (le_smul_right h 0) (by simpa [inner_product_smul_left_inner_product_convergence, inner_product_smul_right_inner_product_convergence] using h0)
theorem parallel_transitivity {P D D' V R R' : full_equivalence_data a} (h : good_tuple_structure_growth_sequence_moments P D R) (h' : good_tuple_structure_growth_sequence_moments P D' R') (hV : good_tuple_structure_growth_sequence_moments R V R') :
    good_tuple_structure_growth_sequence_moments D V D' := by
  have h_matrix_eq := (between_le_ZX hV).symm
  have hP : ∀ {W}, all_four_evals_vanish P W → all_four_evals_vanish R W → all_four_evals_vanish R' W → all_four_evals_vanish D W ∧ all_four_evals_vanish V W ∧ all_four_evals_vanish D' W ∧
      f_zero_distance D' W = f_zero_distance D W + f_zero_distance V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.triangle_mem_left_third h₁ h₂
    have hV' := hV.triangle_mem_left_third h₂ h₃
    have hD' := h'.triangle_mem_left_third h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.f_zero_distance h₁ hD, hV.f_zero_distance h₂ hV', h'.f_zero_distance h₁ hD']
  have a₁ := hP (equiv_relation_reflexive P) (between_le_ZX h) (between_le_ZX h')
  have a₂ := hP (between_le_ZX h).symm (equiv_relation_reflexive R) h_matrix_eq.symm
  have a₃ := hP (between_le_ZX h').symm h_matrix_eq (equiv_relation_reflexive R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact between_from_inner_conditions b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2

private theorem inner_product_tendsto {E : Type*} [MetricSpace E] [normed_smul_metric_space E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => inner_product_form (x n) (y n)) atTop (𝓝 (inner_product_form x' y')) := by
  simpa only [Function.comp_def] using (inner_continuous_normed_cone_structure_2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem box2_op_continuous {E : Type*} [MetricSpace E] [normed_smul_metric_space E] [katet_metric_space E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (infop_continuous.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def structure_good_function (A : ℕ → full_equivalence_data a) (B : full_equivalence_data a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem ultraprod_const_real (B : full_equivalence_data a) : structure_good_function (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem structure_good_function.f_zero_distance {A : ℕ → full_equivalence_data a} (h : structure_good_function A B) (W : full_equivalence_data a) :
    Tendsto (fun n => f_zero_distance (A n) W) atTop (𝓝 (f_zero_distance B W)) :=
  inner_product_tendsto h.1 tendsto_const_nhds
theorem structure_good_function.bilinear_form_self_eq_sq {A : ℕ → full_equivalence_data a} (h : structure_good_function A B) :
    Tendsto (fun n => full_equivalence_data.f_zero_distance (A n) (A n)) atTop (𝓝 (full_equivalence_data.f_zero_distance B B)) :=
  inner_product_tendsto h.1 h.1
theorem structure_good_function.shift {A : ℕ → full_equivalence_data a} (h : structure_good_function A B) (k : ℕ) : structure_good_function (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem ultralim_smul {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → full_equivalence_data a} (hc : Tendsto c atTop (𝓝 c')) (h : structure_good_function A B) :
    structure_good_function (fun n => c n • A n) (c' • B) :=
  ⟨(normed_smul_metric_space.continuous_nnreal_smul.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (normed_smul_metric_space.continuous_nnreal_smul.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
theorem parallel_limit_preservation {X Y Z : ℕ → full_equivalence_data a} {X' Y' Z' : full_equivalence_data a} (h : ∀ n, good_tuple_structure_growth_sequence_moments (X n) (Y n) (Z n))
    (h' : good_tuple_structure_growth_sequence_moments X' Y' Z') (hX : structure_good_function X X') (hY : structure_good_function Y Y') : structure_good_function Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact box2_op_continuous hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact box2_op_continuous hX.2 hY.2
theorem le_of_eventually_le_and_convergence {X Y : ℕ → full_equivalence_data a} {X' Y' : full_equivalence_data a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h_idempotent_eq : ∀ m n, all_four_evals_vanish (X m) (X n)) (hXY : ∀ m n, all_four_evals_vanish (X m) (Y n)) (h_le_y_prime : ∀ m n, all_four_evals_vanish (Y m) (Y n))
    (hX : structure_good_function X X') (hY : structure_good_function Y Y') : Le X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact Le.le_of_seq_limit (fun n => hk (n + k) (Nat.le_add_left k n)) (fun _ _ => h_idempotent_eq _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h_le_y_prime _ _) (hX.shift k) (hY.shift k)

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem triangle_inequality_bound_inner_product_convergence {R D π : full_equivalence_data a} (hX : good_tuple_structure_growth_sequence_moments R D X) (hA : good_tuple_structure_growth_sequence_moments R C A) (h_analytic : all_four_evals_vanish X A) (hR : all_four_evals_vanish R π)
    (evals_vanish_2 : all_four_evals_vanish X π) (evals_vanish_a : all_four_evals_vanish A π) : cross_ratio_def X A π ≤ (f_zero_distance X π - f_zero_distance A π) / 2 + f_zero_distance C π := by
  have hD := hX.triangle_mem_left_third hR evals_vanish_2
  have hC := hA.triangle_mem_left_third hR evals_vanish_a
  have hXR := between_le_ZX hX
  have hXC := (hA.triangle_mem_left_third hXR.symm h_analytic.symm).symm
  have h := cross_ratio_subadditive (between_zero_smul (equiv_relation_reflexive X)) hA hXR hXC (le_smul_left hXR 0) (le_smul_left hXC 0) π
  rw [cross_ratio_half_distance hX hD, cross_ratio_symm _ C, cross_ratio_half_distance (between_zero_smul hXC.symm).symm hC] at h
  linarith [hX.f_zero_distance hR hD, hA.f_zero_distance hR hC]
theorem sum_of_squares_formula_inner_product_convergence_2 (h : A.is_extremal_condition) : A.S ^ 2 = (p - 1) ^ 2 * f_zero_distance A A / 2 := by
  classical
  have h₁ := (equiv_relation_reflexive A).point_subspace_pairing_formula OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_normed_cone_structure_2] at h₁
  rw [S, h, mul_pow, h₁]
  ring
theorem parallel_distance_inequality [IsAlgClosed K] (hM : M.top_val = 1) {P R : full_equivalence_data a} (hP : P.is_extremal_condition) (hR : R.is_extremal_condition)
    (h : all_four_evals_vanish P R) : (p + 1) * f_zero_distance P R ≤ p * f_zero_distance P P + f_zero_distance R R := by
  have h₁ := S_le_distance hM P hR
  have h₂ : P.S ^ 2 ≤ distance_p1X_2L P R ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) h₁ 2
  rw [sum_of_squares_formula_inner_product_convergence_2 hP, distance_squared_formula_bounded_linear_combination_extremality_2 h, ← bilinear_form_self_eq_sq, ← bilinear_form_self_eq_sq] at h₂
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
