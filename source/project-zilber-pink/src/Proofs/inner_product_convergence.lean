module

public import Proofs.cross_ratio_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
variable {A B C W X Y Z : full_equivalence_data a}
theorem inner_product_symmetry_inner_product_convergence (A B : full_equivalence_data a) : f_zero_distance A B = f_zero_distance B A := hermitian_trace_form_symmetric _ _
theorem tendsto_inner_diag (A : full_equivalence_data a) : f_zero_distance A A = p_adic_norm_formula (A.f 0) ^ 2 := norm_sq_eq_sq_norm _
theorem inner_product_nonnegativity_inner_product_convergence (A : full_equivalence_data a) : 0 ≤ f_zero_distance A A := by rw [tendsto_inner_diag]; positivity
theorem inner_smul_left_inner_product_convergence (c : ℝ≥0) (A B : full_equivalence_data a) : f_zero_distance (c • A) B = c * f_zero_distance A B :=
  inner_smul_left_nnreal c _ _
theorem inner_smul_right_inner_product_convergence (c : ℝ≥0) (A B : full_equivalence_data a) : f_zero_distance A (c • B) = c * f_zero_distance A B :=
  inner_smul_right_normed_cone_structure c _ _
theorem inner_eqv_invariant {A' B' : full_equivalence_data a} (h : Eqv A A') (h' : Eqv B B') : f_zero_distance A B = f_zero_distance A' B' := by
  rw [f_zero_distance, f_zero_distance, h.1, h'.1]
theorem eqv_is_reflexive (A : full_equivalence_data a) : Eqv A A := ⟨rfl, rfl⟩
theorem equiv_symm_inner_product_convergence (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem equiv_trans_inner_product_convergence (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem equivariant_smul_preserves_equivariance (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem between_unique_eqv {Z' : full_equivalence_data a} (h : structured_height_bound X Y Z) (h' : structured_height_bound X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem le_smul_left (h : all_four_evals_vanish A B) (c : ℝ≥0) : all_four_evals_vanish (c • A) B := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using h.smul c 1
theorem collinear_smul_right (h : all_four_evals_vanish A B) (c : ℝ≥0) : all_four_evals_vanish A (c • B) := by
  simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using h.smul 1 c
theorem inner_decomposition (h : structured_height_bound X Y Z) (hX : all_four_evals_vanish X W) (hY : all_four_evals_vanish Y W) :
    f_zero_distance W Z = f_zero_distance W X + f_zero_distance W Y := by
  rw [inner_product_symmetry_inner_product_convergence W Z, h.f_zero_distance hX hY, inner_product_symmetry_inner_product_convergence X, inner_product_symmetry_inner_product_convergence Y]
theorem implies_left (h : structured_height_bound X Y Z) : all_four_evals_vanish Z X := (Le.sub_right_in ⟨Y, h⟩).symm
theorem implies_right (h : structured_height_bound X Y Z) : all_four_evals_vanish Z Y := implies_left h.symm
theorem dist_sq_law_of_cosines_inner_product_convergence_3 (A B : full_equivalence_data a) :
    dist (A.f 0) (B.f 0) ^ 2 = f_zero_distance A A + f_zero_distance B B - 2 * f_zero_distance A B := by
  rw [dist_sq_expansion_normed_cone_structure, tendsto_inner_diag, tendsto_inner_diag]
theorem dist_preserved_under (h : all_four_evals_vanish A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, A.H_phi_equals_f0 (basis_vector_is_finite_support 0), B.H_phi_equals_f0 (basis_vector_is_finite_support 0),
      h.h_h_inner_product (basis_vector_is_finite_support 0)])
theorem eqv_from_nonneg_inner_bound (h : all_four_evals_vanish A B) (h0 : f_zero_distance A A + f_zero_distance B B - 2 * f_zero_distance A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (dist_sq_law_of_cosines_inner_product_convergence_3 A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [dist_preserved_under h, e, dist_self])⟩
theorem respects_eqv {X' Y' Z' : full_equivalence_data a} (h : structured_height_bound X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (one_point_weighted_sum_probabilistic_independence_bounds : Eqv Z Z') : structured_height_bound X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← one_point_weighted_sum_probabilistic_independence_bounds.1, ← hX.1, ← hY.1]; exact h.2.1,
    by rw [← one_point_weighted_sum_probabilistic_independence_bounds.2, ← hX.2, ← hY.2]; exact h.2.2⟩
theorem triangle_eq_of_inner_sums (hAB : all_four_evals_vanish A B) (hAC : all_four_evals_vanish A C) (hBC : all_four_evals_vanish B C)
    (h₁ : f_zero_distance C A = f_zero_distance A A + f_zero_distance B A) (h₂ : f_zero_distance C B = f_zero_distance A B + f_zero_distance B B)
    (h₃ : f_zero_distance C C = f_zero_distance A C + f_zero_distance B C) : structured_height_bound A B C := by
  have s := box_is_box_of hAB
  have e := eqv_from_nonneg_inner_bound (s.sub_right_in hAC hBC).symm (by
    linarith [inner_decomposition s hAC hBC, s.f_zero_distance A.reflexive_bounded_linear_combination_extremality hAB.symm, s.f_zero_distance hAB B.reflexive_bounded_linear_combination_extremality,
      inner_decomposition s (implies_left s).symm (implies_right s).symm, inner_product_symmetry_inner_product_convergence A C,
      inner_product_symmetry_inner_product_convergence B C])
  exact ⟨hAB, e.1, e.2⟩
theorem between_zero_smul (h : all_four_evals_vanish A B) : structured_height_bound A ((0 : ℝ≥0) • B) A :=
  ⟨collinear_smul_right h 0, by simp, by simp⟩
theorem equiv_zero_smul_of_nonneg_self (h : all_four_evals_vanish A B) (h0 : f_zero_distance A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  eqv_from_nonneg_inner_bound (collinear_smul_right h 0) (by simpa [inner_smul_left_inner_product_convergence, inner_smul_right_inner_product_convergence] using h0)
theorem triangle_transitivity {P D D' V R R' : full_equivalence_data a} (h : structured_height_bound P D R) (h' : structured_height_bound P D' R')
    (hV : structured_height_bound R V R') : structured_height_bound D V D' := by
  have prime_lift := (hV.sub_left_in (implies_left h) (implies_left h')).symm
  have h_ideal_restrict_eq := h.sub_left_in prime_lift hV.1
  have h_eq_11 := (h'.sub_left_in h.1 (h.sub_left_in (implies_left h').symm
    (implies_left hV).symm).symm).symm
  have triangle_mem_symm := (h'.sub_left_in prime_lift (implies_right hV)).symm
  have lin : ∀ U, all_four_evals_vanish P U → all_four_evals_vanish D U → all_four_evals_vanish V U → all_four_evals_vanish D' U →
      f_zero_distance D' U = f_zero_distance D U + f_zero_distance V U := fun U hP hD hV' hD' => by
    have hR := h.sub_right_in hP hD
    linarith [hV.f_zero_distance hR hV', h.f_zero_distance hP hD, h'.f_zero_distance hP hD']
  exact triangle_eq_of_inner_sums h_ideal_restrict_eq h_eq_11 triangle_mem_symm (lin D h.1 D.reflexive_bounded_linear_combination_extremality h_ideal_restrict_eq.symm h_eq_11.symm)
    (lin V prime_lift h_ideal_restrict_eq V.reflexive_bounded_linear_combination_extremality triangle_mem_symm.symm)
    (lin D' h'.1 h_eq_11 triangle_mem_symm D'.reflexive_bounded_linear_combination_extremality)
private theorem binary_op_continuous {E : Type*} [MetricSpace E] [normed_smul_metric_space E] [katet_metric_space E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => fin_sum_inclusion (x n) (y n)) atTop (𝓝 (fin_sum_inclusion x' y')) := by
  simpa only [Function.comp_def] using (continuous_inner_product_identities_2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem op_box_continuous {E : Type*} [MetricSpace E] [normed_smul_metric_space E] [katet_metric_space E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using
    (normed_smul_metric_space.op_continuous.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def structure_good_function (A : ℕ → full_equivalence_data a) (B : full_equivalence_data a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem constant_seq_converges (B : full_equivalence_data a) : structure_good_function (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem structure_good_function.f_zero_distance {A : ℕ → full_equivalence_data a} (h : structure_good_function A B) (W : full_equivalence_data a) :
    Tendsto (fun n => f_zero_distance (A n) W) atTop (𝓝 (f_zero_distance B W)) := binary_op_continuous h.1 tendsto_const_nhds
theorem structure_good_function.tendsto_inner_diag {A : ℕ → full_equivalence_data a} (h : structure_good_function A B) :
    Tendsto (fun n => full_equivalence_data.f_zero_distance (A n) (A n)) atTop (𝓝 (full_equivalence_data.f_zero_distance B B)) := binary_op_continuous h.1 h.1
theorem structure_good_function.shift {A : ℕ → full_equivalence_data a} (h : structure_good_function A B) (k : ℕ) : structure_good_function (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem lim_smul {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → full_equivalence_data a} (hc : Tendsto c atTop (𝓝 c'))
    (h : structure_good_function A B) : structure_good_function (fun n => c n • A n) (c' • B) :=
  ⟨(normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.tendsto _).comp (hc.prodMk_nhds h.1),
    (normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.tendsto _).comp (hc.prodMk_nhds h.2)⟩
theorem triangle_limit {X Y Z : ℕ → full_equivalence_data a} {X' Y' Z' : full_equivalence_data a} (h : ∀ n, structured_height_bound (X n) (Y n) (Z n))
    (h' : structured_height_bound X' Y' Z') (hX : structure_good_function X X') (hY : structure_good_function Y Y') : structure_good_function Z Z' := by
  rw [structure_good_function, h'.2.1, h'.2.2]
  exact ⟨(op_box_continuous hX.1 hY.1).congr fun n => (h n).2.1.symm,
    (op_box_continuous hX.2 hY.2).congr fun n => (h n).2.2.symm⟩
theorem le_of_tendsto_val {X Y : ℕ → full_equivalence_data a} {X' Y' : full_equivalence_data a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h_idempotent_eq : ∀ m n, all_four_evals_vanish (X m) (X n)) (hXY : ∀ m n, all_four_evals_vanish (X m) (Y n))
    (h_le_y_prime : ∀ m n, all_four_evals_vanish (Y m) (Y n)) (hX : structure_good_function X X') (hY : structure_good_function Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.approx_limit_filtration_pair_tov_chain_3 (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => h_idempotent_eq _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h_le_y_prime _ _) (hX.shift N) (hY.shift N)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem angle_bound_inequality {R D π : full_equivalence_data a} (hX : structured_height_bound R D X) (hA : structured_height_bound R C A) (h_analytic_2 : all_four_evals_vanish X A)
    (hR : all_four_evals_vanish R π) (evals_vanish_2 : all_four_evals_vanish X π) (evals_vanish_a : all_four_evals_vanish A π) :
    cross_ratio_def X A π ≤ (f_zero_distance X π - f_zero_distance A π) / 2 + f_zero_distance C π := by
  have hRA := (implies_left hA).symm
  have hDA := hX.sub_left_in hRA h_analytic_2
  have h_val_bound_4 := hX.sub_left_in hR evals_vanish_2; have c_choice := hA.sub_left_in hR evals_vanish_a
  have sub := subadditivity_bounded_linear_combination_extremality hX (between_zero_smul hDA.symm) hRA (collinear_smul_right hX.1 0) hDA
    (collinear_smul_right D.reflexive_bounded_linear_combination_extremality 0) π
  rw [symmetry_bounded_linear_combination_extremality R A, special_value_bounded_linear_combination_extremality hA c_choice, special_value_bounded_linear_combination_extremality (between_zero_smul D.reflexive_bounded_linear_combination_extremality).symm h_val_bound_4] at sub
  linarith [hX.f_zero_distance hR h_val_bound_4, hA.f_zero_distance hR c_choice]
theorem sum_of_squares_formula_inner_product_convergence_3 (h : A.is_extremal_condition) : A.S ^ 2 = (p - 1) ^ 2 * f_zero_distance A A / 2 := by
  classical
  have e := A.reflexive_bounded_linear_combination_extremality.equivalent_pair_inner_product_formula OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, norm_sq_eq_sq_norm] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
theorem inner_product_inequality_alg_closed [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {P R : full_equivalence_data a} (hP : P.is_extremal_condition)
    (hR : R.is_extremal_condition) (h : all_four_evals_vanish P R) : (p + 1) * f_zero_distance P R ≤ p * f_zero_distance P P + f_zero_distance R R := by
  have le : P.S ^ 2 ≤ val_power_bound P R ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (size_le_distance_to_special hM P hR) 2
  rw [sum_of_squares_formula_inner_product_convergence_3 hP, distance_squared_formula_bounded_linear_combination_extremality_3 h, ← tendsto_inner_diag, ← tendsto_inner_diag] at le
  linear_combination (1 / 2 : ℝ) * le
end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
