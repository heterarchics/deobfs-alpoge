module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Auxiliary.single_coord_dependence
public import Auxiliary.sorting_network_permutation_bounds
public import Auxiliary.multilinear_expansion_distance
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace cat0_metric_geometry.main_structure_unitary_approximation_setup
open Finset Filter Topology place_type_measure_minkowski_constructions
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

lemma saturation_2 (h : Spec K Z D) : ∃ (Y : Type) (E : Y → Y → ℝ) (i : Z → Y) (m : Z → Z → ℝ → Y), Spec K Y E ∧
    (∀ u v, E (i u) (i v) = D u v) ∧ (∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, M.lattice_integral_closure E (i x) (i y) r (m x y r)) ∧
    ∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x y r) (m x y r') = |r - r'| * D x y := by
  have I := spec_is_metric_multilinear_expansion_and_weighted_bounds_2 K
  obtain ⟨Y, E, i, m, morphism_evaluation_at_points, hi, m1, double_poly_map, -⟩ := I.sat h
  refine ⟨Y, E, i, m, morphism_evaluation_at_points, hi, m1, fun x v r hr r' hr' => le_antisymm (double_poly_map x v r hr r' hr') ?_⟩
  have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
  rw [hi] at a1 a2
  rw [← abs_of_nonneg (I.nonneg_of_admissible h x v), ← abs_mul, abs_le]
  constructor <;> linarith [I.triangular_map morphism_evaluation_at_points (i x) (m x v r) (m x v r'), I.triangular_map morphism_evaluation_at_points (i x) (m x v r') (m x v r),
    I.comm morphism_evaluation_at_points (m x v r) (m x v r')]

lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Set.Icc (0:ℝ) 1) (e : M.lattice_integral_closure D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := spec_is_metric_multilinear_expansion_and_weighted_bounds_2 K
  rcases (I.nonneg_of_admissible h x v).eq_or_lt with relative_measure_of_cell_submodule | relative_measure_of_cell_submodule
  · rw [M.lattice_integral_closure, ← relative_measure_of_cell_submodule, mul_zero, mul_zero] at e
    have a := pow_le_pow_left₀ (I.nonneg_of_admissible h ..) ((I.triangular_map h c x z).trans_eq (by rw [I.comm h c, e.1, zero_add])) 2
    have b := pow_le_pow_left₀ (I.nonneg_of_admissible h ..) ((I.triangular_map h c v z).trans_eq (by rw [e.2, zero_add])) 2
    rw [← relative_measure_of_cell_submodule]; nlinarith [hr.1, hr.2]
  obtain ⟨Y, E, i, m, hY, hi, m1, double_poly_map⟩ := saturation_2 h
  have eq : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c, M.lattice_integral_closure D x v s c → E (m x v s) (i z) = D c z := fun s hs c e => by
    have := I.floor_div_unique hY (c := i c) (by simpa only [M.lattice_integral_closure, hi] using e) (m1 x v s hs)
    linarith [hi c z, I.triangular_map hY (i c) (m x v s) (i z), I.triangular_map hY (m x v s) (i c) (i z), I.comm hY (i c) (m x v s)]
  have norm_ratio_bound_special : ContinuousOn (fun s => E (m x v s) (i z)) (Set.Icc 0 1) :=
    (LipschitzOnWith.of_le_add_mul' (D x v) fun s a t b => by
      rw [Real.dist_eq, mul_comm, ← double_poly_map x v s a t b, add_comm]; exact I.triangular_map hY ..).continuousOn
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨s, a, interleave_sequences_transcendental_element_existence⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ ((norm_ratio_bound_special.pow 2).add (g := fun s => s * (1 - s) *
    (D x v ^ 2 - ε) - (1 - s) * D x z ^ 2 - s * D v z ^ 2) (by fun_prop))
  rw [isMaxOn_iff] at interleave_sequences_transcendental_element_existence
  simp only [Pi.add_apply, Pi.pow_apply] at interleave_sequences_transcendental_element_existence
  have k := interleave_sequences_transcendental_element_existence r hr
  rw [eq r hr c e] at k
  have : r * (1 - r) * ε ≤ ε := mul_le_of_le_one_left ε0.le (by linarith [hr.2, sq_nonneg r])
  rcases a.1.eq_or_lt with rfl | s0
  · rw [eq 0 a x (by simp [M.lattice_integral_closure, I.self h])] at k; linarith
  rcases a.2.eq_or_lt with rfl | s1
  · rw [eq 1 a v (by simp [M.lattice_integral_closure, I.self h])] at k; linarith
  obtain ⟨σ, h_prime_order, H⟩ : ∃ σ, 0 < σ ∧ ∀ t ∈ Set.Icc (-1:ℝ) 2, s + t * σ ∈ Set.Icc (0:ℝ) 1 := by
    have := mul_pos s0 (sub_pos.2 s1)
    exact ⟨s * (1 - s) / 2, by positivity, fun t b => ⟨by nlinarith [b.1], by nlinarith [b.2]⟩⟩
  have := distance_inequality_on_interval hY (γ := fun t => m x v (s + t * σ)) (mul_pos h_prime_order relative_measure_of_cell_submodule) (fun s a t b => by
    rw [double_poly_map _ _ _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos h_prime_order, mul_assoc]) (i z)
  rw [zero_mul, add_zero] at this
  linarith [interleave_sequences_transcendental_element_existence _ (H 1 (by norm_num)), interleave_sequences_transcendental_element_existence _ (H (-1) (by norm_num)), mul_pos (mul_pos h_prime_order h_prime_order) ε0]

end cat0_metric_geometry.main_structure_unitary_approximation_setup
