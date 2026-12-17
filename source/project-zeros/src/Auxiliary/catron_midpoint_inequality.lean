module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Auxiliary.single_coord_measurability
public import Auxiliary.permutation_centralizer_bounds
public import Auxiliary.multilinear_expansion_bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace cat0_metric_geometry.injective_bool_fin_structure
open Finset Filter Topology place_type_measure_minkowski_constructions
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

lemma base_sum_embedding (h : Spec K Z D) : ∃ (Y : Type) (E : Y → Y → ℝ) (i : Z → Y) (m : Z → Z → ℝ → Y),
    Spec K Y E ∧ (∀ u v, E (i u) (i v) = D u v) ∧
    (∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, M.lattice_integral_closure E (i x) (i y) r (m x y r)) ∧
    ∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1,
      E (m x y r) (m x y r') = |r - r'| * D x y := by
  have I := spec_is_metric_multilinear_expansion_and_weighted_bounds_3 K
  obtain ⟨Y, E, i, m, hY, hi, m1, double_poly_map, -⟩ := I.sat h
  refine ⟨Y, E, i, m, hY, hi, m1, fun x y r hr r' hr' => (double_poly_map x y r hr r' hr').antisymm ?_⟩
  wlog h_r_le_r_prime : r ≤ r' generalizing r r'
  · rw [I.comm hY, abs_sub_comm]; exact this r' hr' r hr (not_le.1 h_r_le_r_prime).le
  have t1 := I.partial_unit_update hY (i x) (m x y r) (i y)
  have t2 := I.partial_unit_update hY (m x y r) (m x y r') (i y)
  rw [(m1 x y r hr).1, hi] at t1; rw [(m1 x y r' hr').2, hi] at t2
  rw [abs_of_nonpos (by linarith)]; linarith

lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Set.Icc (0:ℝ) 1) (e : M.lattice_integral_closure D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := spec_is_metric_multilinear_expansion_and_weighted_bounds_3 K
  have c0 := I.metric_nonnegativity h c z
  have r1 : 0 ≤ 1 - r := by linarith [hr.2]
  rcases (I.metric_nonnegativity h x v).eq_or_lt with h_zero_smul | h_zero_smul
  · have a := I.partial_unit_update h c x z; have b := I.partial_unit_update h c v z
    rw [I.comm h c x, e.1, ← h_zero_smul] at a; rw [e.2, ← h_zero_smul] at b; rw [← h_zero_smul]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 (by linarith : D c z ≤ D x z) 2) r1,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 (by linarith : D c z ≤ D v z) 2) hr.1]
  obtain ⟨Y, E, i, m, hY, hi, m1, double_poly_map⟩ := base_sum_embedding h
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ s, f s = E (m x v s) (i z) := ⟨_, fun _ => rfl⟩
  have hc : D c z ≤ f r := by
    have e' : M.lattice_integral_closure E (i x) (i v) r (i c) := by simpa [M.lattice_integral_closure, hi] using e
    rw [hf, ← hi]
    linarith [I.unique_c hY e' (m1 x v r hr), I.partial_unit_update hY (i c) (m x v r) (i z)]
  have pair_zero_eq_encode_decode_state : f 0 ≤ D x z := by
    rw [hf, ← hi]
    linarith [I.partial_unit_update hY (m x v 0) (i x) (i z), I.comm hY (m x v 0) (i x),
      (m1 x v 0 (Set.left_mem_Icc.2 zero_le_one)).1]
  have f1 : f 1 ≤ D v z := by
    rw [hf, ← hi]
    linarith [I.partial_unit_update hY (m x v 1) (i v) (i z), (m1 x v 1 (Set.right_mem_Icc.2 zero_le_one)).2]
  have fn : ∀ s, 0 ≤ f s := fun s => hf s ▸ I.metric_nonnegativity hY _ _
  have lattice_relation_polynomial_family : ContinuousOn f (Set.Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨D x v, h_zero_smul.le⟩) fun a ha b hb => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]; change |f a - f b| ≤ D x v * |a - b|
    have := double_poly_map x v a ha b hb
    rw [hf, hf, abs_sub_le_iff]; constructor <;> linarith [I.partial_unit_update hY (m x v a) (m x v b) (i z),
      I.partial_unit_update hY (m x v b) (m x v a) (i z), I.comm hY (m x v a) (m x v b)]
  have loc : ∀ s δ, 0 < δ → 0 ≤ s - δ → s + 2 * δ ≤ 1 →
      2 * f s ^ 2 + 2 * (δ * D x v) ^ 2 ≤ f (s + δ) ^ 2 + f (s - δ) ^ 2 := by
    intro s δ δ0 h1 h2
    have := geodesic_midpoint_inequality hY (γ := fun t => m x v (s + t * δ)) (mul_pos δ0 h_zero_smul) (fun a ha b hb => by
      rw [double_poly_map x v _ ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩ _
        ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩,
        show s + a * δ - (s + b * δ) = (a - b) * δ by ring, abs_mul, abs_of_pos δ0]; ring) (i z)
    simpa only [zero_mul, add_zero, one_mul, neg_mul, ← sub_eq_add_neg, ← hf] using this
  have A : f r ^ 2 - r ^ 2 * D x v ^ 2 - (1 - r) * f 0 ^ 2 - r * (f 1 ^ 2 - D x v ^ 2) ≤ 0 :=
    le_of_forall_pos_le_add fun ε ε0 => by
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
      (f := fun s => f s ^ 2 - s ^ 2 * D x v ^ 2 - (1 - s) * f 0 ^ 2
        - s * (f 1 ^ 2 - D x v ^ 2) + ε * (s ^ 2 - s)) (by fun_prop)
    have hr' := isMaxOn_iff.1 hmax r hr
    have q := mul_nonneg ε0.le (sq_nonneg (r - 1 / 2))
    rcases ht.1.eq_or_lt with rfl | h0; · linarith
    rcases ht.2.eq_or_lt with rfl | h1; · linarith
    obtain ⟨δ, δ0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ t ∧ δ ≤ (1 - t) / 2 :=
      ⟨_, lt_min h0 (by linarith), min_le_left _ _, min_le_right _ _⟩
    linarith [loc t δ δ0 (by linarith) (by linarith), mul_pos ε0 (pow_pos δ0 2),
      isMaxOn_iff.1 hmax (t + δ) ⟨by linarith, by linarith⟩,
      isMaxOn_iff.1 hmax (t - δ) ⟨by linarith, by linarith⟩]
  linarith [pow_le_pow_left₀ c0 hc 2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fn 0) pair_zero_eq_encode_decode_state 2) r1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fn 1) f1 2) hr.1]

end cat0_metric_geometry.injective_bool_fin_structure
