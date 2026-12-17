module

public import Proofs.empty_module_placeholder_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

class normed_lattice_class (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  inner_product_form : X → X → ℝ
  dist_symm_normed_cone_structure : ∀ x y, inner_product_form x y = inner_product_form y x
  rep_distance_squared : ∀ x y, dist x y ^ 2 = inner_product_form x x + inner_product_form y y - 2 * inner_product_form x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  smul_distance_invariant : ∀ (t : ℝ≥0) x y, inner_product_form (t • x) y = t * inner_product_form x y
  subadditivity : ∀ z x y, inner_product_form z x + inner_product_form z y ≤ inner_product_form z (box x y)
  add2_comm : ∀ x y, box x y = box y x
  infop_zero_right : ∀ x, box x 0 = x
  smul_sup_x : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  self_addition_eq_double : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  box_inner_product : ∀ x y, inner_product_form (box x y) (box x y) = inner_product_form x x + inner_product_form y y + 2 * inner_product_form x y
  dist_box_le_dist : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export normed_lattice_class (inner_product_form)
infixl:65 " ⊞ " => normed_lattice_class.box

noncomputable abbrev norm_from_origin {X : Type*} [normed_lattice_class X] (x : X) : ℝ := dist x 0

section main_structural_properties
variable {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
theorem inner_form_symmetry (x y : Y) : normed_smul_metric_space.inner_product_form x y = normed_smul_metric_space.inner_product_form y x := normed_smul_metric_space.dist_symm_normed_cone_structure x y
theorem polarization_identity_measure_minkowski_constructions (x y : Y) : dist x y ^ 2 = normed_smul_metric_space.inner_product_form x x + normed_smul_metric_space.inner_product_form y y - 2 * normed_smul_metric_space.inner_product_form x y := by
  rw [normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, normed_smul_metric_space.dist_sq_formula_geodesic_square_embedding]
theorem inner_form_smul_linearity (t : ℝ≥0) (x y : Y) : normed_smul_metric_space.inner_product_form (t • x) y = t * normed_smul_metric_space.inner_product_form x y := normed_smul_metric_space.bregman_smul_left t x y
theorem box_symmetry_measure_minkowski_constructions_2 (x y : Y) : normed_smul_metric_space.box x y = normed_smul_metric_space.box y x := normed_smul_metric_space.add2_comm x y
theorem box_zero_right (x : Y) : normed_smul_metric_space.box x 0 = x := normed_smul_metric_space.infop_zero_right x
theorem box_smul_distrib (t : ℝ≥0) (x y : Y) : t • normed_smul_metric_space.box x y = normed_smul_metric_space.box (t • x) (t • y) :=
  normed_smul_metric_space.smul_sup_x t x y
theorem box_smul_same_add (s t : ℝ≥0) (x : Y) : normed_smul_metric_space.box (s • x) (t • x) = (s + t) • x :=
  normed_smul_metric_space.midpoint_smul_add s t x
theorem inner_box_expand_measure_minkowski_constructions_2 (x y : Y) : normed_smul_metric_space.inner_product_form (normed_smul_metric_space.box x y) (normed_smul_metric_space.box x y) =
    normed_smul_metric_space.inner_product_form x x + normed_smul_metric_space.inner_product_form y y + 2 * normed_smul_metric_space.inner_product_form x y := by
  rw [normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, normed_smul_metric_space.norm_add_sq_x]
theorem dist_box_right_le (x y y' : Y) : dist (normed_smul_metric_space.box x y) (normed_smul_metric_space.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using normed_smul_metric_space.shift_isometry x y x y'
end main_structural_properties

@[reducible] noncomputable def normed_lattice_class.subtype_boxed_semimodule {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, normed_smul_metric_space.box x y ∈ S) :
    normed_lattice_class S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨normed_smul_metric_space.box x.1 y.1, hb _ x.2 _ y.2⟩
  inner_product_form x y := normed_smul_metric_space.inner_product_form x.1 y.1
  dist_symm_normed_cone_structure x y := inner_form_symmetry x.1 y.1
  rep_distance_squared x y := polarization_identity_measure_minkowski_constructions x.1 y.1
  zero_smul' x := Subtype.ext (normed_smul_metric_space.zero_smul' x.1)
  smul_distance_invariant t x y := inner_form_smul_linearity t x.1 y.1
  subadditivity z x y := normed_smul_metric_space.inner_add_le_right z.1 x.1 y.1
  add2_comm x y := Subtype.ext (box_symmetry_measure_minkowski_constructions_2 x.1 y.1)
  infop_zero_right x := Subtype.ext (box_zero_right x.1)
  smul_sup_x t x y := Subtype.ext (box_smul_distrib t x.1 y.1)
  self_addition_eq_double s t x := Subtype.ext (box_smul_same_add s t x.1)
  box_inner_product x y := inner_box_expand_measure_minkowski_constructions_2 x.1 y.1
  dist_box_le_dist x y y' := dist_box_right_le x.1 y.1 y'.1

namespace normed_lattice_class
variable {X : Type*} [normed_lattice_class X]
@[simp] theorem inner_zero_left_inner_product_identities_2_2 (x : X) : inner_product_form 0 x = 0 := by
  rw [← zero_smul' x, smul_distance_invariant, NNReal.coe_zero, zero_mul]
@[simp] theorem inner_zero_right_inner_product_identities_2_2 (x : X) : inner_product_form x 0 = 0 := by rw [dist_symm_normed_cone_structure, inner_zero_left_inner_product_identities_2_2]
theorem rep_norm_squared (x : X) : norm_from_origin x ^ 2 = inner_product_form x x := by
  rw [rep_distance_squared, inner_zero_right_inner_product_identities_2_2, inner_zero_right_inner_product_identities_2_2, mul_zero, add_zero, sub_zero]
@[simp] theorem smul_zero_inner_product_identities_2_2 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem inner_smul_right_inner_product_identities_2_2 (t : ℝ≥0) (x y : X) : inner_product_form x (t • y) = t * inner_product_form x y := by rw [dist_symm_normed_cone_structure, smul_distance_invariant, dist_symm_normed_cone_structure]
theorem up_n_eq_low_iff (x y : X) : inner_product_form x y = (norm_from_origin x ^ 2 + norm_from_origin y ^ 2 - dist x y ^ 2) / 2 := by
  rw [rep_norm_squared, rep_norm_squared, rep_distance_squared]
  ring
theorem inner_le_norm_mul_norm_normed_cone_structure_2 (x y : X) : |inner_product_form x y| ≤ norm_from_origin x * norm_from_origin y := by
  have h₁ : dist x y ≤ norm_from_origin x + norm_from_origin y := dist_triangle_right x y 0
  have h₂ : |norm_from_origin x - norm_from_origin y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [up_n_eq_low_iff, abs_le]
  constructor <;> linarith
theorem dist_smul_eq_smul_dist_normed_cone_structure (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, rep_distance_squared, rep_distance_squared]
  simp only [smul_distance_invariant, inner_smul_right_inner_product_identities_2_2]
  ring
theorem norm_smul_normed_cone_structure (t : ℝ≥0) (x : X) : norm_from_origin (t • x) = t * norm_from_origin x := by
  rw [norm_from_origin, norm_from_origin, ← dist_smul_eq_smul_dist_normed_cone_structure, smul_zero_inner_product_identities_2_2]
theorem dist_smul_same_inner_product_identities_2_2 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * norm_from_origin x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, rep_distance_squared, rep_norm_squared]
  simp only [smul_distance_invariant, inner_smul_right_inner_product_identities_2_2]
  ring
theorem bilinear_form_lipschitz_in_second_arg (x y y' : X) : inner_product_form x y - inner_product_form x y' ≤ norm_from_origin x * dist y y' := by
  have tail_span : ∀ t : ℝ≥0, t * (2 * (inner_product_form x y - inner_product_form x y' - norm_from_origin x * dist y y')) ≤
      inner_product_form y y + 2 * norm_from_origin y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * norm_from_origin x + norm_from_origin y := norm_smul_normed_cone_structure t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ inner_product_form y' y' := rep_norm_squared y' ▸ sq_nonneg _
    rw [add_sq, rep_distance_squared (t • x) y, rep_distance_squared (t • x) y', smul_distance_invariant t x y, smul_distance_invariant t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (inner_product_form x y - inner_product_form x y' - norm_from_origin x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((inner_product_form y y + 2 * norm_from_origin y * dist y y' + dist y y' ^ 2) / (2 * (inner_product_form x y - inner_product_form x y' - norm_from_origin x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (tail_span t) (not_le.2 ht)
theorem bilinear_form_triangle_ineq_inner_product_identities_2 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (x' ⊞ y) _).trans (add_le_add ?_ (dist_box_le_dist x' y y'))
  rw [add2_comm x y, add2_comm x' y]
  exact dist_box_le_dist y x x'
theorem bilinear_form_dist_bound_inner_product_identities_2 (x y : X) : dist x (x ⊞ y) ≤ norm_from_origin y := by
  simpa only [infop_zero_right, dist_comm (0 : X) y] using dist_box_le_dist x 0 y
theorem count_ones (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := subadditivity z x y
  simp only [rep_distance_squared, smul_distance_invariant, inner_smul_right_inner_product_identities_2_2, box_inner_product]
  push_cast
  linarith
theorem inner_continuous_normed_cone_structure_2 : Continuous fun p : X × X => inner_product_form p.1 p.2 := by
  simp only [up_n_eq_low_iff]
  fun_prop
theorem infop_continuous : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => bilinear_form_triangle_ineq_inner_product_identities_2 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem scalar_mult_continuous : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [dist_smul_eq_smul_dist_normed_cone_structure, dist_smul_same_inner_product_identities_2_2]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm_from_origin p.2).tendsto' p 0 (by simp)
end normed_lattice_class

structure bilinear_embedding_structure (X : Type*) [normed_lattice_class X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  construction_additive : ∀ a b, comb (a + b) = comb a ⊞ comb b
  construction_scalar_mul : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  weighted_sum_bilinear_form : ∀ a b, inner_product_form (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace bilinear_embedding_structure
variable {X : Type*} [normed_lattice_class X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : bilinear_embedding_structure X ι Γ)
theorem comb_zero_eq_zero : c.comb 0 = 0 := by
  rw [← normed_lattice_class.zero_smul' (c.comb 0), ← c.construction_scalar_mul, smul_zero]
theorem comb_dist_squared_gram (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [normed_lattice_class.rep_distance_squared, two_mul]
  nth_rw 2 [normed_lattice_class.dist_symm_normed_cone_structure (c.comb a) (c.comb b)]
  simp only [c.weighted_sum_bilinear_form, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem comb_continuous : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.comb_dist_squared_gram, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem comb_bilinear_expand {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    inner_product_form (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * inner_product_form (c.comb (e k)) (c.comb a) := by
  simp only [c.weighted_sum_bilinear_form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem comb_factorization_exists {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : bilinear_embedding_structure X κ fun k l => inner_product_form (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.construction_additive, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.construction_scalar_mul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.comb_bilinear_expand]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [normed_lattice_class.dist_symm_normed_cone_structure, c.comb_bilinear_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [normed_lattice_class.dist_symm_normed_cone_structure]
    ring
  · simp [Pi.single_apply]
end bilinear_embedding_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
