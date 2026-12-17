module

public import Proofs.empty_module_placeholder_3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

class normed_lattice_class (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  fin_sum_inclusion : X → X → ℝ
  hermitian_trace_form_symmetric : ∀ x y, fin_sum_inclusion x y = fin_sum_inclusion y x
  integral_distance_squared_formula : ∀ x y, dist x y ^ 2 = fin_sum_inclusion x x + fin_sum_inclusion y y - 2 * fin_sum_inclusion x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  bracket_group_invariant : ∀ (t : ℝ≥0) x y, fin_sum_inclusion (t • x) y = t * fin_sum_inclusion x y
  subadditivity : ∀ z x y, fin_sum_inclusion z x + fin_sum_inclusion z y ≤ fin_sum_inclusion z (box x y)
  op_commutativity : ∀ x y, box x y = box y x
  op_zero_right : ∀ x, box x 0 = x
  box_equivariant : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  self_addition_eq_double : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  box_inner_product : ∀ x y, fin_sum_inclusion (box x y) (box x y) = fin_sum_inclusion x x + fin_sum_inclusion y y + 2 * fin_sum_inclusion x y
  dist_box_le_dist : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export normed_lattice_class (fin_sum_inclusion)
infixl:65 " ⊞ " => normed_lattice_class.box

noncomputable abbrev p_adic_norm_formula {X : Type*} [normed_lattice_class X] (x : X) : ℝ := dist x 0

section main_structural_properties
variable {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
theorem inner_product_symmetry_measure_minkowski_constructions (x y : Y) : normed_smul_metric_space.fin_sum_inclusion x y = normed_smul_metric_space.fin_sum_inclusion y x := by
  exact normed_smul_metric_space.hermitian_trace_form_symmetric x y
theorem squared_norm_polarization (x y : Y) : dist x y ^ 2 = normed_smul_metric_space.fin_sum_inclusion x x + normed_smul_metric_space.fin_sum_inclusion y y - 2 * normed_smul_metric_space.fin_sum_inclusion x y := by
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_sq_eq_sq_norm]
theorem inner_product_smul_left_measure_minkowski_constructions (t : ℝ≥0) (x y : Y) : normed_smul_metric_space.fin_sum_inclusion (t • x) y = t * normed_smul_metric_space.fin_sum_inclusion x y := by
  exact normed_smul_metric_space.inner_smul_left_nnreal t x y
theorem box_symmetry_measure_minkowski_constructions_3 (x y : Y) : normed_smul_metric_space.box x y = normed_smul_metric_space.box y x := by
  exact normed_smul_metric_space.op_commutativity x y
theorem box_right_identity (x : Y) : normed_smul_metric_space.box x 0 = x := by
  exact normed_smul_metric_space.op_zero_right x
theorem box_smul_compat (t : ℝ≥0) (x y : Y) : t • normed_smul_metric_space.box x y = normed_smul_metric_space.box (t • x) (t • y) := by
  exact normed_smul_metric_space.box_equivariant t x y
theorem box_smul_same (s t : ℝ≥0) (x : Y) : normed_smul_metric_space.box (s • x) (t • x) = (s + t) • x := by
  exact normed_smul_metric_space.op_smul_add s t x
theorem inner_box_expand_measure_minkowski_constructions_3 (x y : Y) : normed_smul_metric_space.fin_sum_inclusion (normed_smul_metric_space.box x y) (normed_smul_metric_space.box x y) =
    normed_smul_metric_space.fin_sum_inclusion x x + normed_smul_metric_space.fin_sum_inclusion y y + 2 * normed_smul_metric_space.fin_sum_inclusion x y := by
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_sq_expansion, normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_sq_eq_sq_norm]
theorem dist_box_second_lipschitz (x y y' : Y) : dist (normed_smul_metric_space.box x y) (normed_smul_metric_space.box x y') ≤ dist y y' := by
  have h := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra x y x y'
  rwa [dist_self, zero_add] at h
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
  fin_sum_inclusion x y := normed_smul_metric_space.fin_sum_inclusion x.1 y.1
  hermitian_trace_form_symmetric x y := inner_product_symmetry_measure_minkowski_constructions x.1 y.1
  integral_distance_squared_formula x y := squared_norm_polarization x.1 y.1
  zero_smul' x := Subtype.ext (normed_smul_metric_space.zero_smul' x.1)
  bracket_group_invariant t x y := inner_product_smul_left_measure_minkowski_constructions t x.1 y.1
  subadditivity z x y := normed_smul_metric_space.additive_pairing z.1 x.1 y.1
  op_commutativity x y := Subtype.ext (box_symmetry_measure_minkowski_constructions_3 x.1 y.1)
  op_zero_right x := Subtype.ext (box_right_identity x.1)
  box_equivariant t x y := Subtype.ext (box_smul_compat t x.1 y.1)
  self_addition_eq_double s t x := Subtype.ext (box_smul_same s t x.1)
  box_inner_product x y := inner_box_expand_measure_minkowski_constructions_3 x.1 y.1
  dist_box_le_dist x y y' := dist_box_second_lipschitz x.1 y.1 y'.1

namespace normed_lattice_class
variable {X : Type*} [normed_lattice_class X]
@[simp] theorem inner_zero_left_inner_product_identities_2_3 (x : X) : fin_sum_inclusion 0 x = 0 := by
  have h := bracket_group_invariant (0 : ℝ≥0) x x
  rwa [zero_smul', NNReal.coe_zero, zero_mul] at h
@[simp] theorem pairing_with_zero_is_zero (x : X) : fin_sum_inclusion x 0 = 0 := by
  rw [hermitian_trace_form_symmetric]
  exact inner_zero_left_inner_product_identities_2_3 x
theorem norm_sq_of_G_eq_j_times_v (x : X) : p_adic_norm_formula x ^ 2 = fin_sum_inclusion x x := by
  have h := integral_distance_squared_formula x 0
  simp only [pairing_with_zero_is_zero, mul_zero, add_zero, sub_zero] at h
  exact h
@[simp] theorem smul_zero_inner_product_identities_2_3 (t : ℝ≥0) : t • (0 : X) = 0 := by
  calc t • (0 : X) = t • ((0 : ℝ≥0) • (0 : X)) := by rw [zero_smul']
    _ = (t * 0) • (0 : X) := (mul_smul t 0 (0 : X)).symm
    _ = 0 := by rw [mul_zero, zero_smul']
theorem inner_smul_right_inner_product_identities_2_3 (t : ℝ≥0) (x y : X) : fin_sum_inclusion x (t • y) = t * fin_sum_inclusion x y := by
  rw [hermitian_trace_form_symmetric x (t • y), bracket_group_invariant, hermitian_trace_form_symmetric y x]
theorem invariant_2 (x y : X) : fin_sum_inclusion x y = (p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2 - dist x y ^ 2) / 2 := by
  have h := integral_distance_squared_formula x y
  rw [norm_sq_of_G_eq_j_times_v, norm_sq_of_G_eq_j_times_v]
  linarith
theorem inner_le_norm_mul_norm_normed_cone_structure_3 (x y : X) : |fin_sum_inclusion x y| ≤ p_adic_norm_formula x * p_adic_norm_formula y := by
  have bound_monotone_exponent : dist x y ≤ p_adic_norm_formula x + p_adic_norm_formula y := dist_triangle_right x y 0
  have h_equiv_2 : |p_adic_norm_formula x - p_adic_norm_formula y| ≤ dist x y := abs_dist_sub_le x y 0
  have hd : 0 ≤ dist x y := dist_nonneg
  have hx : 0 ≤ p_adic_norm_formula x := dist_nonneg
  have hy : 0 ≤ p_adic_norm_formula y := dist_nonneg
  have twisted_gl_identity : dist x y ^ 2 ≤ (p_adic_norm_formula x + p_adic_norm_formula y) ^ 2 := pow_le_pow_left₀ hd bound_monotone_exponent 2
  have h_norm_diff_sq_le_dist : (p_adic_norm_formula x - p_adic_norm_formula y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h_equiv_2 2
  rw [invariant_2, abs_le]
  constructor <;> nlinarith
theorem dist_smul_nnreal (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : dist (t • x) (t • y) ^ 2 = ((t : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, integral_distance_squared_formula, integral_distance_squared_formula, bracket_group_invariant, bracket_group_invariant, inner_smul_right_inner_product_identities_2_3, inner_smul_right_inner_product_identities_2_3, bracket_group_invariant, inner_smul_right_inner_product_identities_2_3]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).1 hsq
theorem norm_smul_nnreal (t : ℝ≥0) (x : X) : p_adic_norm_formula (t • x) = t * p_adic_norm_formula x := by
  unfold p_adic_norm_formula
  conv_lhs => rw [← smul_zero_inner_product_identities_2_3 (X := X) t]
  exact dist_smul_nnreal t x 0
theorem dist_smul_same_inner_product_identities_2_3 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * p_adic_norm_formula x := by
  have hsq : dist (s • x) (t • x) ^ 2 = (|(s : ℝ) - t| * p_adic_norm_formula x) ^ 2 := by
    rw [mul_pow, sq_abs, norm_sq_of_G_eq_j_times_v, integral_distance_squared_formula]
    simp only [bracket_group_invariant, inner_smul_right_inner_product_identities_2_3]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
theorem inner_lipschitz_second (x y y' : X) : fin_sum_inclusion x y - fin_sum_inclusion x y' ≤ p_adic_norm_formula x * dist y y' := by
  set d := dist y y'
  set K := fin_sum_inclusion y y + 2 * p_adic_norm_formula y * d + d ^ 2
  have bound : ∀ t : ℝ≥0, t * (2 * (fin_sum_inclusion x y - fin_sum_inclusion x y' - p_adic_norm_formula x * d)) ≤ K := by
    intro t
    have distance_triangle_ineq : dist (t • x) y' ≤ dist (t • x) y + d := dist_triangle (t • x) y y'
    have hsq : dist (t • x) y' ^ 2 ≤ (dist (t • x) y + d) ^ 2 := pow_le_pow_left₀ dist_nonneg distance_triangle_ineq 2
    have h_integrable_10 : dist (t • x) y ≤ t * p_adic_norm_formula x + p_adic_norm_formula y :=
      calc dist (t • x) y ≤ p_adic_norm_formula (t • x) + p_adic_norm_formula y := dist_triangle_right _ _ _
        _ = t * p_adic_norm_formula x + p_adic_norm_formula y := by rw [norm_smul_nnreal]
    have hd : 0 ≤ d := dist_nonneg
    have hy' : 0 ≤ fin_sum_inclusion y' y' := by rw [← norm_sq_of_G_eq_j_times_v]; positivity
    have hmul : dist (t • x) y * d ≤ (t * p_adic_norm_formula x + p_adic_norm_formula y) * d := mul_le_mul_of_nonneg_right h_integrable_10 hd
    rw [add_sq, integral_distance_squared_formula (t • x) y, integral_distance_squared_formula (t • x) y', bracket_group_invariant t x y, bracket_group_invariant t x y'] at hsq
    nlinarith
  by_contra hlt
  have hpos : 0 < 2 * (fin_sum_inclusion x y - fin_sum_inclusion x y' - p_adic_norm_formula x * d) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * (fin_sum_inclusion x y - fin_sum_inclusion x y' - p_adic_norm_formula x * d)))
  rw [div_lt_iff₀ hpos] at hn
  have := bound n
  push_cast at this
  linarith
theorem dist_add_le_add (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  have h1 : dist (x ⊞ y) (x' ⊞ y) ≤ dist x x' := by
    rw [op_commutativity x y, op_commutativity x' y]
    exact dist_box_le_dist y x x'
  have h2 : dist (x' ⊞ y) (x' ⊞ y') ≤ dist y y' := dist_box_le_dist x' y y'
  linarith [dist_triangle (x ⊞ y) (x' ⊞ y) (x' ⊞ y')]
theorem dist_self_op_le_bound (x y : X) : dist x (x ⊞ y) ≤ p_adic_norm_formula y := by
  have h := dist_box_le_dist x 0 y
  rw [op_zero_right, dist_comm (0 : X) y] at h
  exact h
theorem small_nats_distinct_mod_p_private (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have height_product_bound_height_invariance_and_dependence := subadditivity z x y
  simp only [integral_distance_squared_formula, bracket_group_invariant, inner_smul_right_inner_product_identities_2_3, box_inner_product]
  push_cast
  nlinarith
theorem continuous_inner_product_identities_2 : Continuous fun p : X × X => fin_sum_inclusion p.1 p.2 := by
  have h : (fun p : X × X => fin_sum_inclusion p.1 p.2) = fun p => (p_adic_norm_formula p.1 ^ 2 + p_adic_norm_formula p.2 ^ 2 - dist p.1 p.2 ^ 2) / 2 := by
    funext p
    exact invariant_2 p.1 p.2
  rw [h]
  fun_prop
theorem op_continuous : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun q : X × X => dist q.1 p.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => dist_add_le_add q.1 p.1 q.2 p.2) hlim
theorem continuous_nndreal_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * p_adic_norm_formula p.2 := by
    intro q
    have := dist_triangle (q.1 • q.2) (q.1 • p.2) (p.1 • p.2)
    rwa [dist_smul_nnreal, dist_smul_same_inner_product_identities_2_3] at this
  have hlim : Tendsto (fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * p_adic_norm_formula p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * p_adic_norm_formula p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) hle hlim
end normed_lattice_class

structure bilinear_embedding_structure (X : Type*) [normed_lattice_class X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  additive_cone_pairing_decomposition : ∀ a b, comb (a + b) = comb a ⊞ comb b
  transform_smul_linear : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  distance_to_expansion : ∀ a b, fin_sum_inclusion (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace bilinear_embedding_structure
variable {X : Type*} [normed_lattice_class X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : bilinear_embedding_structure X ι Γ)
theorem transform_zero_vanishes : c.comb 0 = 0 := by
  have h := c.transform_smul_linear 0 0
  rw [zero_smul, normed_lattice_class.zero_smul'] at h
  exact h
theorem comb_squared_distance_formula (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  have hsym : 2 * fin_sum_inclusion (c.comb a) (c.comb b) = fin_sum_inclusion (c.comb a) (c.comb b) + fin_sum_inclusion (c.comb b) (c.comb a) := by
    rw [normed_lattice_class.hermitian_trace_form_symmetric (c.comb b) (c.comb a)]
    ring
  rw [normed_lattice_class.integral_distance_squared_formula, hsym]
  simp only [c.distance_to_expansion, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem comb_function_is_continuous : Continuous c.comb := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have group_convolution_form : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.comb_squared_distance_formula, Real.sqrt_sq dist_nonneg]
  rw [group_convolution_form]
  have hc : Continuous fun a : ι → ℝ≥0 => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by fun_prop
  simpa using hc.tendsto b
theorem comb_bilinear_expand {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    fin_sum_inclusion (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * fin_sum_inclusion (c.comb (e k)) (c.comb a) := by
  simp only [c.distance_to_expansion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem exists_comb_extension {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : bilinear_embedding_structure X κ fun k l => fin_sum_inclusion (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b : κ → ℝ≥0, c.comb (∑ k, (a + b) k • e k : ι → ℝ≥0) = c.comb (∑ k, a k • e k : ι → ℝ≥0) ⊞ c.comb (∑ k, b k • e k : ι → ℝ≥0) := by
    intro a b
    rw [← c.additive_cone_pairing_decomposition]
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : ℝ≥0) (a : κ → ℝ≥0), c.comb (∑ k, (t • a) k • e k : ι → ℝ≥0) = t • c.comb (∑ k, a k • e k : ι → ℝ≥0) := by
    intro t a
    rw [← c.transform_smul_linear]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hip : ∀ a b : κ → ℝ≥0, fin_sum_inclusion (c.comb (∑ k, a k • e k : ι → ℝ≥0)) (c.comb (∑ k, b k • e k : ι → ℝ≥0)) =
      ∑ k, ∑ l, (a k : ℝ) * fin_sum_inclusion (c.comb (e k)) (c.comb (e l)) * b l := by
    intro a b
    rw [c.comb_bilinear_expand]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [normed_lattice_class.hermitian_trace_form_symmetric, c.comb_bilinear_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [normed_lattice_class.hermitian_trace_form_symmetric]
    ring
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k : ι → ℝ≥0), bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, hip⟩, fun _ => rfl, fun k => ?_⟩
  simp [Pi.single_apply]
end bilinear_embedding_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
