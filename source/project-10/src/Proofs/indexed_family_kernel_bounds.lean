module

public import Proofs.place_type_minkowski
import Proofs.measure_total_variation
import Proofs.comb_orthogonal_distance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)
private theorem depth_nonneg {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) : 0 ≤ 𝔭.depth R := h_intro_var_10.2.1.tendsto_log_approximation.2
theorem nonneg_indexed_family_kernel {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (z x : W.X) : 0 ≤ W.to_lex_ordering 𝔭 z x := by
  rw [to_lex_ordering, normed_lattice_class.dist_symm_normed_cone_structure]
  exact sub_nonneg.2 (W.inner_product_inequality 𝔭 z x h_intro_var_10)
theorem smul_invariant_indexed_family_kernel {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (g : ideal_saturation_main_theorems) (z x : W.X) : W.to_lex_ordering 𝔭 (g • z) (g • x) = W.to_lex_ordering 𝔭 z x := by
  rw [to_lex_ordering, to_lex_ordering, W.nu_equivariant 𝔭 g x h_intro_var_10, W.h_b_invariant 𝔭 g z _ h_intro_var_10, W.smul_invariant_pairing]
private theorem zero_left_indexed_family_kernel {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (p) : W.eval_right_branch 𝔭 0 p = 0 := by
  rw [← normed_lattice_class.zero_smul' (0 : W.X), W.b_scalar_linearity 𝔭 0 0 p h_intro_var_10, NNReal.coe_zero, zero_mul]
theorem seminorm_lipschitz_bound {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x : W.X) (p q) : W.eval_right_branch 𝔭 x p - W.eval_right_branch 𝔭 x q ≤ norm_from_origin x * dist p q := by
  simpa only [W.zero_left_indexed_family_kernel h_intro_var_10, sub_zero] using W.bilinear_form_difference_bound_restricted_product_l2_action 𝔭 x 0 p q h_intro_var_10
theorem joint_bound {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x y : W.X) (p) :
    W.eval_right_branch 𝔭 x p - W.eval_right_branch 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.b_at_zero_is_zero_restricted_product_l2_action 𝔭 _ h_intro_var_10, sub_zero] using W.bilinear_form_difference_bound_restricted_product_l2_action 𝔭 x y p (W.ν 𝔭 0) h_intro_var_10
theorem continuous_of_path {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) : Continuous fun q : W.X × W.B 𝔭 => W.eval_right_branch 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + norm_from_origin p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.joint_bound h_intro_var_10 q.1 p.1 q.2
    have h₂ := W.joint_bound h_intro_var_10 p.1 q.1 q.2
    have h₃ := W.seminorm_lipschitz_bound h_intro_var_10 p.1 q.2 p.2
    have h₄ := W.seminorm_lipschitz_bound h_intro_var_10 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + norm_from_origin p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem nu_bound_indexed_family_kernel {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x z : W.X) : W.eval_right_branch 𝔭 x (W.ν 𝔭 z) ≤ norm_from_origin x * norm_from_origin z := by
  simpa only [W.b_at_zero_is_zero_restricted_product_l2_action 𝔭 x h_intro_var_10, sub_zero, W.dist_eq_norm_origin 𝔭 z h_intro_var_10] using W.seminorm_lipschitz_bound h_intro_var_10 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem nu_smul {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (t : ℝ≥0) (x : W.X) : W.eval_right_branch 𝔭 x (W.ν 𝔭 (t • x)) = t * norm_from_origin x ^ 2 := by
  refine le_antisymm ((W.nu_bound_indexed_family_kernel h_intro_var_10 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.inner_product_inequality 𝔭 x _ h_intro_var_10))
  · rw [normed_lattice_class.norm_smul_normed_cone_structure]
    ring
  · rw [normed_lattice_class.inner_smul_right_inner_product_identities_2_2, normed_lattice_class.rep_norm_squared]
theorem nu_eq_of_equal_norm {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {x z : W.X} (hn : norm_from_origin x = norm_from_origin z)
    (h : norm_from_origin z ^ 2 ≤ W.eval_right_branch 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.dist_sq_bound 𝔭 x (W.ν 𝔭 z) h_intro_var_10
  rw [W.dist_eq_norm_origin 𝔭 z h_intro_var_10, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem convexity_inequality {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.to_lex_ordering 𝔭 z (t • x) - ς ^ 2 * (t * norm_from_origin z ^ 2 / 2) ≤ W.eval_right_branch 𝔭 x (W.ν 𝔭 (t • x)) +
      W.eval_right_branch 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.eval_right_branch 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.nu_bound_indexed_family_kernel h_intro_var_10 (x ⊞ ς • z) (t • x)
  have box : norm_from_origin (x ⊞ ς • z) ^ 2 = norm_from_origin x ^ 2 + ς ^ 2 * norm_from_origin z ^ 2 + 2 * (ς * inner_product_form x z) := by
    rw [normed_lattice_class.rep_norm_squared, normed_lattice_class.box_inner_product, ← normed_lattice_class.rep_norm_squared, ← normed_lattice_class.rep_norm_squared, normed_lattice_class.norm_smul_normed_cone_structure, normed_lattice_class.inner_smul_right_inner_product_identities_2_2,
      mul_pow]
  have mean : norm_from_origin (x ⊞ ς • z) * norm_from_origin x ≤ norm_from_origin x ^ 2 + ς * inner_product_form x z + ς ^ 2 * norm_from_origin z ^ 2 / 2 := by
    nlinarith [sq_nonneg (norm_from_origin (x ⊞ ς • z) - norm_from_origin x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [normed_lattice_class.norm_smul_normed_cone_structure] at upper
  rw [W.nu_smul h_intro_var_10, W.b_scalar_linearity 𝔭 ς z _ h_intro_var_10, to_lex_ordering, normed_lattice_class.smul_distance_invariant]
  linarith
theorem pairwise_depth_sum_bound {ι : Type} [Fintype ι] (𝔭 : ι → place_type_measure_minkowski_constructions) (h_intro_var_10 : ∀ a, (𝔭 a).valid_encoding_structure_conditional_midpoint_protocol R)
    (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.to_lex_ordering (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * norm_from_origin z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_mono_2 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_intro_var_10 hd
  have reindex_valuation := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.convexity_inequality (h_intro_var_10 a) x z (t a) ς) (depth_nonneg (h_intro_var_10 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.to_lex_ordering (𝔭 a) z (t a • x) - ς ^ 2 * (t a * norm_from_origin z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.to_lex_ordering (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at reindex_valuation
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at reindex_valuation
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem nu_isometry_on_set {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {S : Set W.X} (h : W.sieve_construction_estimates 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.bilinear_form_difference_bound_restricted_product_l2_action 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_intro_var_10
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have h_eval_pair := h y hy y hy
  unfold to_lex_ordering at hxx hxy hyx h_eval_pair
  have hd := normed_lattice_class.rep_distance_squared x y
  have hc := normed_lattice_class.dist_symm_normed_cone_structure x y
  refine le_antisymm (W.lipschitz_2 𝔭 x y h_intro_var_10) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem midpoint_valuation_preservation {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {S : Set W.X} (h : W.sieve_construction_estimates 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = katet_metric_space.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := normed_lattice_class.count_ones x x y
  have right := normed_lattice_class.count_ones y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine katet_metric_space.geodesic_uniqueness (by norm_num) ?_ ?_
  · rw [W.nu_isometry_on_set h_intro_var_10 h hx hm, W.nu_isometry_on_set h_intro_var_10 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.nu_isometry_on_set h_intro_var_10 h hm hy, W.nu_isometry_on_set h_intro_var_10 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem convexity_from_linearity {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.sieve_construction_estimates 𝔭 S := by
  intro x hx z hz
  have bound := W.pairwise_depth_sum_bound (fun _ : Unit => 𝔭) (fun _ => h_intro_var_10) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.nonneg_indexed_family_kernel h_intro_var_10 z x)
private theorem midpoint_combination_valuation {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {S : Set W.X} (h : W.sieve_construction_estimates 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : bilinear_embedding_structure W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = katet_metric_space.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.construction_scalar_mul, c.construction_additive]
  rw [eq]
  exact W.midpoint_valuation_preservation h_intro_var_10 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem approximation_bound_via_decomposition {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.sieve_construction_estimates 𝔭 S ∧ W.sieve_construction_estimates 𝔭 S' ∧
      (∀ l, norm_from_origin (y l) ≤ N) ∧ Pairwise (fun l l' => inner_product_form (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : bilinear_embedding_structure W.X _ Γ) (c' : bilinear_embedding_structure W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, greedy_orthogonal_outside, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have of_target := midpoint_convex_combination_bounds.comb_orthogonal_distance_bound c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using greedy_orthogonal_outside)
  have valuation_inequality_via_constant_substitution := midpoint_convex_combination_bounds.comb_orthogonal_distance_bound c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using greedy_orthogonal_outside)
  have local_existence_main := midpoint_convex_combination_bounds.midpoint_preserving_map_distance_bound_fin (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.midpoint_combination_valuation h_intro_var_10 hS c hc) (W.midpoint_combination_valuation h_intro_var_10 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.construction_additive, c'.construction_additive, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.lipschitz_2 𝔭 _ _ h_intro_var_10).trans of_target) local_existence_main) ?_)
  rw [dist_comm]
  exact (W.lipschitz_2 𝔭 _ _ h_intro_var_10).trans valuation_inequality_via_constant_substitution
theorem valuation_distance_inequality {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x' x'' ω : W.X) (h : inner_product_form x' ω ≤ inner_product_form x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * norm_from_origin ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.to_lex_ordering 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have valuation_inequality_via_constant_substitution : dist p q' ≤ norm_from_origin ω + δ := by
    linarith [W.lipschitz_2 𝔭 x' (x' ⊞ ω) h_intro_var_10, normed_lattice_class.bilinear_form_dist_bound_inner_product_identities_2 x' ω]
  have valuation_inequality_result : dist p q'' ≤ norm_from_origin ω + δ := by
    linarith [W.lipschitz_2 𝔭 x'' (x'' ⊞ ω) h_intro_var_10, normed_lattice_class.bilinear_form_dist_bound_inner_product_identities_2 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, inner_product_form x ω + norm_from_origin ω ^ 2 ≤ W.eval_right_branch 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [normed_lattice_class.rep_norm_squared, normed_lattice_class.dist_symm_normed_cone_structure]
    exact (normed_lattice_class.subadditivity ω x ω).trans (W.inner_product_inequality 𝔭 ω _ h_intro_var_10)
  have h_inner_product_bound : inner_product_form x' ω + norm_from_origin ω ^ 2 ≤ W.eval_right_branch 𝔭 ω (katet_metric_space.mid q' q'') := by
    refine le_trans ?_ (W.b_is_additive 𝔭 ω h_intro_var_10 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have tail_span : norm_from_origin ω ^ 2 - dist p (katet_metric_space.mid q' q'') ^ 2 ≤ 2 * W.to_lex_ordering 𝔭 ω x' := by
    have realized_L_lipschitz := W.seminorm_lipschitz_bound h_intro_var_10 ω (katet_metric_space.mid q' q'') p
    rw [dist_comm _ p] at realized_L_lipschitz
    rw [to_lex_ordering, ← hp]
    nlinarith [sq_nonneg (norm_from_origin ω - dist p (katet_metric_space.mid q' q''))]
  have cn := katet_metric_space.midpoint_distance_inequality_convex_geometry_busemann q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg valuation_inequality_via_constant_substitution 2
  have h_pow_le_pow_4 := pow_le_pow_left₀ dist_nonneg valuation_inequality_result 2
  linarith

end cone_framework

end entropy_decomposition_determinant.measure_minkowski_constructions
