module

public import Proofs.place_type_minkowski
import Proofs.measure_divergence_invariance
import Proofs.midpoint_convex_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)
private theorem depth_nonneg {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) : 0 ≤ 𝔭.depth R := h_intro_var_8.2.1.log_limit_convergence.2
theorem nonnegativity_of_bilinear_form {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (z x : W.X) : 0 ≤ W.to_lex_ordering 𝔭 z x := by
  unfold to_lex_ordering
  linarith [W.inner_product_inequality_bound 𝔭 z x h_intro_var_8, normed_lattice_class.hermitian_trace_form_symmetric z x]
theorem inner_map_group_equivariance {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (g : ideal_saturation_main_theorems) (z x : W.X) :
    W.to_lex_ordering 𝔭 (g • z) (g • x) = W.to_lex_ordering 𝔭 z x := by
  simp only [to_lex_ordering, W.nu_equivariant 𝔭 g x h_intro_var_8, W.h_b_invariant 𝔭 g z _ h_intro_var_8, W.smul_preserves_distance]
private theorem zero_left_eval_right_branch_continuity {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (p) : W.eval_right_branch 𝔭 0 p = 0 := by
  simpa [normed_lattice_class.zero_smul'] using W.b_scales_linearly 𝔭 0 0 p h_intro_var_8
theorem lipschitz_busemann_bundle_construction {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (x : W.X) (p q) :
    W.eval_right_branch 𝔭 x p - W.eval_right_branch 𝔭 x q ≤ p_adic_norm_formula x * dist p q := by
  have h := W.bilinear_lipschitz_bound 𝔭 x 0 p q h_intro_var_8
  rw [zero_left_eval_right_branch_continuity W h_intro_var_8, zero_left_eval_right_branch_continuity W h_intro_var_8] at h
  simpa using h
theorem bilinear_form_diff_bound {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (x y : W.X) (p) :
    W.eval_right_branch 𝔭 x p - W.eval_right_branch 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  have h := W.bilinear_lipschitz_bound 𝔭 x y p (W.ν 𝔭 0) h_intro_var_8
  rw [W.bilinear_form_vanishes_at_origin 𝔭 x h_intro_var_8, W.bilinear_form_vanishes_at_origin 𝔭 y h_intro_var_8] at h
  linarith
theorem bilinear_form_continuous_indexed_family_kernel {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) :
    Continuous fun q : W.X × W.B 𝔭 => W.eval_right_branch 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun q : W.X × W.B 𝔭 =>
    dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + p_adic_norm_formula q₀.1 * dist q.2 q₀.2) (fun q => ?_) ?_
  · have a := bilinear_form_diff_bound W h_intro_var_8 q₀.1 q.1 q.2
    have b := lipschitz_busemann_bundle_construction W h_intro_var_8 q₀.1 q₀.2 q.2
    rw [dist_comm q₀.1] at a
    rw [dist_comm q₀.2] at b
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [bilinear_form_diff_bound W h_intro_var_8 q.1 q₀.1 q.2, lipschitz_busemann_bundle_construction W h_intro_var_8 q₀.1 q.2 q₀.2]
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + p_adic_norm_formula q₀.1 * dist q.2 q₀.2).tendsto' q₀ 0 (by simp)
private theorem bilinear_form_cauchy_schwarz_indexed_family_kernel {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (x z : W.X) :
    W.eval_right_branch 𝔭 x (W.ν 𝔭 z) ≤ p_adic_norm_formula x * p_adic_norm_formula z := by
  have h := lipschitz_busemann_bundle_construction W h_intro_var_8 x (W.ν 𝔭 z) (W.ν 𝔭 0)
  rwa [W.bilinear_form_vanishes_at_origin 𝔭 x h_intro_var_8, sub_zero, W.dist_eq_norm_origin 𝔭 z h_intro_var_8] at h
theorem bilinear_form_scaled_self {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (t : ℝ≥0) (x : W.X) :
    W.eval_right_branch 𝔭 x (W.ν 𝔭 (t • x)) = t * p_adic_norm_formula x ^ 2 := by
  have up := bilinear_form_cauchy_schwarz_indexed_family_kernel W h_intro_var_8 x (t • x)
  have lo := W.inner_product_inequality_bound 𝔭 x (t • x) h_intro_var_8
  rw [normed_lattice_class.norm_smul_nnreal] at up
  rw [normed_lattice_class.inner_smul_right_inner_product_identities_2_3, ← normed_lattice_class.norm_sq_of_G_eq_j_times_v] at lo
  exact le_antisymm (up.trans_eq (by ring)) lo
theorem eq_norm_implies_eq_image {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {x z : W.X} (hn : p_adic_norm_formula x = p_adic_norm_formula z)
    (h : p_adic_norm_formula z ^ 2 ≤ W.eval_right_branch 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have key := W.dist_sq_bound 𝔭 x (W.ν 𝔭 z) h_intro_var_8
  rw [W.dist_eq_norm_origin 𝔭 z h_intro_var_8, hn] at key
  have d0 : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ≤ 0 := by
    nlinarith [dist_nonneg (x := W.ν 𝔭 z) (y := W.ν 𝔭 x)]
  exact (dist_le_zero.1 d0).symm
private theorem approximation_H0_inequality {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.to_lex_ordering 𝔭 z (t • x) - ς ^ 2 * (t * p_adic_norm_formula z ^ 2 / 2) ≤ W.eval_right_branch 𝔭 x (W.ν 𝔭 (t • x)) +
      W.eval_right_branch 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.eval_right_branch 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have hu : p_adic_norm_formula (x ⊞ ς • z) ^ 2 = p_adic_norm_formula x ^ 2 + (ς : ℝ) ^ 2 * p_adic_norm_formula z ^ 2 + 2 * ς * fin_sum_inclusion x z := by
    simp only [normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.box_inner_product, normed_lattice_class.bracket_group_invariant, normed_lattice_class.inner_smul_right_inner_product_identities_2_3]
    ring
  have hb := bilinear_form_cauchy_schwarz_indexed_family_kernel W h_intro_var_8 (x ⊞ ς • z) (t • x)
  rw [normed_lattice_class.norm_smul_nnreal] at hb
  rw [to_lex_ordering, normed_lattice_class.bracket_group_invariant, bilinear_form_scaled_self W h_intro_var_8, W.b_scales_linearly 𝔭 ς z _ h_intro_var_8]
  nlinarith [mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg (p_adic_norm_formula (x ⊞ ς • z) - p_adic_norm_formula x))]
theorem depth_sum_bound {ι : Type} [Fintype ι] (𝔭 : ι → transcendental_witness) (h_intro_var_8 : ∀ a, (𝔭 a).base_change_data R)
    (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d)
    (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.to_lex_ordering (𝔭 a) z (t a • x) ≤ d := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ a, (𝔭 a).depth R * ((t a : ℝ) * p_adic_norm_formula z ^ 2 / 2) := ⟨_, rfl⟩
  have lim : Tendsto (fun ς : ℝ≥0 => d + (ς : ℝ) * C) (𝓝[>] 0) (𝓝 d) := by
    have hc := (by fun_prop : Continuous fun ς : ℝ≥0 => d + (ς : ℝ) * C).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_mono_3 hpos
  have h_diag_im_lower_bound : (0 : ℝ) < ς := NNReal.coe_pos.2 hpos
  have hcol := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_intro_var_8 hd
  beta_reduce at hcol
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (approximation_H0_inequality W (h_intro_var_8 a) x z (t a) ς) (depth_nonneg (h_intro_var_8 a))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hC,
    mul_left_comm _ (ς : ℝ), mul_left_comm _ ((ς : ℝ) ^ 2), ← Finset.mul_sum] at hsum
  refine le_of_mul_le_mul_left ?_ h_diag_im_lower_bound
  nlinarith
theorem isometry_on_isometric_set {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {S : Set W.X} (h : W.sieve_construction_estimates 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) : dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  simp only [sieve_construction_estimates, to_lex_ordering, sub_eq_zero] at h
  have sq : dist x y ^ 2 ≤ dist x y * dist (W.ν 𝔭 x) (W.ν 𝔭 y) := by
    linarith [W.bilinear_lipschitz_bound 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_intro_var_8, normed_lattice_class.integral_distance_squared_formula x y, normed_lattice_class.hermitian_trace_form_symmetric x y,
      h x hx x hx, h x hx y hy, h y hy x hx, h y hy y hy]
  refine le_antisymm (W.lipschitz_2 𝔭 x y h_intro_var_8) ?_
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := W.ν 𝔭 x) (y := W.ν 𝔭 y),
    W.lipschitz_2 𝔭 x y h_intro_var_8]
theorem midpoint_preserved_on_isometric_set {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {S : Set W.X} (h : W.sieve_construction_estimates 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = katet_metric_space.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have g := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 (W.ν 𝔭 x) (W.ν 𝔭 y) (W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [isometry_on_isometric_set W h_intro_var_8 h hm hx, isometry_on_isometric_set W h_intro_var_8 h hm hy,
    isometry_on_isometric_set W h_intro_var_8 h hx hy] at g
  have c1 := normed_lattice_class.small_nats_distinct_mod_p_private x x y
  have c2 := normed_lattice_class.small_nats_distinct_mod_p_private y x y
  rw [dist_self, dist_comm x ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c1
  rw [dist_self, dist_comm y x, dist_comm y ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c2
  apply dist_le_zero.1
  show dist _ (katet_metric_space.to_transfer_data (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2)) ≤ 0
  nlinarith [dist_nonneg (x := W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (y := katet_metric_space.to_transfer_data (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2))]
theorem additive_d_implies_isometric_set {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) :
    W.sieve_construction_estimates 𝔭 S := by
  intro x hx z hz
  have hs := depth_sum_bound W (fun _ : Unit => 𝔭) (fun _ => h_intro_var_8)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς]; simp) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hs
  refine le_antisymm ?_ (nonnegativity_of_bilinear_form W h_intro_var_8 z x)
  nlinarith
private theorem midpoint_comb_commutes_with_nu {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {S : Set W.X} (h : W.sieve_construction_estimates 𝔭 S) {ι : Type}
    [Fintype ι] {Γ : ι → ι → ℝ} (c : bilinear_embedding_structure W.X ι Γ) (hc : Set.range c.comb ⊆ S)
    (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) =
      katet_metric_space.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have hm : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.transform_smul_linear, c.additive_cone_pairing_decomposition]
  rw [hm]
  exact midpoint_preserved_on_isometric_set W h_intro_var_8 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hm ▸ hc ⟨_, rfl⟩)
theorem approximation_via_pairwise_orthogonal {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.sieve_construction_estimates 𝔭 S ∧ W.sieve_construction_estimates 𝔭 S' ∧
      (∀ l, p_adic_norm_formula (y l) ≤ N) ∧ Pairwise (fun l l' => fin_sum_inclusion (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : bilinear_embedding_structure W.X _ Γ)
        (c' : bilinear_embedding_structure W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have key : ∀ j : ℕ, dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e + 2 * √((1 / 2) ^ j * N ^ 2) := by
    intro j
    obtain ⟨y, S, S', hS, hS', hN, h_trace_zero, ⟨Γ, Γ', c, c', hc, hc', hx, hx', hy⟩, h_approx_bound_6⟩ :=
      h (2 ^ j)
    have h_sieve_weight_2 := midpoint_convex_combination_bounds.midpoint_convex_combination_fin_distance_bound (f := fun a => W.ν 𝔭 (c.comb a))
      (f' := fun a => W.ν 𝔭 (c'.comb a)) (midpoint_comb_commutes_with_nu W h_intro_var_8 hS c hc) (midpoint_comb_commutes_with_nu W h_intro_var_8 hS' c' hc')
      j (fun l => Pi.single none 1 + Pi.single (some l) 1)
      (fun l => Pi.single none 1 + Pi.single (some l) 1) fun l => by
        rw [c.additive_cone_pairing_decomposition, c'.additive_cone_pairing_decomposition, hx, hx', (hy l).1, (hy l).2]
        exact h_approx_bound_6 l
    have box {Γ₀} (c₀ : bilinear_embedding_structure W.X _ Γ₀)
        (e₀ : ∀ l, c₀.comb (Pi.single (some l) 1) = y l) :=
      midpoint_convex_combination_bounds.comb_convex_approximation_bound c₀ j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
        (fun l => by rw [e₀ l]; exact hN l)
        fun k l exists_compatible_beta => by beta_reduce; rw [e₀, e₀]; exact h_trace_zero exists_compatible_beta
    have d1 := box c fun l => (hy l).1
    have d2 := box c' fun l => (hy l).2
    beta_reduce at h_sieve_weight_2 d1 d2
    rw [hx] at d1
    rw [hx'] at d2
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans d1)
      h_sieve_weight_2) ((dist_comm _ _).trans_le ((W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans d2))).trans_eq (by ring))
  have lim : Tendsto (fun j : ℕ => e + 2 * √((1 / 2 : ℝ) ^ j * N ^ 2)) atTop
      (𝓝 (e + 2 * √(0 * N ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).sqrt))
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim key
theorem dist_shift_bound_indexed_family_kernel {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (x' x'' ω : W.X) (h : fin_sum_inclusion x' ω ≤ fin_sum_inclusion x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * p_adic_norm_formula ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.to_lex_ordering 𝔭 ω x' := by
  have hb (y : W.X) : fin_sum_inclusion y ω + p_adic_norm_formula ω ^ 2 ≤ W.eval_right_branch 𝔭 ω (W.ν 𝔭 (y ⊞ ω)) := by
    have := normed_lattice_class.subadditivity ω y ω
    rw [normed_lattice_class.hermitian_trace_form_symmetric ω y, ← normed_lattice_class.norm_sq_of_G_eq_j_times_v] at this
    exact this.trans (W.inner_product_inequality_bound 𝔭 ω _ h_intro_var_8)
  have cc := W.bilinear_form_is_continuous 𝔭 ω h_intro_var_8 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have lp := lipschitz_busemann_bundle_construction W h_intro_var_8 ω (katet_metric_space.to_transfer_data (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)) (W.ν 𝔭 x')
  have cn := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (W.ν 𝔭 x') (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have e1 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x' ⊞ ω)) ≤ p_adic_norm_formula ω :=
    (W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans (normed_lattice_class.dist_self_op_le_bound x' ω)
  have e2 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x'' ⊞ ω)) ≤ dist (W.ν 𝔭 x') (W.ν 𝔭 x'') + p_adic_norm_formula ω := by
    linarith [dist_triangle (W.ν 𝔭 x') (W.ν 𝔭 x'') (W.ν 𝔭 (x'' ⊞ ω)),
      (W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans (normed_lattice_class.dist_self_op_le_bound x'' ω)]
  set m := katet_metric_space.to_transfer_data (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
  rw [dist_comm m] at lp
  unfold to_lex_ordering
  linarith [hb x', hb x'', sq_nonneg (p_adic_norm_formula ω - dist (W.ν 𝔭 x') m),
    pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2,
    mul_nonneg (dist_nonneg (x := W.ν 𝔭 x') (y := W.ν 𝔭 x'')) (dist_nonneg (x := ω) (y := 0)),
    sq_nonneg (dist (W.ν 𝔭 x') (W.ν 𝔭 x''))]
end cone_framework

end entropy_decomposition_determinant.measure_minkowski_constructions
