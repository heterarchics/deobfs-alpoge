import Proofs.sieve_bilinear_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure.mackey_prime_distance_and_weight_swap
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E.scale_params (separates_points_by_algebra_maps)

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem dist_bound_via_c_shift {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_diff_3 : (c + 2) * norm_from_origin z ^ 2 - κ ≤ inner_product_form h z) (h_not_in_ideal_2 : dist h V ≤ c * norm_from_origin z)
    (hzV : inner_product_form z V = 2 * norm_from_origin z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := inner_add_le_right h (c • z) V
  rw [bregman_smul_right] at hy
  have hn := norm_add_sq_x (c • z) V
  rw [norm_smul_normed_cone_structure, bregman_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm_from_origin z) ^ 2 := pow_le_pow_left₀ dist_nonneg h_not_in_ideal_2 2
  rw [dist_sq_formula_geodesic_square_embedding] at hsq
  have hd := dist_sq_formula_geodesic_square_embedding h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_V_to_2z_eq_sqrt {z V : X} {κ : ℝ}
    (h_exp_v_ge_one : inner_product_form V V + 4 * norm_from_origin z ^ 2 - 4 * inner_product_form z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_formula_geodesic_square_embedding V ((2 : ℝ≥0) • z)
  rw [norm_smul_normed_cone_structure, bregman_smul_right, ← dist_self_eq_norm_sq, dist_symm_normed_cone_structure V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_exp_v_ge_one]
  ring_nf

theorem triangle_shift_inequality (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← midpoint_smul_add c 2 z]
  simpa using shift_isometry (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem dist_scaled_point_sqrt_bound {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_diff_3 : (c + 2) * norm_from_origin z ^ 2 - κ ≤ inner_product_form h z) (h_not_in_ideal_2 : dist h V ≤ c * norm_from_origin z)
    (hzV : inner_product_form z V = 2 * norm_from_origin z ^ 2 - κ) (h_exp_v_ge_one : inner_product_form V V + 4 * norm_from_origin z ^ 2 - 4 * inner_product_form z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (dist_bound_via_c_shift h_diff_3 h_not_in_ideal_2 hzV) (triangle_shift_inequality z V c)
    _ = √(2 * κ) := by rw [zero_add, dist_V_to_2z_eq_sqrt h_exp_v_ge_one]

omit [katet_metric_space X] in
theorem dist_scaled_unit_scalar {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm_from_origin x := by
  have h := normed_smul_metric_space.dist_smul_eq c 1 x
  rw [one_smul] at h
  rw [h, normed_smul_metric_space.norm_from_origin, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)

theorem cons_two_eval {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    mackey_prime_characteristic p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have height_zero_one_bound : N 0 ≠ N 1 := hN.ne (by simp)
  unfold mackey_prime_characteristic
  refine (probabilistic_independence_bounds.extend_finset_zero p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v frame_derivative_formula
    simp only [Finset.mem_insert, Finset.mem_singleton] at frame_derivative_formula
    rcases frame_derivative_formula with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v frame_derivative_formula hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 frame_derivative_formula
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (probabilistic_independence_bounds.agg_pair_eq_binary_op p _ s height_zero_one_bound).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem eval_lipschitz_bound_fiber_degree_bound_chain {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (mackey_prime_characteristic p N z s) (mackey_prime_characteristic p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold mackey_prime_characteristic
  refine (probabilistic_independence_bounds.dist_agg_le_sum_dist p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem integer_indexed_approx (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : witt_vector_over_Zp p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, norm_from_origin (u v.succ.succ) := by
  have hK : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_lift_preserves_pair := cons_two_eval W hK (u 0) (u 1) (constant_term_to_one_point s)
  calc dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s)) (u 0 ⊞₂ u 1)
      = dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s))
          (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u' (constant_term_to_one_point s)) := by rw [h_lift_preserves_pair]
    _ ≤ ∑ v, dist (u v) (u' v) := eval_lipschitz_bound_fiber_degree_bound_chain W hK u u' _
    _ = ∑ v : Fin k, normed_smul_metric_space.norm_from_origin (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', normed_smul_metric_space.norm_from_origin]

end Strong

section sigma_type_of_fin_pairs
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem at_top_image {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    modified_weights top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [modified_weights]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem away_from_top {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : modified_weights top bot c w α l = w α l := by
  simp [modified_weights, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem function_extensionality_top_bot {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (pointwise_eq_hyp : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact pointwise_eq_hyp α h h'

omit [Fintype B] [DecidableEq σ] in
def extend_bot_to_const (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem extend_bot_to_const_at_bot {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    extend_bot_to_const bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem extend_bot_to_const_away {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    extend_bot_to_const bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def pair_append_scaled (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  modified_weights bot top (fun _ => 1) (scaled_weight_main_estimates_and_descent (extend_bot_to_const bot (y - x)) (modified_weights top bot (fun _ => x) w))

theorem swap_top_bot_weights_away {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : pair_append_scaled top bot x y w α l = w α l := by
  rw [pair_append_scaled, away_from_top _ _ _ h', scaled_weight_main_estimates_and_descent, extend_bot_to_const_away _ h',
    one_mul, away_from_top _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (disjoint_spans_preserved : ∀ β β', top β ≠ bot β')
include ht disjoint_spans_preserved

theorem swap_top_bot_weights_at_top (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    pair_append_scaled top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [pair_append_scaled, away_from_top _ _ _ (fun β' => (disjoint_spans_preserved β β').symm), scaled_weight_main_estimates_and_descent,
    extend_bot_to_const_away _ (fun β' => (disjoint_spans_preserved β β').symm), one_mul, at_top_image ht]

include hb in
theorem swap_top_bot_weights_at_bot (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    pair_append_scaled top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [pair_append_scaled, at_top_image hb, scaled_weight_main_estimates_and_descent, scaled_weight_main_estimates_and_descent, extend_bot_to_const_at_bot hb,
    extend_bot_to_const_away _ (fun β' => (disjoint_spans_preserved β β').symm), at_top_image ht,
    away_from_top _ _ _ (fun β' => disjoint_spans_preserved β' β)]
  ring

end sigma_type_of_fin_pairs

section Swap
variable {σ B : Type} {top bot : B → σ}

def swap_extend_composition (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem swap_extend_maps_top_to_bot (ht : Function.Injective top) (β : B) :
    swap_extend_composition top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem swap_extend_maps_bot_to_top (hb : Function.Injective bot) (disjoint_spans_preserved : ∀ β β', top β ≠ bot β')
    (β : B) : swap_extend_composition top bot (bot β) = top β := by
  rw [swap_extend_composition, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disjoint_spans_preserved β' β e, hb.extend_apply]

theorem swap_extend_fixes_uncovered {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    swap_extend_composition top bot α = α := by
  rw [swap_extend_composition, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem swap_extend_involutive (ht : Function.Injective top) (hb : Function.Injective bot)
    (disjoint_spans_preserved : ∀ β β', top β ≠ bot β') : Function.Involutive (swap_extend_composition top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [swap_extend_maps_top_to_bot ht, swap_extend_maps_bot_to_top hb disjoint_spans_preserved]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [swap_extend_maps_bot_to_top hb disjoint_spans_preserved, swap_extend_maps_top_to_bot ht]
  simp only [not_exists] at h h'
  rw [swap_extend_fixes_uncovered h h', swap_extend_fixes_uncovered h h']

theorem bilinear_form_swap_symmetry_mackey_prime_distance_and_weight_swap {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disjoint_spans_preserved : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    pair_append_scaled top bot x y w ∘ swap_extend_composition top bot = pair_append_scaled top bot y x w := by
  refine function_extensionality_top_bot (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, swap_extend_maps_top_to_bot ht, swap_top_bot_weights_at_bot ht hb disjoint_spans_preserved,
      swap_top_bot_weights_at_top ht disjoint_spans_preserved]
  · funext l
    simp only [Function.comp_apply, swap_extend_maps_bot_to_top hb disjoint_spans_preserved, swap_top_bot_weights_at_bot ht hb disjoint_spans_preserved,
      swap_top_bot_weights_at_top ht disjoint_spans_preserved]
  · funext l
    simp only [Function.comp_apply, swap_extend_fixes_uncovered h h', swap_top_bot_weights_away _ _ _ h h']

end Swap

section Frames
variable {A : masking_structure} {𝒜 σ : Type} (P : A.pair_type_of_A_F)

theorem unit_preservation_under_transform {w : σ → 𝒜 → A.computable_with_exp_bound} {u : σ → A.computable_with_exp_bound} (hw : matrix_nonsingularity_mod_p P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : matrix_nonsingularity_mod_p P (scaled_weight_main_estimates_and_descent u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 P.1))
  unfold matrix_nonsingularity_mod_p base_change_fiber_data at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [scaled_weight_main_estimates_and_descent, WittVector.mul_coeff_zero, Units.smul_def]

theorem unit_preservation_under_extend {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.computable_with_exp_bound}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (extend_bot_to_const bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [extend_bot_to_const_at_bot hb]
  · rw [extend_bot_to_const_away _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem matrix_identity_under_swap {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disjoint_spans_preserved : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.computable_with_exp_bound) (Q c : A.computable_with_exp_bound)
    (t : witt_vector_over_Zp P.1) (h : P.2 Q * t = P.2 c) :
    matrix_sum_elim_construction top bot t (Matrix.of fun α l => P.2 (scaled_weight_main_estimates_and_descent (extend_bot_to_const bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (scaled_weight_main_estimates_and_descent (extend_bot_to_const bot Q) (modified_weights top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrix_sum_elim_construction, modified_weights, scaled_weight_main_estimates_and_descent, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, extend_bot_to_const_at_bot hb, extend_bot_to_const_away _ (fun β' => (disjoint_spans_preserved β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : algebraic_cocycle_data A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem invariant_under_unit_transform {P : A.pair_type_of_A_F} (hP : P ∈ S.W) {E : zmod_equidistribution_main A n P 𝒜}
    (pair_AD_satisfies : uniform_random_variable fun ω α => E α ω) {w : σ → 𝒜 → A.computable_with_exp_bound} {u : σ → A.computable_with_exp_bound} (hw : matrix_nonsingularity_mod_p P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.scaled_y0 (scaled_weight_main_estimates_and_descent u w) a P E = S.scaled_y0 w a P E := by
  have e := (S.cont P hP).construct_jacket_instance.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) pair_AD_satisfies
    hw hu
  simp only [algebraic_cocycle_data.scaled_y0, scaled_weight_main_estimates_and_descent, map_mul]
  exact e

end Frames
theorem zmod_difference_is_unit {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : witt_vector_over_Zp p) - (b : witt_vector_over_Zp p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a : ZMod p) =
      algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective e'

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure.mackey_prime_distance_and_weight_swap
