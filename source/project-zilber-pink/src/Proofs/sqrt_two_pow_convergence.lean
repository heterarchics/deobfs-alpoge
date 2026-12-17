module

public import Proofs.measure_increment_vectors

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

theorem positivity_entropy_determinant_bounds (j : ℕ) : 0 < log_ratio_expr j := Real.sqrt_pos.2 (by positivity)

theorem sq_eq_two_pow_neg (j : ℕ) : log_ratio_expr j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tends_zero : Tendsto log_ratio_expr atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def identity_lift_in_equivalence_class (j : ℕ) : ℝ := √(log_ratio_expr j)

theorem sqrt_positive (j : ℕ) : 0 < identity_lift_in_equivalence_class j := Real.sqrt_pos.2 (positivity_entropy_determinant_bounds j)

theorem sqrt_tends_to_zero : Tendsto identity_lift_in_equivalence_class atTop (𝓝 0) := Real.sqrt_zero ▸ tends_zero.sqrt

theorem eventually_x_times_geq_neg_sqrt (x : ℝ) : ∀ᶠ j in atTop, -identity_lift_in_equivalence_class j ≤ x * log_ratio_expr j := by
  have h : Tendsto (fun j => x * identity_lift_in_equivalence_class j) atTop (𝓝 0) := by simpa using sqrt_tends_to_zero.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : identity_lift_in_equivalence_class j * identity_lift_in_equivalence_class j = log_ratio_expr j := Real.mul_self_sqrt (positivity_entropy_determinant_bounds j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (identity_lift_in_equivalence_class j)]
  exact mul_le_mul_of_nonneg_right hj (sqrt_positive j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def scaled_coordinate_symmetrized_configurations (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * log_ratio_expr j

def linear_combination_of_evaluations (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := log_ratio_expr j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def lattice_element_symmetrized_configurations (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : weighted_family (dyadic_partition_structure (n j)) :=
  option_space_construction (n j) (one_le_pow_2 (identity_lift_in_equivalence_class j)) (embed_single_coord (scaled_coordinate_symmetrized_configurations e j ξ)) (-linear_combination_of_evaluations n e j ξ - identity_lift_in_equivalence_class j / 2 * Real.log (Fintype.card (dyadic_partition_structure (n j))))

theorem lattice_element_up_shift (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (lattice_element_symmetrized_configurations n e ξ j).up h =
    option_space_construction (n j) (one_le_pow_2 (identity_lift_in_equivalence_class j)) (embed_single_coord (scaled_coordinate_symmetrized_configurations e j ξ))
      (-linear_combination_of_evaluations n e j ξ + h - identity_lift_in_equivalence_class j / 2 * Real.log (Fintype.card (dyadic_partition_structure (n j)))) :=
  congrArg (option_space_construction (n j) (one_le_pow_2 (identity_lift_in_equivalence_class j)) (embed_single_coord (scaled_coordinate_symmetrized_configurations e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem is_lattice_homomorphism : vanishing_weight_condition atTop (lattice_element_symmetrized_configurations n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : grid_pair)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => identity_lift_in_equivalence_class j + (∑ r, |ξ r / √(e r)|) * log_ratio_expr j) atTop (𝓝 0) := by
    simpa using sqrt_tends_to_zero.add (tends_zero.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => weighted_family.norm_nonneg_tensor_product_filtration _) (fun j => ?_) hlim
  have : Nonempty (lattice_element_symmetrized_configurations n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * log_ratio_expr j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (positivity_entropy_determinant_bounds j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (sqrt_positive j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (positivity_entropy_determinant_bounds j).le
    rw [scaled_coordinate_symmetrized_configurations, abs_mul, abs_of_pos (positivity_entropy_determinant_bounds j)]
    linarith [sqrt_positive j]

theorem affine_linearity_symmetrized_configurations_2 (j : ℕ) (ξ index_map_2 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    embed_single_coord (scaled_coordinate_symmetrized_configurations e j ((1 - θ) • ξ + θ • index_map_2)) = (1 - θ) • embed_single_coord (scaled_coordinate_symmetrized_configurations e j ξ) + θ • embed_single_coord (scaled_coordinate_symmetrized_configurations e j index_map_2) := by
  funext r
  ext i
  fin_cases i
  · simp [embed_single_coord, scaled_coordinate_symmetrized_configurations]
    ring
  · simp [embed_single_coord]

theorem affine_linearity_symmetrized_configurations_3 (j : ℕ) (ξ index_map_2 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    linear_combination_of_evaluations n e j ((1 - θ) • ξ + θ • index_map_2) = (1 - θ) * linear_combination_of_evaluations n e j ξ + θ * linear_combination_of_evaluations n e j index_map_2 := by
  simp only [linear_combination_of_evaluations, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem convex_comb_up_commute (j : ℕ) (ξ index_map_2 : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (lattice_element_symmetrized_configurations n e ((1 - θ) • ξ + θ • index_map_2) j).up ((1 - θ) * h + θ * h') =
      option_space_construction (n j) (one_le_pow_2 (identity_lift_in_equivalence_class j)) ((1 - θ) • embed_single_coord (scaled_coordinate_symmetrized_configurations e j ξ) + θ • embed_single_coord (scaled_coordinate_symmetrized_configurations e j index_map_2))
        ((1 - θ) * ((lattice_element_symmetrized_configurations n e ξ j).up h).w_is_grade_zero + θ * ((lattice_element_symmetrized_configurations n e index_map_2 j).up h').w_is_grade_zero) := by
  rw [lattice_element_up_shift, lattice_element_up_shift, lattice_element_up_shift, affine_linearity_symmetrized_configurations_2, affine_linearity_symmetrized_configurations_3]
  congr 1
  simp only [option_space_construction]
  ring

def is_convex_comb_tag (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem is_convex_comb_tag_refl (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : is_convex_comb_tag θ a a a :=
  Tag.ext (by module) (by ring)

theorem holder_inequality_tag {𝒰 : Filter ℕ} [𝒰.NeBot] {r : finite_generation_bound _ _} (hr : asymptotic_convergence_condition F 𝒰 1 (lattice_element_symmetrized_configurations n e) (lattice_element_symmetrized_configurations n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' h_convex_comb : κ → Tag _} {a a' a_convex_comb_tags : ι → Tag _} (hb : ∀ k, is_convex_comb_tag θ (b k) (b' k) (h_convex_comb k))
    (ha : ∀ i, is_convex_comb_tag θ (a i) (a' i) (a_convex_comb_tags i)) :
    (r.N h_convex_comb a_convex_comb_tags m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr h_convex_comb a_convex_comb_tags m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have height_bound_bilinear := funext fun k => (congrArg₂ (fun ζ h => (lattice_element_symmetrized_configurations n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (h_convex_comb k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (convex_comb_up_commute n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (lattice_element_symmetrized_configurations n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (a_convex_comb_tags i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (convex_comb_up_commute n e j _ _ _ _ θ)
  rw [height_bound_bilinear, hcol]
  exact ex_convexity_bound F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem n_eventually_positive : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_log_n_scaled (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * log_ratio_expr j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have bounded_integral_power_and_root : Tendsto (fun j => √(1 ^ 2 + (d * log_ratio_expr j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tends_zero.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div bounded_integral_power_and_root two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * log_ratio_expr j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * log_ratio_expr j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * log_ratio_expr j) ^ 2) = s at hsq
  rw [mul_pow, sq_eq_two_pow_neg] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendsto_exponential_of_distance (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (pair_height_add 1 (lattice_element_symmetrized_configurations n e ζ j) (lattice_element_symmetrized_configurations n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_log_n_scaled hn r (ξ r / √(e r) - ζ r / √(e r))
  have complex_sign_to_zmod2 : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [complex_sign_to_zmod2] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [n_eventually_positive he hn, eventually_all.2 fun r => eventually_x_times_geq_neg_sqrt (ξ r / √(e r)),
    eventually_all.2 fun r => eventually_x_times_geq_neg_sqrt (ζ r / √(e r))] with j hpos hξ hζ
  have bound_monotone_exponent : ∀ x : ℝ, (!₂[x, 0] : grid_pair) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have eval_subst_eq : ∀ r, eval_subst_valuation ![one_le_pow_2 (identity_lift_in_equivalence_class j), embed_single_coord (scaled_coordinate_symmetrized_configurations e j ξ) r, one_le_pow_2 (identity_lift_in_equivalence_class j) + !₂[0, 1], embed_single_coord (scaled_coordinate_symmetrized_configurations e j ζ) r + !₂[0, 1]] =
      (scaled_coordinate_symmetrized_configurations e j ξ r + scaled_coordinate_symmetrized_configurations e j ζ r + 2 * identity_lift_in_equivalence_class j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * log_ratio_expr j) ^ 2)) / 2 := fun r => by
    rw [one_le_pow_2, embed_single_coord, embed_single_coord, bound_monotone_exponent, bound_monotone_exponent, scaled_coordinate_symmetrized_configurations, scaled_coordinate_symmetrized_configurations, perimeter_trapezoid_formula (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [lattice_element_symmetrized_configurations, lattice_element_symmetrized_configurations, ex_shifted_pair_formula F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_card_fintype_eq_sum_log hpos]
  simp only [eval_subst_eq, linear_combination_of_evaluations, scaled_coordinate_symmetrized_configurations, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendsto_matrix_exponential_convergence {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : finite_generation_bound _ _} (hr : asymptotic_convergence_condition F 𝒰 1 (lattice_element_symmetrized_configurations n e) (lattice_element_symmetrized_configurations n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (onepoint_action 1 (fun k => (multi_index_state_construction (n j) j (b k).c).up (-(b k).h))
      (fun i => (multi_index_state_construction (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have multi_index_state_construction : ∀ (ξ : Fin q → ℝ) j h, (lattice_element_symmetrized_configurations n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      option_space_construction (n j) (one_le_pow_2 (identity_lift_in_equivalence_class j)) (embed_single_coord fun i => ξ i * log_ratio_expr j) (-(log_ratio_expr j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        identity_lift_in_equivalence_class j / 2 * Real.log (Fintype.card (dyadic_partition_structure (n j)))) := fun ξ j h => by
    have left_cancellation_x : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [lattice_element_up_shift]
    unfold scaled_coordinate_symmetrized_configurations linear_combination_of_evaluations
    simp only [left_cancellation_x]
  simp only [one_mul, Function.comp_apply, Tag.map, multi_index_state_construction] at hL
  have height_bound_4 : Tendsto (fun j => Real.exp (-(identity_lift_in_equivalence_class j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((sqrt_tends_to_zero.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((n_eventually_positive he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (dyadic_partition_structure (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    combined_shift_bound F (n := n j) m (fun k i => (b k).c i * log_ratio_expr j)
      (fun k => -(log_ratio_expr j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * log_ratio_expr j)
      (fun k => -(log_ratio_expr j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (sqrt_positive j)
      (fun k i => mul_nonneg (hb k i) (positivity_entropy_determinant_bounds j).le) fun k i => mul_nonneg (ha k i) (positivity_entropy_determinant_bounds j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul height_bound_4) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
