import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.etale_subring_valuation

section polynomial_data_structure
variable {A : Type} [Ring A]

theorem orthogonal_idempotent_sum_mul {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0) (a : ℕ → A)
    (j : ℕ) : (∑ k ∈ Finset.range (n + 1), a k * q k) * q j = a j * q j := by
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, o, if_pos rfl]
  · exact fun k _ h => by rw [mul_assoc, o, if_neg h, mul_zero]
  · exact fun h => by rw [z j (by simpa using h), mul_zero]

theorem orthogonal_sum_product_expansion {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0)
    (a b c : ℕ → A) : (∑ k ∈ Finset.range (n + 1), a k * q k) * ∑ k ∈ Finset.range (n + 1), q k * b k * c k =
      ∑ k ∈ Finset.range (n + 1), a k * q k * b k * c k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← mul_assoc, orthogonal_idempotent_sum_mul o z]

structure Or (p F : A) : Prop where
  predicate_pullback_along_sigma : p * F = 0
  embed_two_var_poly : F * p = 0
  pp : p * p = p
  power_series_fraction_ring : F * F = F

theorem greedy_orthogonal_outside {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (k : ℕ) : Or (q k) (∑ j ∈ Finset.range k, q j) := by
  have a : ∀ k, q k * ∑ j ∈ Finset.range k, q j = 0 := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne']
  have b : ∀ k, (∑ j ∈ Finset.range k, q j) * q k = 0 := fun k => by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne]
  have c : ∀ k, q k * q k = q k := fun k => by rw [o, if_pos rfl]
  refine ⟨a k, b k, c k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, mul_add, mul_add, ih, a, b, c, add_zero, zero_add]

structure triple_absorption (G P F : A) : Prop where
  GP : G * P = P
  nonvanishing_on_nonzero_polys : P * G = G
  FG : F * G = F
  valuation_height_framework : G * F = G

theorem main_existence_theorem_homogeneous_approximation_4 {p F r P G G₁ : A} (a : Or p F) (b : Or r P) (g : triple_absorption G P F) (g₁ : triple_absorption G₁ (P + r) (F + p)) :
    p * G₁ = p ∧ F * G₁ = F ∧ r * G₁ = (1 - P) * G₁ ∧ p * (1 - G) * r * G₁ * p = p ∧ r * G₁ * p * (1 - G) * r = r := by
  have h1 : p * G₁ = p := by
    have := congrArg (p * ·) g₁.FG
    simpa only [← mul_assoc, mul_add, a.predicate_pullback_along_sigma, a.pp, zero_add] using this
  have h2 : F * G₁ = F := by linear_combination (norm := noncomm_ring) g₁.FG - h1
  have h3 : r * G₁ = (1 - P) * G₁ := by linear_combination (norm := noncomm_ring) g₁.nonvanishing_on_nonzero_polys
  have h4 : G * G₁ = G := by rw [← g.valuation_height_framework, mul_assoc, h2]
  have h5 : G * p = 0 := by rw [← g.valuation_height_framework, mul_assoc, a.embed_two_var_poly, mul_zero]
  have reduction_coordinate_height_dichotomy : G₁ * r = r := by
    have := congrArg (· * r) g₁.GP
    simpa only [mul_assoc, add_mul, b.embed_two_var_poly, b.pp, zero_add] using this
  have h7 : G₁ * P = P := by linear_combination (norm := noncomm_ring) g₁.GP - reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : G₁ * G = G := by rw [← g.nonvanishing_on_nonzero_polys, ← mul_assoc, h7]
  have h_sub_ne_zero : r * G = 0 := by rw [← g.nonvanishing_on_nonzero_polys, ← mul_assoc, b.predicate_pullback_along_sigma, zero_mul]
  have nat_index_eq : (1 - G) * r * G₁ = G₁ - G := by
    linear_combination (norm := noncomm_ring) (1 - G) * h3 + g.GP * G₁ - h4
  have pair_two_eq_add : G₁ * p * (1 - G) = G₁ - G := by
    linear_combination (norm := noncomm_ring) g₁.valuation_height_framework * (1 - G) + G₁ * g.FG - z_sub_x_ne_zero
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) p * nat_index_eq * p + h1 * p - p * h5 + a.pp
  · linear_combination (norm := noncomm_ring) r * pair_two_eq_add * r + r * reduction_coordinate_height_dichotomy - h_sub_ne_zero * r + b.pp
end polynomial_data_structure

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {s : B} {i j : ℕ} {f g : B → A}

def big_o_power (s : B) (j : ℕ) (f : B → A) : Prop := f =O[𝓝 s] fun t => ‖t - s‖ ^ j

omit [NormedSpace ℂ B]
theorem big_o_zero_const (c : A) : big_o_power s 0 fun _ => c := by
  simp only [big_o_power, pow_zero]
  exact isBigO_const_const _ one_ne_zero _
theorem big_o_power.mul (a : big_o_power s i f) (b : big_o_power s j g) : big_o_power s (i + j) fun t => f t * g t :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem big_o_power.epsilon_closure (c : A) (b : big_o_power s j g) : big_o_power s j fun t => c * g t := by simpa only [zero_add] using (big_o_zero_const c).mul b
theorem big_o_power.approximation_from_matrix_structure_homogeneous_approximation_4 (b : big_o_power s j g) (c : A) : big_o_power s j fun t => g t * c := b.mul (big_o_zero_const c)
theorem big_o_power.add (a : big_o_power s j f) (b : big_o_power s j g) : big_o_power s j fun t => f t + g t := IsBigO.add a b
theorem big_o_power.sub_2 (a : big_o_power s j f) (b : big_o_power s j g) : big_o_power s j fun t => f t - g t := IsBigO.sub a b
theorem big_o_power.int_neg_primrec (a : big_o_power s j f) : big_o_power s j fun t => -f t := IsBigO.neg_left a
theorem big_o_power.star (a : big_o_power s j f) : big_o_power s j fun t => star (f t) :=
  ((IsBigO.norm_left a).congr_left fun t => (norm_star (f t)).symm).of_norm_left
theorem big_o_power.alg_indep_elim (a : big_o_power s (j + 1) f) : big_o_power s j f :=
  IsBigO.trans a ((isLittleO_norm_pow_norm_pow j.lt_succ_self).comp_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)).isBigO
theorem big_o_power.ev (a : big_o_power s j f) (h : ∀ᶠ t in 𝓝 s, g t = f t) : big_o_power s j g := IsBigO.congr' a (EventuallyEq.symm h) .rfl
theorem big_o_power.eq (a : big_o_power s j f) (h : ∀ t, g t = f t) : big_o_power s j g := a.ev (.of_forall h)
theorem big_o_power.G_sum {S : Finset ℕ} {f : ℕ → B → A} (h : ∀ k ∈ S, big_o_power s j (f k)) : big_o_power s j fun t => ∑ k ∈ S, f k t :=
  (IsBigO.sum h).congr_left fun _ => by simp only [Finset.sum_apply]
theorem vanishes_one_of_bigO (h : f =O[𝓝 s] fun t => t - s) : big_o_power s 1 f := h.norm_right.congr_right fun _ => (pow_one _).symm
theorem big_o_power.bound (a : big_o_power s j f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ‖f t‖ ≤ C * ‖t - s‖ ^ j := by
  obtain ⟨c, c0, h⟩ := IsBigO.exists_nonneg a
  exact ⟨c, c0, h.bound.mono fun t h => by rwa [norm_pow, norm_norm] at h⟩

theorem product_upper_set (σ : A) (a : big_o_power s 2 fun t => f t - g t) (b : big_o_power s 1 g) :
    big_o_power s 3 fun t => σ * star (f t) * σ * f t - σ * star (g t) * σ * g t :=
  have c : big_o_power s 1 f := (a.alg_indep_elim.add b).eq fun _ => (sub_add_cancel _ _).symm
  ((((a.star.epsilon_closure σ).approximation_from_matrix_structure_homogeneous_approximation_4 σ).mul c).add (((b.star.epsilon_closure σ).approximation_from_matrix_structure_homogeneous_approximation_4 σ).mul a)).eq fun t => by rw [star_sub]; noncomm_ring

theorem term {p F σ : A} {τ G P : B → A} (o : Or p F) (sp : star p = p) (sF : star F = F) (d_tau_bound_inequality : σ * σ = 1) (cp : σ * p = p * σ)
    (cF : σ * F = F * σ) (c1 : ∀ t, σ * τ t = -(τ t * σ)) (c2 : ∀ t, σ * star (τ t) = -(star (τ t) * σ))
    (matrix_divisibility_implies_subspace_preservation : ∀ t, F * star (τ t) * p = star (τ t) * p)
    (e : ∀ᶠ t in 𝓝 s, p * g t = p ∧ F * g t = 0 ∧ G t * P t = P t ∧ P t * G t = G t ∧ P t * P t = P t ∧ star (P t) * σ = σ * P t)
    (h_theta_prod_id : big_o_power s 1 τ) (tau_f_in_valuation_ring : big_o_power s 2 fun t => g t - p - τ t * p) (h_coeff_bound_5 : big_o_power s 2 fun t => G t - F - (1 - F) * τ t * F)
    (h_is_pull_family_5 : big_o_power s 1 fun t => P t - F) :
    big_o_power s 3 fun t => σ * star (g t) * σ * (1 - P t) * g t - (p + p * τ t * star (τ t) * p - p * star (τ t) * τ t * p) := by
  have option_elim_int : big_o_power s 1 fun t => g t - p := (tau_f_in_valuation_ring.alg_indep_elim.add (h_theta_prod_id.approximation_from_matrix_structure_homogeneous_approximation_4 p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_gamma_bound_8 : big_o_power s 1 fun t => G t - F := (h_coeff_bound_5.alg_indep_elim.add ((h_theta_prod_id.epsilon_closure (1 - F)).approximation_from_matrix_structure_homogeneous_approximation_4 F)).eq fun _ => (sub_add_cancel _ _).symm
  have approx_zero_diophantine_approximation_main_3 : big_o_power s 0 g := (option_elim_int.alg_indep_elim.add (big_o_zero_const p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_theta_product_2 : big_o_power s 1 fun t => P t * g t := (h_is_pull_family_5.mul approx_zero_diophantine_approximation_main_3).ev (e.mono fun t h => by rw [sub_mul, h.2.1, sub_zero])
  have ring_int_embedding : σ * F * σ = F := by rw [cF, mul_assoc, d_tau_bound_inequality, mul_one]
  have aeval_ring_hom_transcendence_composite_result : σ * p * σ = p := by rw [cp, mul_assoc, d_tau_bound_inequality, mul_one]
  have h_alg_transfer := (h_gamma_bound_8.star.epsilon_closure σ).approximation_from_matrix_structure_homogeneous_approximation_4 σ
  have h_theta_product : big_o_power s 2 fun t => P t * g t - -(star (τ t) * p) :=
    ((((((h_coeff_bound_5.star.epsilon_closure σ).approximation_from_matrix_structure_homogeneous_approximation_4 σ).approximation_from_matrix_structure_homogeneous_approximation_4 p).add (h_alg_transfer.mul option_elim_int)).sub_2 (h_alg_transfer.mul h_theta_product_2)).add (h_gamma_bound_8.mul h_theta_product_2)).ev (e.mono fun t h => by
      obtain ⟨-, h2, h3, h4, -, reduction_coordinate_height_dichotomy⟩ := h
      have choice_I2_lower_bound : σ * (F * (star (τ t) * (1 - F))) * σ * p = -(star (τ t) * p) := by
        linear_combination (norm := noncomm_ring) σ * F * star (τ t) * (1 - F) * cp - σ * F * star (τ t) * o.embed_two_var_poly * σ
          + σ * matrix_divisibility_implies_subspace_preservation t * σ + c2 t * p * σ - star (τ t) * aeval_ring_hom_transcendence_composite_result
      have choice_alpha_exponential_bound : star (G t) * σ * g t = star (G t) * σ * (P t * g t) := by
        rw [← mul_assoc, mul_assoc (star (G t)) σ (P t), ← reduction_coordinate_height_dichotomy, ← mul_assoc, ← star_mul, h4]
      have choice_lower_bound : σ * F * σ * g t = 0 := by rw [ring_int_embedding, h2]
      have choice_K_times_bound_choice_cardinality_bounds_2 : σ * F * σ * (P t * g t) = F * (P t * g t) := by rw [ring_int_embedding]
      have choice_n0_cubic_bound : G t * (P t * g t) = P t * g t := by rw [← mul_assoc, h3]
      simp only [star_sub, star_mul, star_one, sF]
      linear_combination (norm := noncomm_ring) choice_I2_lower_bound - σ * choice_alpha_exponential_bound + choice_lower_bound - choice_K_times_bound_choice_cardinality_bounds_2 - choice_n0_cubic_bound)
  refine ((product_upper_set σ tau_f_in_valuation_ring (h_theta_prod_id.approximation_from_matrix_structure_homogeneous_approximation_4 p)).sub_2 (product_upper_set σ h_theta_product (h_theta_prod_id.star.approximation_from_matrix_structure_homogeneous_approximation_4 p).int_neg_primrec)).ev (e.mono fun t h => ?_)
  obtain ⟨h1, -, -, -, h5, reduction_coordinate_height_dichotomy⟩ := h
  have h_coeff_eq_13 : star (g t) * p = p := by simpa only [star_mul, sp] using congrArg star h1
  have nat_index_eq : σ * p * σ * g t = p := by rw [aeval_ring_hom_transcendence_composite_result, h1]
  have pair_two_eq_add : σ * star (g t) * σ * p = p := by
    linear_combination (norm := noncomm_ring) σ * star (g t) * cp + σ * h_coeff_eq_13 * σ + aeval_ring_hom_transcendence_composite_result
  have pair_three_eq_mul : σ * p * σ * p = p := by rw [aeval_ring_hom_transcendence_composite_result, o.pp]
  have j_cusp_form_discriminant_decay : σ * p * star (τ t) * σ = -(p * star (τ t)) := by
    linear_combination (norm := noncomm_ring) σ * p * c2 t - aeval_ring_hom_transcendence_composite_result * star (τ t)
  have h_main_implication : σ * p * τ t * σ = -(p * τ t) := by linear_combination (norm := noncomm_ring) σ * p * c1 t - aeval_ring_hom_transcendence_composite_result * τ t
  have commutator_prop_imp : star (P t) * σ * P t = σ * P t := by rw [reduction_coordinate_height_dichotomy, mul_assoc, h5]
  simp only [star_sub, star_mul, star_neg, star_star, sp]
  linear_combination (norm := noncomm_ring) nat_index_eq + pair_two_eq_add - pair_three_eq_mul + j_cusp_form_discriminant_decay * τ t * p + σ * star (g t) * commutator_prop_imp * g t - h_main_implication * star (τ t) * p

theorem inv_2 {E H K : B → A} (h_gamma_bound_9 : big_o_power s 2 E) (h_theta_prod : big_o_power s 3 fun t => H t - (1 + E t)) (e : ∀ᶠ t in 𝓝 s, K t * H t = 1) :
    big_o_power s 3 fun t => K t - (1 - E t) := by
  have one_le_I1 : big_o_power s 1 fun t => 1 - H t := (h_theta_prod.alg_indep_elim.add h_gamma_bound_9).alg_indep_elim.int_neg_primrec.eq fun t => by noncomm_ring
  have z : Tendsto (fun t : B => ‖t - s‖ ^ 1) (𝓝 s) (𝓝 0) := by
    simpa only [pow_one] using tendsto_norm_sub_self s
  have l := (tendsto_zero_iff_norm_tendsto_zero.1 (IsBigO.trans_tendsto one_le_I1 z)).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have sqrt_N0_kappa_times_o_plus_T_pow : big_o_power s 0 K := IsBigO.of_bound (2 * ‖(1 : A)‖) ((e.and l).mono fun t h => by
    have a : K t = K t * (1 - H t) + 1 := by linear_combination (norm := noncomm_ring) h.1
    have b := (norm_add_le (K t * (1 - H t)) 1).trans (add_le_add_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))) _)
    rw [← a] at b
    rw [pow_zero, norm_one (α := ℝ), mul_one]
    linarith)
  have one_le_Co_choice_cardinality_bounds_2 : big_o_power s (0 + 3) _ := sqrt_N0_kappa_times_o_plus_T_pow.mul ((h_gamma_bound_9.mul h_gamma_bound_9).alg_indep_elim.sub_2 (h_theta_prod.mul ((big_o_zero_const 1).sub_2 h_gamma_bound_9.alg_indep_elim.alg_indep_elim)))
  exact one_le_Co_choice_cardinality_bounds_2.ev (e.mono fun t h => by linear_combination (norm := noncomm_ring) h * (1 - E t))

variable [NormedSpace ℂ B]
theorem linear_map_vanishes_order1 [FiniteDimensional ℂ B] (θ : B →ₗ[ℂ] A) : big_o_power s 1 fun t => θ (t - s) :=
  vanishes_one_of_bigO ((LinearMap.toContinuousLinearMap θ).isBigO_sub _ s)
theorem taylor_remainder_order2 (d : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t) (d' : DifferentiableAt ℂ (fderiv ℂ f) s) :
    big_o_power s 2 fun t => f t - f s - fderiv ℂ f s (t - s) := by
  obtain ⟨c, c0, h⟩ := d'.isBigO_sub.exists_nonneg
  obtain ⟨r, poly_f, hr⟩ := Metric.eventually_nhds_iff_ball.1 (d.and h.bound)
  refine IsBigO.of_bound c (mem_of_superset (ball_mem_nhds s poly_f) fun t ht => ?_)
  have sub : closedBall s ‖t - s‖ ⊆ ball s r := closedBall_subset_ball (mem_ball_iff_norm.1 ht)
  have := (convex_closedBall s ‖t - s‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (f := f) (φ := fderiv ℂ f s)
    (C := c * ‖t - s‖) (fun x hx => (hr x (sub hx)).1)
    (fun x hx => (hr x (sub hx)).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) c0))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [Set.mem_setOf_eq, norm_pow, norm_norm, pow_two, ← mul_assoc]

end ideal_saturation_main_theorems.spectral_sl2_analytic.etale_subring_valuation
