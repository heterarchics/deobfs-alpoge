import Proofs.growth_bound_predicates_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_analytic_approximation
open MvPolynomial Matrix fast_growing_bounds_algebraic.gl_scaling_invariance Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

theorem span_inclusion {ι : Type} {x : ℝ} (h : x ≠ 0) (t : Finset ι) (f : ι → ℤ) : ∏ i ∈ t, x ^ f i = x ^ ∑ i ∈ t, f i := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t n ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem trace_JAJA (γ : Fin a → ℤ) (M : Matrix (Fin a) (Fin a) ℕ) {z : V a} (h : z ∈ subspace_data_structure ρ a) :
    ∏ j, ‖mono M z j‖ ^ γ j = ∏ i, ‖z i‖ ^ (γ ᵥ* M.map (Nat.cast : ℕ → ℤ)) i := by
  simp only [mono, norm_prod, norm_pow, ← Finset.prod_zpow]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_congr rfl fun j _ => by rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]; rfl).trans
    (span_inclusion (norm_ne_zero_iff.2 (h i).1) _ fun j => γ j * M.map (Nat.cast : ℕ → ℤ) j i)
theorem polynomial_nat_bounded_by_power {δ : Fin a → ℤ} {N : ℕ} (p : 0 ≤ δ) (l : ∀ i, |δ i| ≤ N) {z : V a} (h : z ∈ subspace_data_structure 2 a) : ∏ i, ‖z i‖ ^ δ i ≤ ((2 ^ N) ^ a : ℕ) :=
  (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ) ^ N) (fun _ _ => by positivity) fun i _ => (zpow_le_zpow_left₀ (p i) (norm_nonneg _) (h i).2.le).trans
    ((zpow_le_zpow_right₀ one_le_two ((le_abs_self _).trans (l i))).trans_eq (_root_.zpow_natCast _ _))).trans_eq (by simp)
theorem base_case_zero_index {M : Matrix (Fin a) (Fin a) ℕ} {b : ℕ} (l : ∀ i j, M i j ≤ b) (e : b * a ≤ R) (p : (1 : ℝ) ≤ R) :
    MapsTo (mono M) (subspace_data_structure (1 + 1 / R) a) (subspace_data_structure 800 a) := fun z h j => ⟨Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h i).1, by
  have o : (1 : ℝ) ≤ 1 + 1 / R := le_add_of_nonneg_right (by positivity)
  calc ‖mono M z j‖ ≤ ∏ _i : Fin a, (1 + 1 / R : ℝ) ^ b := (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) (h i).2.le _).trans (pow_le_pow_right₀ o (l j i))))
    _ ≤ (1 + 1 / R : ℝ) ^ R := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]; exact pow_le_pow_right₀ o e
    _ ≤ Real.exp (1 / R) ^ R := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / R : ℝ)]) _
    _ < 800 := by rw [← Real.exp_nat_mul, mul_one_div_cancel (by linarith)]; linarith [Real.exp_one_lt_three]⟩
theorem mem_open_map_mul {T D : V a → ℂ} {U : Set (V a)} {B : ℝ} {u z : V a} (t : AnalyticOnNhd ℂ T U) (d : AnalyticOnNhd ℂ D U) (t0 : ∀ x ∈ U, T x ≠ 0)
    (d0 : ∀ x ∈ U, D x ≠ 0) (b : (∀ x ∈ U, ‖D x / T x‖ ≤ B) ∨ ∀ x ∈ U, ‖T x / D x‖ ≤ B) (hu : u ∈ U) (hz : z ∈ U)
    (o : ∀ q : V a → ℂ, AnalyticOnNhd ℂ q U → (∀ x ∈ U, ‖q x‖ ≤ B) → ‖q u - q z‖ < 1 / 2) (n : ‖T z‖ ≤ ‖T z - D z‖) : T u ≠ D u := fun e => by
  rcases b with b | b
  · have := o _ (fun x hx => (d x hx).fun_div (t x hx) (t0 x hx)) b
    have p := norm_pos_iff.2 (t0 z hz)
    rw [e, div_self (d0 u hu), one_sub_div (t0 z hz), norm_div, div_lt_iff₀ p] at this
    linarith
  · have := o _ (fun x hx => (t x hx).fun_div (d x hx) (d0 x hx)) b
    have p := norm_sub_le (T z) (T z - D z)
    rw [e, div_self (d0 u hu), one_sub_div (d0 z hz), norm_div, div_lt_iff₀ (norm_pos_iff.2 (d0 z hz)), norm_sub_rev] at this
    rw [sub_sub_cancel] at p
    linarith
theorem evaluate_group_homomorphism_at_point {γ : Fin a → ℤ} {M : Matrix (Fin a) (Fin a) ℕ} {x y : ℕ} (g : ∀ j, |γ j| ≤ x) (m : ∀ i j, M i j ≤ y) (j : Fin a) :
    |(γ ᵥ* M.map (Nat.cast : ℕ → ℤ)) j| ≤ (a * (x * y) : ℕ) := (Finset.abs_sum_le_sum_abs (fun t => γ t * (M t j : ℤ)) Finset.univ).trans
  ((Finset.sum_le_card_nsmul _ _ ((x : ℤ) * y) fun t _ => (abs_mul _ _).trans_le (mul_le_mul (g t)
    ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (m t j))) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp))
theorem cons_bit {κ : Type} {𝒜 : ℤˣ × Fin k → Finset κ} {x : ℕ} (c : ∀ o, (𝒜 o).card ≤ x) : Fintype.card (Σ o, 𝒜 o) ≤ 2 * k * x := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_card_nsmul _ _ _ fun o _ => (Fintype.card_coe _).trans_le (c o)).trans_eq (by simp)
theorem neg_units_bounded (e : ℤˣ) {x : ℕ} (h : 65536 ≤ x) : |-(e : ℤ)| ≤ x := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp only [Units.val_neg, Units.val_one, abs_neg, abs_one] <;> omega
theorem drop_prefix_x (x : V (a + 1)) : AnalyticAt ℂ (Fin.tail : V (a + 1) → V a) x := iInf_mem_x.2 fun i => probability_x i.succ x
theorem small_nats_distinct_mod_p_private {f : V (a + 1) → ℂ} {x : V (a + 1)} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => (Fin.cons (f y) (Fin.tail y) : V (a + 1))) x := iInf_mem_x.2 (Fin.cases h fun i => probability_x i.succ x)
theorem psi_alpha (e : ℤˣ) (w : ℂ) : (w ^ (e : ℤ)) ^ (e : ℤ) = w := by rcases Int.units_eq_one_or e with rfl | rfl <;> simp
def coefficient_true_branch (f : V a → V k) (i : Fin k) (e : ℤˣ) (y : V (a + 1)) : V (a + 1) := Fin.cons (f (Fin.tail y) i + y 0 ^ (e : ℤ)) (Fin.tail y)
namespace H
variable (h : H ζ F R) {f : V a → V k} (p : is_good_map ζ (F^[4] R) 1000 f)
include h p
theorem a_le_t_minus_invR_times_J : a + 1 ≤ F^[5] R := h.approx_star (ad (j := 0) (h.tower_one_lower_bound 4) p.1 (ring_hom_agreement_on_vanishing_elements (h.tower_one_lower_bound 4) (by decide)))
theorem rational_positivity_result (i : Fin k) (e : ℤˣ) : big_bruhat_decomposition_data ζ (F^[22] R) 1000 (coefficient_true_branch f i e) := by
  have n : ∀ y : V (a + 1), Fin.tail y ∈ subspace_data_structure 1000 a → AnalyticAt ℂ (fun y : V (a + 1) => f (Fin.tail y) i) y := fun y t =>
    (iInf_mem_x.1 (h.analytic p _ t) i).comp (drop_prefix_x y)
  have n1 : AnalyticOnNhd ℂ (coefficient_true_branch f i e) (subspace_data_structure 1000 (a + 1)) := fun y t => small_nats_distinct_mod_p_private ((n y fun j => t j.succ).add ((probability_x 0 y).zpow (t 0).1))
  have l1 := ((h.on h.ord 5 _ (h.a_le_t_minus_invR_times_J p)).1 1 1000 (fun i j => le_trans (by rw [one_apply]; split_ifs <;> decide) (h.tower_one_lower_bound 5)) (by simp)).1
  rw [show mono (1 : Matrix (Fin (a + 1)) _ ℕ) = id from funext₂ fun w j => by simp [mono, one_apply]] at l1
  have choice_q_H_pi_bound := h.scaling_factor_existence l1 (h.le p.1) Fin.tail (fun i => X none - X (some i.succ)) (fun y _ => drop_prefix_x y) (fun _ => radius_monotone (subtraction_step (variable_radius_two _) (variable_radius_two _)) (by decide))
    fun x _ i => by simp [box_sum_over_finite_set, Fin.tail]
  have m_divisible_by_three := (h.on h.cmp 10 _ _ _ _ (h.homogenize_with_none p)).2.2.1 _ _ _ choice_q_H_pi_bound fun y t j => t j.succ
  have choice_cp_log_q_bound := (h.on h.cmp 14 _ _ _ _ (h.homogenize_with_none l1)).2.2.2.1 _ _ m_divisible_by_three
  refine ⟨h.scaling_factor_existence choice_cp_log_q_bound (h.le (h.a_le_t_minus_invR_times_J p)) _ (Fin.cons (if e = 1 then X none - X (some (Fin.natAdd _ i)) - X (some (Fin.castAdd _ 0)) else
    (X none - X (some (Fin.natAdd _ i))) * X (some (Fin.castAdd _ 0)) - 1) fun j => X none - X (some (Fin.castAdd _ j.succ))) n1
    (Fin.cases ?a fun _ => radius_monotone (subtraction_step (variable_radius_two _) (variable_radius_two _)) (by decide)) fun x t => Fin.cases ?b fun j => by simp [box_sum_over_finite_set, coefficient_true_branch, Fin.tail], fun x t => ?c⟩
  case a =>
    rw [Fin.cons_zero]
    split_ifs
    exacts [radius_monotone (subtraction_step (subtraction_step (variable_radius_two _) (variable_radius_two _)) (variable_radius_two _)) (by decide), radius_monotone (subtraction_step (mul_variable_step (subtraction_step (variable_radius_two _) (variable_radius_two _)) _) base_case_polynomial) (by decide)]
  case b =>
    rcases Int.units_eq_one_or e with rfl | rfl
    · simp only [box_sum_over_finite_set, coefficient_true_branch, Fin.cons_zero, if_true, map_sub, aeval_X, Option.elim, Fin.append_left, Fin.append_right]
      simp
    · simp only [box_sum_over_finite_set, coefficient_true_branch, Fin.cons_zero, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), map_sub, map_mul, map_one, aeval_X, Option.elim,
        Fin.append_left, Fin.append_right]
      simp [(t 0).1]
  case c =>
    have shift_two := small_nats_distinct_mod_p_private (((probability_x 0 (coefficient_true_branch f i e x)).sub (n (coefficient_true_branch f i e x) fun j => t j.succ)).zpow (n := e) (by simpa [coefficient_true_branch] using zpow_ne_zero _ (t 0).1))
    have := fderiv_comp x shift_two.differentiableAt (n1 x t).differentiableAt
    rw [show (_ ∘ coefficient_true_branch f i e) = id from funext fun y => by simp [coefficient_true_branch, psi_alpha], fderiv_id] at this
    exact fun u v e => (DFunLike.congr_fun this u).trans ((congrArg _ e).trans (DFunLike.congr_fun this v).symm)
theorem gen (q : ∀ x ∈ subspace_data_structure 1000 a, Function.Injective (f x)) (T : Set (Fin k)) : auxiliary_structure_for_height_bound ζ (F^[30] R)
    {y : V (a + 1) | Fin.tail y ∈ monotone_predicate_le a ∧ ∃ i, y 0 ≠ f (Fin.tail y) i ∧ ∀ l ∈ T, ‖y 0 - f (Fin.tail y) i‖ ≤ ‖y 0 - f (Fin.tail y) l‖}
    fun a' ψ => ∀ w ∈ subspace_data_structure 1000 a', Fin.tail (ψ w) ∈ subspace_data_structure 1000 a ∧ ∀ l ∈ T, ψ w 0 ≠ f (Fin.tail (ψ w)) l := by
  have n : ∀ i l, AnalyticOnNhd ℂ (fun x => f x l - f x i) (subspace_data_structure 1000 a) := fun i l x t => (iInf_mem_x.1 (h.analytic p _ t) l).sub (iInf_mem_x.1 (h.analytic p _ t) i)
  have z : ∀ i l, l ≠ i → ∀ x ∈ subspace_data_structure 1000 a, f x l - f x i ≠ 0 := fun i l e x t => sub_ne_zero.2 ((q x t).ne e)
  have : ∀ i l, ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ F^[11] R) ∧ (l ≠ i → ∀ x ∈ subspace_data_structure 800 a,
      ‖f x l - f x i‖ ≤ F^[11] R * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ F^[11] R * ‖f x l - f x i‖) := fun i l => by
    by_cases e : l = i
    · exact ⟨0, fun _ => abs_zero.trans_le (Nat.cast_nonneg _), fun t => (t e).elim⟩
    · exact (h.on h.unit 8 a (h.le p.1) _ (n i l) (component_x (h.scaling_factor_existence p p.2.1 (fun x l => f x l - f x i) (fun l => X none - (X (some l) - X (some i)))
        (fun x t => iInf_mem_x.2 fun l => n i l x t) (fun _ => radius_monotone (subtraction_step (variable_radius_two _) (subtraction_step (variable_radius_two _) (variable_radius_two _))) (by decide)) fun x _ l => by simp [box_sum_over_finite_set]) l)
        (z i l e)).imp fun _ t => ⟨t.1, fun _ => t.2⟩
  choose α h_alpha_le_one h_max_image using this
  have h_gamma_lt : ∀ (e : ℤˣ) i l j, |(Fin.cons (-e) (α i l) : Fin (a + 1) → ℤ) j| ≤ F^[11] R := fun e i l => Fin.cases (neg_units_bounded e (h.tower_one_lower_bound 11)) (h_alpha_le_one i l)
  choose 𝒜 c1 c2 abs_le_one_cases using fun o : ℤˣ × Fin k => (h.on h.ord 11 _ (h.le (h.a_le_t_minus_invR_times_J p))).2
    (Finset.univ.image fun l => (Fin.cons (-o.1) (α o.2 l) : Fin (a + 1) → ℤ)) (Finset.card_image_le.trans ((Finset.card_fin k).trans_le (h.le p.2.1)))
    fun γ t => by obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 t; exact h_gamma_lt _ _ l
  have b := h.tower_one_lower_bound 12
  have a2 : a + 1 ≤ F^[12] R := h.le (h.a_le_t_minus_invR_times_J p)
  have a3 : F^[11] R ≤ F^[12] R := h.le le_rfl
  have m : ∀ o, ∀ M ∈ 𝒜 o, MapsTo (mono M) (subspace_data_structure (1 + 1 / F^[13] R) (a + 1)) (subspace_data_structure 800 (a + 1)) := fun o M t =>
    base_case_zero_index (c2 o M t).1 (h.approx_star (filter_mul_step (j := 0) b le_rfl a2)) (h.to_nat_primrec 13)
  have countable_mv_polynomial : ∀ o, ∀ M ∈ 𝒜 o, big_bruhat_decomposition_data ζ (F^[13] R) (1 + 1 / F^[13] R) (mono M) := fun o M t => (h.on h.ord 12 _ a2).1 M _ (c2 o M t).1 (c2 o M t).2.1
  have t8 : ∀ a, subspace_data_structure 800 a ⊆ subspace_data_structure 1000 a := fun _ => ball_subset_of_radius_le (by norm_num)
  refine h.bind_2 (j := 26) (ι := Σ o, 𝒜 o) (h.approx_star (le_trans (cons_bit c1) (filter_mul_step b (filter_mul_step (j := 0) b (ring_hom_agreement_on_vanishing_elements b (a := 2) (by decide)) (h.le p.2.1)) (base_three_property_automorphism_valuation_transfer le_rfl))))
    (fun _ => a + 1) (fun o => coefficient_true_branch f o.1.2 o.1.1 ∘ mono o.2.1) (fun o => h.unit_conjugate (h.rational_positivity_result p _ _) (h.definable_x (countable_mv_polynomial _ _ o.2.2)) ((m _ _ o.2.2).mono_right (t8 _)))
    _ (fun _ => h.monotone_sub (h.lipschitz_approximation_2 (j := 13) (h.le a2)) subset_rfl fun _ _ t => t) fun y ⟨one_le_y_x, i, y2, h_zero_set_cover⟩ => ?b
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, ‖(y 0 - f (Fin.tail y) i) ^ (e : ℤ)‖ ≤ 1 := (le_total ‖y 0 - f (Fin.tail y) i‖ 1).elim
    (fun t => ⟨1, by simpa using t⟩) fun t => ⟨-1, by simpa using inv_le_one_of_one_le₀ t⟩
  obtain ⟨M, hM, w, hw, e1⟩ := abs_le_one_cases (e, i) (Fin.cons ((y 0 - f (Fin.tail y) i) ^ (e : ℤ)) (Fin.tail y))
    (Fin.cases ⟨zpow_ne_zero _ (sub_ne_zero.2 y2), he⟩ one_le_y_x)
  have m1 := m _ _ hM
  have double_poly_map : ∀ u ∈ subspace_data_structure (1 + 1 / F^[13] R) (a + 1), Fin.tail (mono M u) ∈ subspace_data_structure 800 a := fun u t j => m1 t j.succ
  refine ⟨⟨(e, i), M, hM⟩, w, hw, by simp [coefficient_true_branch, e1, psi_alpha], fun c ψ s o x hx e2 u hu => ⟨t8 _ (double_poly_map _ (s hu)), fun l hl g_inverse_lipschitz => ?_⟩⟩
  replace g_inverse_lipschitz : mono M (ψ u) 0 ^ (e : ℤ) = f (Fin.tail (mono M (ψ u))) l - f (Fin.tail (mono M (ψ u))) i := eq_sub_of_add_eq' g_inverse_lipschitz
  have t0 : ∀ u ∈ subspace_data_structure (1 + 1 / F^[13] R) (a + 1), mono M u 0 ^ (e : ℤ) ≠ 0 := fun u t => zpow_ne_zero _ (m1 t 0).1
  have li : l ≠ i := fun t => t0 _ (s hu) (by rw [g_inverse_lipschitz, t, sub_self])
  have matrix_M_is_positive := h.analytic (countable_mv_polynomial _ _ hM).1
  refine mem_open_map_mul (T := fun u => mono M u 0 ^ (e : ℤ)) (D := fun u => f (Fin.tail (mono M u)) l - f (Fin.tail (mono M u)) i)
    (fun v t => (iInf_mem_x.1 (matrix_M_is_positive v t) 0).zpow (m1 t 0).1) ((n i l).comp (fun v t => (drop_prefix_x _).comp (matrix_M_is_positive v t)) fun v t => t8 _ (double_poly_map v t)) t0
    (fun v t => z i l li _ (t8 _ (double_poly_map v t))) ?_ (s hu) (s (compact_in_large_ball hx)) (o u hu x (compact_in_large_ball hx)) (by simpa [e2, e1, psi_alpha] using h_zero_set_cover l hl) g_inverse_lipschitz
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (Fin.cons (-e) (α i l) : Fin (a + 1) → ℤ) ᵥ* M.map (Nat.cast : ℕ → ℤ) := ⟨_, rfl⟩
  obtain ⟨N, d1, d2⟩ : ∃ N : ℕ, (∀ j, |δ j| ≤ N) ∧ F^[11] R * (2 ^ N) ^ (a + 1) ≤ F^[13] R := ⟨_, hδ ▸ evaluate_group_homomorphism_at_point (h_gamma_lt e i l) (c2 _ _ hM).1,
    h.approx_star (filter_mul_step b (base_three_property_automorphism_valuation_transfer a3) (nat_poly_bound_growth_bound_predicates b (nat_poly_bound_growth_bound_predicates b (ring_hom_agreement_on_vanishing_elements b (by decide)) (filter_mul_step b (base_three_property_automorphism_valuation_transfer a2) (filter_mul_step (j := 0) b a3 le_rfl))) (base_three_property_automorphism_valuation_transfer a2)))⟩
  replace d2 := (Nat.cast_le (α := ℝ)).2 d2
  rw [Nat.cast_mul] at d2
  have d3 : ∀ v ∈ subspace_data_structure (1 + 1 / F^[13] R) (a + 1), ‖mono M v 0 ^ (e : ℤ)‖⁻¹ * ∏ j, ‖Fin.tail (mono M v) j‖ ^ α i l j = ∏ j, ‖v j‖ ^ δ j :=
    fun v t => by rw [hδ, ← trace_JAJA _ M t, Fin.prod_univ_succ, Fin.cons_zero, norm_zpow, ← _root_.zpow_neg]; rfl
  refine ((c2 _ _ hM).2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).imp (fun g v t => le_trans ?c d2) fun g v t => le_trans ?d d2
  case c =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (polynomial_nat_bounded_by_power (hδ ▸ g) d1 (ball_subset_of_radius_le (h.iterate_R_ge_two 13) t)) (Nat.cast_nonneg _))
    rw [← d3 v t, norm_div, div_eq_inv_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h_max_image i l li _ (double_poly_map v t)).1 (by positivity)
  case d =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (polynomial_nat_bounded_by_power (δ := -δ) (neg_nonneg.2 (hδ ▸ g)) (fun j => (abs_neg _).trans_le (d1 j))
      (ball_subset_of_radius_le (h.iterate_R_ge_two 13) t)) (Nat.cast_nonneg _))
    have p1 : 0 < ∏ j, ‖Fin.tail (mono M v) j‖ ^ α i l j := Finset.prod_pos fun j _ => zpow_pos (norm_pos_iff.2 (double_poly_map v t j).1) _
    simp only [Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib]
    rw [← d3 v t, norm_div, mul_inv, inv_inv, mul_left_comm, div_eq_mul_inv, ← div_eq_mul_inv (_ : ℝ) (∏ _, _), inv_eq_one_div]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (norm_pos_iff.2 (z i l li _ (t8 _ (double_poly_map v t)))) p1).2
      ((one_mul _).trans_le (h_max_image i l li _ (double_poly_map v t)).2)) (norm_nonneg _)
end H

theorem combine_hypotheses (cmp : composition_compatibility) (unit : commuting_scaling_property) (minimizer_stability : lipschitz_bound_statement) (ref : submodule_matrix_factorization) (ord : power_series_order_bound) : pushout_property := fun s ζ F R L B a k f p q => by
  have h : H ζ F R := ⟨cmp, unit, minimizer_stability, ref, ord, L, B⟩
  cases k with
  | zero =>
    refine h.monotone_sub (h.gen (f := fun _ => ![0, 1]) (h.scaling_factor_existence (j := 0) p (le_trans (by decide) B) _ ![X none, X none - 1] analyticOnNhd_const
      (Fin.forall_fin_two.2 ⟨radius_monotone (variable_radius_two _) (by decide), radius_monotone (subtraction_step (variable_radius_two _) base_case_polynomial) (by decide)⟩) fun x _ => Fin.forall_fin_two.2 ⟨by simp [box_sum_over_finite_set], by simp [box_sum_over_finite_set]⟩)
      (fun _ _ i j => by fin_cases i <;> fin_cases j <;> simp) ∅) (fun y t => ⟨t.1, ?_⟩) fun _ _ t w hw => ⟨(t w hw).1, fun ⟨i, _⟩ => i.elim0⟩
    by_cases e : y 0 = 0
    · exact ⟨1, by simp [e], fun _ t => t.elim⟩
    · exact ⟨0, e, fun _ t => t.elim⟩
  | succ k =>
    refine h.monotone_sub (h.gen (h.homogenize_with_none (j := 0) p) q univ) (fun y t => ⟨t.1, ?_⟩) fun _ _ t w hw => ⟨(t w hw).1, fun ⟨i, e⟩ => (t w hw).2 i trivial e.symm⟩
    obtain ⟨i, e⟩ := Finite.exists_min fun i => ‖y 0 - f (Fin.tail y) i‖
    exact ⟨i, fun z => t.2 ⟨i, z.symm⟩, fun l _ => e l⟩

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_analytic_approximation
