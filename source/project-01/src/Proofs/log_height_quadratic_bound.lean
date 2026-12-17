import Proofs.diophantine_quadratic_forms
import Proofs.logheight_quartic_bound
import Proofs.theta_constant_finite_order

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Height Module Matrix vanishing_ideal_cone_geometry

variable {g N : ℕ} {L : Type} [Field L] [NumberField L] {o : diophantine_approximation_data_matrix_quadratic_forms g N L} {η : ℝ}

theorem logHeight_bound_via_finite_order_decomposition {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] [Nonempty δ] (i : L →+* ℂ)
    {X : α → L} {Y : β → L} (hY : Y ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ a, ∃ (u : δ → ℂ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧ c * i (X a) = ∑ d, u d * i (Y (t d))) :
    logHeight X ≤ logHeight Y + Fintype.card δ * finrank ℚ L := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [logHeight_zero]
    positivity
  choose u t hu h using h
  obtain ⟨K, _, _, j, f, -, z, hf, -, hz⟩ := subgroup_eigenvalue_algebraicity i i (x := Function.uncurry u) fun ⟨a, d⟩ => by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hu a d)
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have k := logheight_bound_polynomial_product (θ := fun b => f (Y b)) (n := 1)
    (fun e => hY (funext fun b => (map_eq_zero f).1 (congrFun e b))) (u := fun a d => z (a, d))
    (fun a d => (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 (hz _ ▸ hu a d :
      IsOfFinOrder (j (z (a, d))))) (s := fun a d _ => t a d) fun _ => rfl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hX
  obtain ⟨c, rfl⟩ : ∃ b, j b = c := ⟨(∑ d, z (a, d) * f (Y (t a d))) / f (X a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h]
    simp [hz, hf]⟩
  rw [show (fun a => ∑ d, z (a, d) * ∏ _ : Fin 1, f (Y (t a d))) = c • fun a => f (X a) from
    funext fun a => j.injective (by simpa [hz, hf] using (h a).symm),
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀), Nat.cast_one, one_mul] at k
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right d₁, add_div, mul_div_cancel_right₀ _ d₁.ne', ← number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant f, ← number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant f,
    div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  linarith

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem fourth_power_expansion_matrix_quadratic_forms_3 (h : symmetric_positive_definite_imaginary Ω) : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℚ, ∀ x, 2 ^ g * relation_data_fast_growing_bounds_algebraic Ω x ^ 4 =
    ∑ b, ex (c b) * (sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) (x + x) * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℚ, ∀ a : Fin 4 → pair_of_rational_vectors (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + cross_term_matrix (project_to_tail b) (∑ j, a j) : ℚ) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i + project_to_tail b)) := (linear_form_preservation h two_ne_zero).differentiable_division_holds
  have dense : DenseRange (replace_form : pair_of_rational_vectors (Fin g) → V (Fin g)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  refine ⟨c, fun x => dense.induction_on x (isClosed_eq ?_ (continuous_finsetSum _ fun b _ => ?_)) fun y => ?_⟩
  · exact (h.c_prime_is_valid.continuous_2.pow 4).const_mul _
  · exact (((h.c_prime_is_valid.sqrt_eight_lambda_eta h _).continuous_2.comp (continuous_id.add continuous_id)).mul_const _).const_mul _
  have e := hc ![y + y, 0, 0, 0]
  have pair_of_fin2 : (2 : ℚ)⁻¹ • (y + y) = y := by rw [← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have even : relation_data_fast_growing_bounds_algebraic Ω (replace_form (-y)) = relation_data_fast_growing_bounds_algebraic Ω (replace_form y) := (linear_form_preservation h two_ne_zero).even _
  have real (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : replace_form (project_to_tail b) = scaled_y0 b := by ext <;> simp [replace_form, project_to_tail, scaled_y0]
  have sum (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : replace_form (y + y + project_to_tail b) = replace_form y + replace_form y + scaled_y0 b := by ext <;> simp [replace_form, project_to_tail, scaled_y0]
  have form (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : ((cross_term_matrix (project_to_tail b) (y + y) : ℚ) : ℂ) = sym (scaled_y0 b) (replace_form y + replace_form y) := by
    simp [cross_term_matrix, sym, replace_form, project_to_tail, scaled_y0, dotProduct]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, pair_of_fin2, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, Fintype.card_fin, Rat.cast_add, form, ex_additive_law, Nat.cast_ofNat] at e
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [sqrt_eight_lambda_eta, Complex.ofReal_one, one_mul]
  ring

theorem finitely_order_factorization (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (u : ℂ) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), IsOfFinOrder u ∧ ∀ a, sqrt_eight_lambda_eta 1 (main_result_degree_four N l) (relation_data_fast_growing_bounds_algebraic Ω) a = u * evaluation_2 N Ω a r := by
  have := NeZero.mk N₀
  obtain ⟨r, hr⟩ := subgroup_map (m := N) l
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) = 0 from rfl, zero_add, zero_add] at hq
  have e : main_result_degree_four N l = scaled_y0 r + lattice_span q := by
    rw [main_result_degree_four, hq, isogeny_addition_formula, embed_int_smul, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← eq_scaled_up]
  refine ⟨ex ((-1 : ℤ) * sym (lattice_span q) (scaled_y0 r)) * ex ((q.1 ⬝ᵥ q.2 : ℤ) : ℚ), r,
    (ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_2 q) (is_rat_theta_exponential_symmetry_3 r) _).mul (ex_rational_finite_order _), fun a => ?_⟩
  have k := congrFun (gaussian_shift_composition 1 (scaled_y0 r) (lattice_span q) (relation_data_fast_growing_bounds_algebraic Ω)) a
  rw [h.gaussian_shift_on_base, smul_compat_theta_exponential_symmetry, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← exp_int_one] at k
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, e, Rat.cast_intCast, mul_assoc, k, ← mul_assoc, ← ex_additive_law]
  simp [ex_zero]

theorem fourth_power_decomposition_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : Even N) (a : V (Fin g)) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
    ∃ (u : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℂ) (t : _ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * evaluation_2 N Ω a r ^ 4 = ∑ d, u d * (evaluation_2 N Ω (2 • a) (t d).1 * evaluation_2 N Ω 0 (t d).2 ^ 3) := by
  obtain ⟨c, hc⟩ := fourth_power_expansion_matrix_quadratic_forms_3 h
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hN
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ N₀))
  have pair_of_fin2 (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : main_result_degree_four N ((j : ℤ) • up b) = scaled_y0 b := by
    rw [main_result_degree_four, eq_scaled_up, embed_int_smul, smul_smul, hj]
    congr 1
    push_cast
    field_simp
  have sum (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : main_result_degree_four N (up r + up r + (j : ℤ) • up b) = scaled_y0 r + scaled_y0 r + scaled_y0 b := by
    rw [← pair_of_fin2, main_result_degree_four, main_result_degree_four, isogeny_addition_formula, isogeny_addition_formula, smul_add, smul_add, ← eq_scaled_up]
  choose u s hu k using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 => finitely_order_factorization h N₀ (up r + up r + (j : ℤ) • up b)
  choose u' t hu' k' using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 => finitely_order_factorization h N₀ ((j : ℤ) • up b)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (scaled_y0 d) (scaled_y0 r)) * u d * u' d ^ 3, fun d => (s d, t d), fun d =>
    (((ex_rational_finite_order _).mul (ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 d) (is_rat_theta_exponential_symmetry_3 r) 2)).mul (hu d)).mul (hu' d).pow, ?_⟩
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, mul_pow, mul_left_comm, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e₁ := k d (2 • a)
  have e₂ := k' d 0
  simp only [sum, pair_of_fin2, sqrt_eight_lambda_eta, sym_zero_right, zero_add, Complex.ofReal_zero, mul_zero, ex_zero, one_mul,
    Complex.ofReal_one] at e₁ e₂
  have phase : ex (sym (scaled_y0 r) a) ^ 4 * ex (sym (scaled_y0 d) (a + scaled_y0 r + (a + scaled_y0 r))) =
      ex ((2 : ℤ) * sym (scaled_y0 d) (scaled_y0 r)) * ex (sym (scaled_y0 r + scaled_y0 r + scaled_y0 d) (2 • a)) := by
    rw [← zpow_natCast, ← ex_mul_pow, ← ex_additive_law, ← ex_additive_law, two_smul]
    simp only [sym_add_left_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry]
    push_cast
    ring_nf
  rw [sqrt_eight_lambda_eta, Complex.ofReal_one, one_mul, one_mul, e₂,
    show a + scaled_y0 r + (a + scaled_y0 r) + scaled_y0 d = 2 • a + (scaled_y0 r + scaled_y0 r + scaled_y0 d) by rw [two_smul]; abel]
  linear_combination ex (c d) * (u' d * evaluation_2 N Ω 0 (t d)) ^ 3 *
    (relation_data_fast_growing_bounds_algebraic Ω (2 • a + (scaled_y0 r + scaled_y0 r + scaled_y0 d)) * phase + ex ((2 : ℤ) * sym (scaled_y0 d) (scaled_y0 r)) * e₁)

end

theorem logHeight_inequality {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : Even N) {i : L →+* ℂ}
    {a : V (Fin g)} {x x' w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L} (hx : residue_pair_def i x (evaluation_2 N Ω a))
    (hx' : residue_pair_def i x' (evaluation_2 N Ω (2 • a))) (hw : residue_pair_def i w (evaluation_2 N Ω 0)) :
    4 * logHeight x ≤ logHeight x' + 3 * logHeight w + 4 ^ g * finrank ℚ L := by
  have ne : ∀ {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L} {b}, residue_pair_def i y (evaluation_2 N Ω b) → ∃ r, y r ≠ 0 := fun ⟨κ, _, e⟩ =>
    Function.ne_iff.1 fun z => nonvanishing_of_nonzero_coefficients h hN N₀ _ (e.trans (by ext; simp [z]))
  obtain ⟨r, hr⟩ := ne hx'
  obtain ⟨r', hr'⟩ := ne hw
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := hx
  obtain ⟨μ, μ₀, e'⟩ := hx'
  obtain ⟨ν, w_measure, e''⟩ := hw
  have k := logHeight_bound_via_finite_order_decomposition (δ := extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) i (X := x ^ 4) (Y := fun p : _ × _ => x' p.1 * (w ^ 3) p.2)
    (Function.ne_iff.2 ⟨(r, r'), mul_ne_zero hr (pow_ne_zero 3 hr')⟩) (c := 2 ^ g * κ ^ 4 / (μ * ν ^ 3))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ infinite_place_coefficient_data)) (mul_ne_zero μ₀ (pow_ne_zero _ w_measure)))
    fun b => by
      obtain ⟨u, t, hu, k⟩ := fourth_power_decomposition_matrix_quadratic_forms h N₀ hN a b
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero μ₀ (pow_ne_zero _ w_measure)), Finset.sum_mul]
      simp only [e, e', e'', Pi.smul_apply, Function.comp_apply, smul_eq_mul] at k
      simp only [Pi.pow_apply, map_mul, map_pow]
      exact (Eq.trans (by ring) k).trans (Finset.sum_congr rfl fun d _ => by ring)
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨r, hr⟩) (Function.ne_iff.2 ⟨r', pow_ne_zero 3 hr'⟩), logHeight_pow,
    logHeight_pow] at k
  simpa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] using k

theorem diophantine_approximation_data_matrix_quadratic_forms.subquadratic_height_growth.nonneg_s (h : o.subquadratic_height_growth η) : 0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem diophantine_approximation_data_matrix_quadratic_forms.subquadratic_height_growth.log_height_quadratic_bound (h : o.subquadratic_height_growth η) (N₀ : N ≠ 0) (hN : Even N) (j : ℕ) :
    logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := logHeight_inequality o.symm_implies N₀ hN (o.polarization_condition_dual_rational_subgroup n) (mul_smul 2 n o.a ▸ o.polarization_condition_dual_rational_subgroup (2 * n))
    (zero_smul ℕ o.a ▸ o.polarization_condition_dual_rational_subgroup 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

end matrix_quadratic_forms_2
