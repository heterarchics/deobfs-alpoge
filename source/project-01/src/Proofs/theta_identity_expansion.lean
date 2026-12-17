import Proofs.log_height_quadratic_bound

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Height Module vanishing_ideal_cone_geometry

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem theta_identity_product_expansion (h : symmetric_positive_definite_imaginary Ω) : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℚ, ∀ a : Fin 4 → V (Fin g),
    (2 : ℂ) ^ g * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (a i - (2 : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (scaled_y0 b) (∑ j, a j)) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (a i + scaled_y0 b) := by
  obtain ⟨c, hc⟩ : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℚ, ∀ a : Fin 4 → pair_of_rational_vectors (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + cross_term_matrix (project_to_tail b) (∑ j, a j) : ℚ) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i + project_to_tail b)) := (linear_form_preservation h two_ne_zero).differentiable_division_holds
  have one : DenseRange fun (x : Fin g → ℚ) i => (x i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have dense : DenseRange fun (a : Fin 4 → pair_of_rational_vectors (Fin g)) i => replace_form (a i) := DenseRange.piMap fun _ => one.prodMap one
  have hT := h.c_prime_is_valid.continuous_2
  have hE := complex_exp_differentiable_complex_exponential_fundamentals.continuous
  refine ⟨c, fun a => dense.induction_on a (isClosed_eq (by fun_prop) ?_) fun a => ?_⟩
  · unfold sym
    fun_prop
  · have e₁ (i) : replace_form (a i - (2 : ℚ)⁻¹ • ∑ j, a j) = replace_form (a i) - (2 : ℝ)⁻¹ • ∑ j, replace_form (a j) := by
      ext <;> simp [replace_form, Fin.sum_univ_four]
    have e₂ (i) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : replace_form (a i + project_to_tail b) = replace_form (a i) + scaled_y0 b := by ext <;> simp [replace_form, project_to_tail, scaled_y0]
    have e₃ (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : ((cross_term_matrix (project_to_tail b) (∑ j, a j) : ℚ) : ℂ) = sym (scaled_y0 b) (∑ j, replace_form (a j)) := by
      simp [cross_term_matrix, sym, replace_form, project_to_tail, scaled_y0, dotProduct, Fin.sum_univ_four]
    simpa only [e₁, e₂, e₃, Rat.cast_add, Nat.cast_ofNat, Fintype.card_fin] using hc a

private theorem theta_identity_four_term_expansion (h : symmetric_positive_definite_imaginary Ω) : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℚ, ∀ x y β₁ β₂ β₃ w_last σ : V (Fin g),
    β₁ + β₂ + β₃ + w_last = σ + σ →
      (2 : ℂ) ^ g * (sqrt_eight_lambda_eta 1 β₁ (relation_data_fast_growing_bounds_algebraic Ω) (x + y) * sqrt_eight_lambda_eta 1 β₂ (relation_data_fast_growing_bounds_algebraic Ω) (x - y) * (relation_data_fast_growing_bounds_algebraic Ω β₃ * relation_data_fast_growing_bounds_algebraic Ω w_last)) =
        ∑ b, ex (c b) * ex ((-2 : ℤ) * sym (scaled_y0 b) σ) *
          (sqrt_eight_lambda_eta 1 (β₁ - σ + scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) y * sqrt_eight_lambda_eta 1 (-(β₂ - σ + scaled_y0 b)) (relation_data_fast_growing_bounds_algebraic Ω) y *
            (sqrt_eight_lambda_eta 1 (-(β₃ - σ + scaled_y0 b)) (relation_data_fast_growing_bounds_algebraic Ω) x * sqrt_eight_lambda_eta 1 (-(w_last - σ + scaled_y0 b)) (relation_data_fast_growing_bounds_algebraic Ω) x)) := by
  obtain ⟨c, hc⟩ := theta_identity_product_expansion h
  refine ⟨c, fun x y β₁ β₂ β₃ w_last σ hσ => ?_⟩
  obtain rfl : w_last = σ + σ - β₁ - β₂ - β₃ := by rw [← hσ]; abel
  have e := hc ![y + β₁ - σ, -y + β₂ - σ, -x + β₃ - σ, -x + (σ + σ - β₁ - β₂ - β₃) - σ]
  have sum : y + β₁ - σ + (-y + β₂ - σ) + (-x + β₃ - σ) + (-x + (σ + σ - β₁ - β₂ - β₃) - σ) =
      (2 : ℝ) • (-x - σ) := by module
  have neg (u γ : V (Fin g)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : relation_data_fast_growing_bounds_algebraic Ω (-u + γ - σ + scaled_y0 b) = relation_data_fast_growing_bounds_algebraic Ω (u + -(γ - σ + scaled_y0 b)) := by
    rw [← gaussian_even_symmetry]
    congr 1
    abel
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum, inv_smul_smul₀ (two_ne_zero (α := ℝ)),
    neg] at e
  rw [show y + β₁ - σ - (-x - σ) = x + y + β₁ by abel, show -y + β₂ - σ - (-x - σ) = x - y + β₂ by abel,
    show -x + β₃ - σ - (-x - σ) = β₃ by abel,
    show -x + (σ + σ - β₁ - β₂ - β₃) - σ - (-x - σ) = σ + σ - β₁ - β₂ - β₃ by abel] at e
  simp only [sqrt_eight_lambda_eta, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * _) ?_ ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [sym_antisymmetric_theta_exponential_symmetry, sym_neg_left, ← sym_antisymmetric_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry]
  have phase : ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * ex (c b + sym (scaled_y0 b) ((2 : ℝ) • (-x - σ))) =
      ex (c b) * ex ((-2 : ℤ) * sym (scaled_y0 b) σ) * (ex (sym (β₁ - σ + scaled_y0 b) y) * ex (sym (-(β₂ - σ + scaled_y0 b)) y) *
        (ex (sym (-(β₃ - σ + scaled_y0 b)) x) * ex (sym (-(σ + σ - β₁ - β₂ - β₃ - σ + scaled_y0 b)) x))) := by
    simp only [← ex_additive_law]
    congr 1
    simp only [sub_eq_add_neg, sym_add_left_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry, sym_neg_left, sym_smul_right_theta_exponential_symmetry, minus]
    push_cast
    ring
  rw [← mul_assoc, phase, show y + β₁ - σ + scaled_y0 b = y + (β₁ - σ + scaled_y0 b) by abel]
  ring

private theorem exists_nonvanishing_shift_matrix_quadratic_forms_2 (h : symmetric_positive_definite_imaginary Ω) (β : V (Fin g)) : ∃ p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2, relation_data_fast_growing_bounds_algebraic Ω (β + scaled_y0 p) ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h even_two two_ne_zero β)
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta] at hp
  exact ⟨p, right_ne_zero_of_mul hp⟩

private theorem exists_weight_decomposition (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N,
    (∀ b, evaluation_2 N Ω 0 (w b) ≠ 0) ∧ ∀ x y (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), ∃ (u : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℂ)
      (t : _ → (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * (evaluation_2 N Ω (x + y) b.1 * evaluation_2 N Ω 0 (w b.1) * (evaluation_2 N Ω (x - y) b.2 * evaluation_2 N Ω 0 (w b.2))) =
        ∑ d, u d * (evaluation_2 N Ω y (t d).1.1 * evaluation_2 N Ω y (t d).1.2 *
          (evaluation_2 N Ω x (t d).2.1 * evaluation_2 N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (main_result_degree_four N) fun l l' => by rw [main_result_degree_four, isogeny_addition_formula, smul_add, main_result_degree_four, main_result_degree_four]).range
  have mem (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : scaled_y0 b ∈ S := ⟨up b, (eq_scaled_up b).symm⟩
  have pair_of_fin2 (p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : (2 : ℝ)⁻¹ • scaled_y0 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, main_result_degree_four, embed_int_smul, eq_scaled_up, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : scaled_y0 p = (2 : ℝ)⁻¹ • scaled_y0 p + (2 : ℝ)⁻¹ • scaled_y0 p := by module
  have two (p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : scaled_y0 p ∈ S := double p ▸ add_mem (pair_of_fin2 p) (pair_of_fin2 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), IsOfFinOrder u ∧
      ∀ a, sqrt_eight_lambda_eta 1 β (relation_data_fast_growing_bounds_algebraic Ω) a = u * evaluation_2 N Ω a r := hβ.elim fun l e => e ▸ finitely_order_factorization h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N => exists_nonvanishing_shift_matrix_quadratic_forms_2 h (scaled_y0 b)
  choose v w ratio_le_sum_cross e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b + scaled_y0 (p b)) = v b * evaluation_2 N Ω 0 (w b) := by simpa [sqrt_eight_lambda_eta, sym, ex_zero] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (ratio_le_sum_cross b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := theta_identity_four_term_expansion h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun x y ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, scaled_y0 b₁ + scaled_y0 b₂ + (scaled_y0 b₁ + scaled_y0 (p b₁)) + (scaled_y0 b₂ + scaled_y0 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (pair_of_fin2 (p b₁)) (pair_of_fin2 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : β - σ + scaled_y0 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose sum_problem_instance_parameters r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← theta_shift_identity_matrix_quadratic_forms_2 h] at key
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((ex_rational_finite_order (c d)).mul (ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

private theorem discrete_concavity_bound {h : ℕ → ℝ} {C : ℝ} (C₀ : 0 ≤ C) (k : ∀ j, h (j + 2) + h j ≤ 2 * h (j + 1) + C) (j : ℕ) :
    h j ≤ h 0 + (h 1 - h 0) * j + C * j ^ 2 := by
  have step (j : ℕ) : h (j + 1) - h j ≤ h 1 - h 0 + C * j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [k j]
  induction j with
  | zero => simp
  | succ j ih => push_cast; nlinarith [step j, mul_nonneg C₀ j.cast_nonneg]

theorem diophantine_approximation_data_matrix_quadratic_forms.number_field_element_exists {L : Type} [Field L] [NumberField L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L)
    (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ η, o.subquadratic_height_growth η := by
  obtain ⟨w, hw, rel⟩ := exists_weight_decomposition o.symm_implies N₀ hN
  choose κ infinite_place_coefficient_data hκ using o.polarization_condition_dual_rational_subgroup
  have val (j b) : evaluation_2 N o.Ω (j • o.a) b = κ j * o.i (o.y j b) := congrFun (hκ j) b
  have ne (j) : o.y j ≠ 0 := fun e => nonvanishing_of_nonzero_coefficients o.symm_implies (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • o.a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : evaluation_2 N o.Ω 0 b = κ 0 * o.i (o.y 0 b) := by rw [← val, zero_smul]
  let z : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L := fun b => o.y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show o.y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : o.y j * z * z⁻¹ = o.y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : o.y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N => o.y j t.1 * o.y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  have step (j : ℕ) : logHeight (o.y (j + 2)) + logHeight (o.y j) ≤ 2 * logHeight (o.y (j + 1)) +
      (2 * logHeight (o.y 1) + 2 * logHeight z⁻¹ + Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) * finrank ℚ L) := by
    have k := logHeight_bound_via_finite_order_decomposition (δ := extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) o.i
      (X := fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N => (o.y (j + 2) * z) b.1 * (o.y j * z) b.2)
      (Y := fun t : (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N =>
        o.y 1 t.1.1 * o.y 1 t.1.2 * (o.y (j + 1) t.2.1 * o.y (j + 1) t.2.2))
      ((Function.ne_iff.1 (pair 1)).elim fun s hs => (Function.ne_iff.1 (pair (j + 1))).elim fun t ht =>
        Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
      (c := 2 ^ g * (κ (j + 2) * κ 0 * (κ j * κ 0)) / (κ 1 * κ 1 * (κ (j + 1) * κ (j + 1))))
      (by simp [infinite_place_coefficient_data]) fun b => by
        obtain ⟨u, t, hu, e⟩ := rel ((j + 1) • o.a) (1 • o.a) b
        rw [← add_smul, show (j + 1) • o.a - 1 • o.a = j • o.a by rw [add_smul, add_sub_cancel_right]] at e
        simp only [val, zero] at e
        refine ⟨u, t, hu, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff (by simp [infinite_place_coefficient_data]), Finset.sum_mul]
        simp only [Pi.mul_apply, map_mul, z]
        exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
    rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair 1) (pair (j + 1)),
      logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
    have k₁ (j) : logHeight (o.y j) ≤ logHeight (o.y j * z) + logHeight z⁻¹ :=
      (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
    linarith [k₁ (j + 2), k₁ j]
  have C₀ := add_nonneg (add_nonneg (mul_nonneg zero_le_two (logHeight_nonneg (o.y 1)))
    (mul_nonneg zero_le_two (logHeight_nonneg z⁻¹)))
    (mul_nonneg (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2)).cast_nonneg (finrank ℚ L).cast_nonneg)
  have bound := discrete_concavity_bound (h := fun j => logHeight (o.y j)) C₀ step
  generalize 2 * logHeight (o.y 1) + _ + _ = C at bound
  refine ⟨logHeight (o.y 0) + logHeight (o.y 1) + C, fun ε hε => (Filter.eventually_ge_atTop 1).mono fun j hj => ?_⟩
  have j₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  have h₀ := logHeight_nonneg (o.y 0)
  have h₁ := logHeight_nonneg (o.y 1)
  have j₂ : (j : ℝ) ≤ j ^ 2 := le_self_pow₀ j₁ two_ne_zero
  nlinarith [bound j, mul_le_mul_of_nonneg_left j₂ h₁, mul_le_mul_of_nonneg_left (j₁.trans j₂) h₀,
    mul_nonneg h₀ j.cast_nonneg, mul_nonneg hε.le (sq_nonneg (j : ℝ))]

end matrix_quadratic_forms_2
