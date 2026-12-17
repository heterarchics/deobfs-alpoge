import Proofs.theta_identity_expansion
import Proofs.height_bound_quadratic_forms_4

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry MvPolynomial Filter Topology
open private theta_identity_four_term_expansion exists_nonvanishing_shift_matrix_quadratic_forms_2 from Proofs.theta_identity_expansion

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem theta_function_decomposition_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N,
    (∀ b, evaluation_2 N Ω 0 (w b) ≠ 0) ∧ ∀ (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), ∃ (u : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℂ)
      (t : _ → (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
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
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, scaled_y0 b₁ + scaled_y0 b₂ + (scaled_y0 b₁ + scaled_y0 (p b₁)) + (scaled_y0 b₂ + scaled_y0 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (pair_of_fin2 (p b₁)) (pair_of_fin2 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : β - σ + scaled_y0 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose sum_problem_instance_parameters r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((ex_rational_finite_order (c d)).mul (ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))),
    fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← theta_shift_identity_matrix_quadratic_forms_2 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem exists_number_field_embedding_theta (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {a : V (Fin g)} {x y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L} (hx : residue_pair_def i x (evaluation_2 N Ω a)) (hy : residue_pair_def i y (evaluation_2 N Ω 0)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ), ∀ n : ℕ, ∃ z, residue_pair_def j z (evaluation_2 N Ω (n • a)) := by
  obtain ⟨w, w₀, law⟩ := theta_function_decomposition_matrix_quadratic_forms h N₀ hN
  choose u t fin law using law
  obtain ⟨K, _, _, j, f, -, v, hf, -, ratio_le_sum_cross⟩ := subgroup_eigenvalue_algebraicity i i (x := fun s : _ × _ => u s.1 s.2) fun s =>
    let ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (fin s.1 s.2)
    .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨κ, infinite_place_coefficient_data, hx⟩ := hx
  obtain ⟨μ, μ₀, hy⟩ := hy
  refine ⟨K, _, ‹_›, j, Nat.twoStepInduction ⟨f ∘ y, μ, μ₀, by simp [hy, funext_iff, hf]⟩
    ⟨f ∘ x, κ, infinite_place_coefficient_data, by simp [hx, funext_iff, hf]⟩ ?_⟩
  rintro n - ⟨z, ν, w_measure, hz⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ hN)) N₀ (n • a))
  have c₀ := mul_ne_zero hc (w₀ c)
  have m₀ : 2 ^ g * μ ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) μ₀
  refine ⟨fun b => (∑ d, v ((b, c), d) * (f (x (t (b, c) d).1.1) * f (x (t (b, c) d).1.2) *
    (z (t (b, c) d).2.1 * z (t (b, c) d).2.2))) / f (y (w b)), κ ^ 2 * ν ^ 2 / (2 ^ g * μ * _),
    div_ne_zero (by positivity) (mul_ne_zero m₀ c₀), funext fun b => ?_⟩
  have e := law (b, c) ((n + 1) • a) a
  have b₀ := w₀ b
  rw [← succ_nsmul, succ_nsmul a n, add_sub_cancel_right, ← succ_nsmul, hz, hx, congrFun hy (w b)] at e
  rw [hy] at b₀
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul, map_div₀, map_sum, map_mul, ratio_le_sum_cross, hf] at e b₀ ⊢
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero m₀ c₀) (right_ne_zero_of_mul b₀)),
    Finset.mul_sum]
  exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))

theorem existence_of_differentiable_factorization (h : symmetric_positive_definite_imaginary Ω) : ∃ φ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → (Fin g → ℂ) → ℂ, (∀ b, Differentiable ℂ (φ b)) ∧
    ∀ a, ∃ c : ℂ, c ≠ 0 ∧ evaluation_2 N Ω a = c • fun b => φ b (affine_transform Ω a) := by
  choose φ d e using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N => h.c_prime_is_valid.sqrt_eight_lambda_eta h (scaled_y0 b)
  refine ⟨φ, d, fun a => ⟨_, complex_exp_ne_zero_complex_exponential_fundamentals ((1 : ℝ) * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)), funext fun b => ?_⟩⟩
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, e, Pi.smul_apply, smul_eq_mul]

theorem eval_scaled_polynomial_vanishes {ι : Type} {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) {c : ℂ} (c₀ : c ≠ 0)
    (v : ι → ℂ) : eval (c • v) Q = 0 ↔ eval v Q = 0 := by
  simpa using residue_pair_def.eval_zero_iff_homogeneous (i := RingHom.id ℂ) ⟨c, c₀, rfl⟩ hQ

private theorem periodicity_up_to_scalar_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (a : V (Fin g)) (l) :
    ∃ c : ℂ, c ≠ 0 ∧ evaluation_2 N Ω a = c • evaluation_2 N Ω (a + lattice_span ((N : ℤ) • l)) := by
  have n : (-1 : ℂ) ^ (((N : ℤ) • l).1 ⬝ᵥ ((N : ℤ) • l).2) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨_, div_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals (sym (lattice_span ((N : ℤ) • l)) a)) n, funext fun b => ?_⟩
  have e := congrFun (h.gaussian_shift_on_base ((N : ℤ) • l)) (a + scaled_y0 b)
  have s : sym (scaled_y0 b) (lattice_span ((N : ℤ) • l)) = sym (lattice_span (up b)) (lattice_span l) := by
    rw [eq_scaled_up, embed_int_smul, sym_smul_right_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, Int.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 N₀)]
  simp only [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_assoc, mul_comm (relation_data_fast_growing_bounds_algebraic _ _), ← e, add_right_comm, ← mul_assoc, ← mul_assoc,
    ← ex_additive_law, ← ex_additive_law, eq_comm, ex_periodic_mod_two ((up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1)]
  rw [sym_add_right_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry _ (scaled_y0 b), s, sym_of_embed_pair_formula]
  push_cast
  ring

theorem eval_zero_propagation_dim1 {Ω : Matrix (Fin 1) (Fin 1) ℂ} (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) {a : V (Fin 1)} (ha : ¬ IsRat a)
    {Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin 1) N) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j : ℕ, eval (evaluation_2 N Ω (j • a)) Q = 0) (x) : eval (evaluation_2 N Ω x) Q = 0 := by
  obtain ⟨φ, d, e⟩ := existence_of_differentiable_factorization (N := N) h
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  let G (w : ℂ) := eval (fun b => φ b fun _ => w) Q
  have hG : ∀ x, G (P x 0) = 0 ↔ eval (evaluation_2 N Ω x) Q = 0 := fun x => by
    obtain ⟨c, c₀, k⟩ := e x
    rw [k, eval_scaled_polynomial_vanishes hQ c₀, ← hP, show P x = fun _ => P x 0 from funext fun i => by rw [Subsingleton.elim i 0]]
  have and_of_pred : AnalyticOnNhd ℂ G Set.univ := by
    refine fun w _ => Differentiable.analyticAt ?_ w
    simp only [G, eval_eq']
    exact .fun_sum fun _ _ => .const_mul (.fun_finsetProd fun b _ => ((d b).comp (by fun_prop)).pow _) _
  have N₁ : (0 : ℝ) < N := by positivity
  have cut : ∀ r : ℝ, ‖r + ((N : ℤ) • -⌊r / N⌋ : ℤ)‖ ≤ N := fun r => by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    push_cast
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg r N₁, Int.sub_floor_div_mul_lt r N₁]
  choose l hl using fun j : ℕ => show ∃ l, j • a + lattice_span ((N : ℤ) • l) ∈ Metric.closedBall 0 (N : ℝ) from
    ⟨(fun i => -⌊(j • a).1 i / N⌋, fun i => -⌊(j • a).2 i / N⌋), mem_closedBall_zero_iff.2 (max_le
      ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _) ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _))⟩
  have inj : Function.Injective fun j : ℕ => P (j • a + lattice_span ((N : ℤ) • l j)) 0 :=
    Function.Injective.of_lt_imp_ne fun j k lt q => ha ⟨k - j, (N : ℤ) • l j - (N : ℤ) • l k, by omega, by
      have := P.injective (funext fun i => Subsingleton.elim 0 i ▸ q)
      rw [Nat.cast_smul_eq_nsmul, sub_nsmul _ lt.le, eq_sub_of_add_eq this, neg_sub, ← sub_sub,
        add_sub, add_sub_cancel]
      ext <;> simp [lattice_span]⟩
  obtain ⟨w, -, acc⟩ := (Set.infinite_range_of_injective inj).exists_accPt_of_subset_isCompact
    ((isCompact_closedBall (0 : V (Fin 1)) N).image (f := fun x => P x 0) (by fun_prop))
    (Set.range_subset_iff.2 fun j => ⟨_, hl j, rfl⟩)
  refine (hG x).1 (and_of_pred.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    ((accPt_iff_frequently_nhdsNE.1 acc).mono ?_) trivial)
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, c₀, k⟩ := periodicity_up_to_scalar_matrix_quadratic_forms h N₀ (j • a) (l j)
  rw [hG, ← eval_scaled_polynomial_vanishes hQ c₀, ← k, zero]

end matrix_quadratic_forms_2
