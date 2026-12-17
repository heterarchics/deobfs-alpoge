import Proofs.eight_fold_decomposition_transfer
import Proofs.theta_identity_expansion

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace lattice_subgroup_and_theta_decompositions

open ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions

open private theta_identity_product_expansion theta_identity_four_term_expansion exists_nonvanishing_shift_matrix_quadratic_forms_2 from Proofs.theta_identity_expansion

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem alg_closed_lift_root_of_unity {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (φ : F →+* ℂ) {u : ℂ} (hu : IsOfFinOrder u) :
    ∃ ζ : F, IsIntegral ℤ ζ ∧ φ ζ = u := by
  obtain ⟨n, n₀, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have : NeZero n := ⟨n₀.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 n₀.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n F)
    (Polynomial.degree_cyclotomic_pos n F n₀).ne'
  have hp : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨i, -, hi⟩ := (hp.map_of_injective φ.injective).eq_pow_of_pow_eq_one hn
  refine ⟨z ^ i, IsIntegral.of_pow n₀ ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  exact isIntegral_one

theorem finset_sum_reindex_lattice_subgroup_and_theta_decompositions {δ ι R : Type} [Fintype δ] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R ℂ]
    (f : δ → ι) (X : δ → R) (F : ι → ℂ) :
    ∑ s, (∑ d ∈ Finset.univ.filter fun d => f d = s, X d) • F s = ∑ d, X d • F (f d) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f fun d => X d • F (f d))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]

noncomputable def lattice_subgroup_def (g N : ℕ) : AddSubgroup (V (Fin g)) :=
  (AddMonoidHom.mk' (main_result_degree_four N) fun l l' => by rw [main_result_degree_four, isogeny_addition_formula, smul_add, main_result_degree_four, main_result_degree_four]).range

theorem satisfies_and (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : scaled_y0 b ∈ lattice_subgroup_def g N := ⟨up b, (eq_scaled_up b).symm⟩

theorem half_mem_subgroup (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : (2 : ℝ)⁻¹ • scaled_y0 p ∈ lattice_subgroup_def g N := by
  obtain ⟨k, hk⟩ := hN
  refine ⟨(k : ℤ) • up p, ?_⟩
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
  rw [AddMonoidHom.mk'_apply, main_result_degree_four, embed_int_smul, eq_scaled_up, smul_smul, smul_smul, hk]
  congr 1
  push_cast
  field_simp
  norm_num

theorem level2_mem_subgroup (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : scaled_y0 p ∈ lattice_subgroup_def g N := by
  rw [show scaled_y0 p = (2 : ℝ)⁻¹ • scaled_y0 p + (2 : ℝ)⁻¹ • scaled_y0 p by module]
  exact add_mem (half_mem_subgroup N₀ hN p) (half_mem_subgroup N₀ hN p)

theorem embed_option_sigma (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) {β : V (Fin g)} (hβ : β ∈ lattice_subgroup_def g N) :
    ∃ (u : ℂ) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), IsOfFinOrder u ∧ ∀ a, sqrt_eight_lambda_eta 1 β (relation_data_fast_growing_bounds_algebraic Ω) a = u * evaluation_2 N Ω a r :=
  hβ.elim fun l e => e ▸ finitely_order_factorization h N₀ l

theorem theta_product_expansion_lattice_subgroup_and_theta_decompositions (h : symmetric_positive_definite_imaginary Ω) : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℚ, ∀ x y i j : V (Fin g),
    (2 : ℂ) ^ g * (sqrt_eight_lambda_eta 1 i (relation_data_fast_growing_bounds_algebraic Ω) x ^ 2 * sqrt_eight_lambda_eta 1 j (relation_data_fast_growing_bounds_algebraic Ω) y ^ 2) =
      ∑ b, ex (c b) * ex ((2 : ℤ) * sym (scaled_y0 b) i) * (sqrt_eight_lambda_eta 1 (i + j + scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) (x + y) *
        sqrt_eight_lambda_eta 1 (i - j + scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) (x - y) * sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) 0 ^ 2) := by
  obtain ⟨c, hc⟩ := theta_identity_product_expansion h
  refine ⟨c, fun x y i j => ?_⟩
  have e := hc ![x + y + (i + j), x - y + (i - j), 0, 0]
  have sum : x + y + (i + j) + (x - y + (i - j)) + 0 + 0 = (2 : ℝ) • (x + i) := by module
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum,
    inv_smul_smul₀ (two_ne_zero (α := ℝ))] at e
  rw [show x + y + (i + j) - (x + i) = y + j by abel, show x - y + (i - j) - (x + i) = -(y + j) by abel,
    show (0 : V (Fin g)) - (x + i) = -(x + i) by abel, gaussian_even_symmetry, gaussian_even_symmetry] at e
  simp only [sqrt_eight_lambda_eta, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) * _) ?_
    ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phase : ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) *
      ex (c b + sym (scaled_y0 b) ((2 : ℝ) • (x + i))) = ex (c b) * ex ((2 : ℤ) * sym (scaled_y0 b) i) *
        (ex (sym (i + j + scaled_y0 b) (x + y)) * ex (sym (i - j + scaled_y0 b) (x - y)) * ex (sym (scaled_y0 b) 0) ^ 2) := by
    have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [sym_antisymmetric_theta_exponential_symmetry, sym_neg_left, ← sym_antisymmetric_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry]
    simp only [sym_zero_right, Complex.ofReal_zero, ex_zero, one_pow, mul_one, ← ex_additive_law]
    congr 1
    simp only [sub_eq_add_neg, sym_add_left_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry, sym_neg_left, minus, sym_smul_right_theta_exponential_symmetry]
    push_cast
    ring
  rw [← mul_assoc, phase, zero_add, add_assoc (x + y), add_assoc (x - y)]
  ring

theorem exists_weight_decomposition (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N,
    (∀ b, evaluation_2 N Ω 0 (w b) ≠ 0) ∧ ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N, ∃ (u : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℂ)
      (t : _ → (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (evaluation_2 N Ω (x + y) b.1 * evaluation_2 N Ω 0 (w b.1) * (evaluation_2 N Ω (x - y) b.2 * evaluation_2 N Ω 0 (w b.2))) =
        ∑ d, u d * (evaluation_2 N Ω y (t d).1.1 * evaluation_2 N Ω y (t d).1.2 *
          (evaluation_2 N Ω x (t d).2.1 * evaluation_2 N Ω x (t d).2.2)) := by
  have mem := satisfies_and (g := g) (N := N)
  have pair_of_fin2 := half_mem_subgroup (g := g) N₀ hN
  have two := level2_mem_subgroup (g := g) N₀ hN
  choose p hp using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N => exists_nonvanishing_shift_matrix_quadratic_forms_2 h (scaled_y0 b)
  choose v w ratio_le_sum_cross e using fun b => embed_option_sigma h N₀ (add_mem (mem b) (two (p b)))
  have null (b) : relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b + scaled_y0 (p b)) = v b * evaluation_2 N Ω 0 (w b) := by simpa [sqrt_eight_lambda_eta, sym, ex_zero] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (ratio_le_sum_cross b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := theta_identity_four_term_expansion h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ lattice_subgroup_def g N, scaled_y0 b₁ + scaled_y0 b₂ + (scaled_y0 b₁ + scaled_y0 (p b₁)) + (scaled_y0 b₂ + scaled_y0 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (pair_of_fin2 (p b₁)) (pair_of_fin2 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ lattice_subgroup_def g N) (d : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : β - σ + scaled_y0 d ∈ lattice_subgroup_def g N :=
    add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => embed_option_sigma h N₀ (shift (mem b₁) d)
  choose sum_problem_instance_parameters r₂ f₂ e₂ using fun d => embed_option_sigma h N₀ (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => embed_option_sigma h N₀ (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => embed_option_sigma h N₀ (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have rat {β} (hβ : β ∈ lattice_subgroup_def g N) : IsRat β :=
    hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀) _⟩
  refine ⟨fun d => (v b₁)⁻¹ * (v b₂)⁻¹ * (ex (c d) * ex ((-2 : ℤ) * sym (scaled_y0 d) σ)) * (u₁ d * sum_problem_instance_parameters d * (u₃ d * u₄ d)),
    fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
      ((ex_rational_finite_order (c d)).mul (ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 d) (rat hσ) (-2)))).mul
        (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← theta_shift_identity_matrix_quadratic_forms_2 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem theta_square_decomposition (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) (t : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
    ∃ (v : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → ℂ) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N),
      (∀ d, IsOfFinOrder (v d)) ∧ ∀ x y, 2 ^ g * (evaluation_2 N Ω x t.1 ^ 2 * evaluation_2 N Ω y t.2 ^ 2) =
        ∑ d, v d * (evaluation_2 N Ω (x + y) (r d).1.1 * evaluation_2 N Ω (x - y) (r d).1.2 * evaluation_2 N Ω 0 (r d).2 ^ 2) := by
  obtain ⟨c, hc⟩ := theta_product_expansion_lattice_subgroup_and_theta_decompositions h
  have two := level2_mem_subgroup (g := g) N₀ hN
  choose u₁ r₁ f₁ e₁ using fun d => embed_option_sigma h N₀ (add_mem (add_mem (satisfies_and t.1) (satisfies_and t.2)) (two d))
  choose sum_problem_instance_parameters r₂ f₂ e₂ using fun d => embed_option_sigma h N₀ (add_mem (sub_mem (satisfies_and t.1) (satisfies_and t.2)) (two d))
  choose u₃ r₃ f₃ e₃ using fun d => embed_option_sigma h N₀ (two d)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (scaled_y0 d) (scaled_y0 t.1)) * (u₁ d * sum_problem_instance_parameters d * u₃ d ^ 2),
    fun d => ((r₁ d, r₂ d), r₃ d), fun d => ((ex_rational_finite_order (c d)).mul
      (ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 d) (is_rat_theta_exponential_symmetry_3 t.1) 2)).mul (((f₁ d).mul (f₂ d)).mul (f₃ d).pow), fun x y => ?_⟩
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, theta_shift_identity_matrix_quadratic_forms_2 h, hc x y]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [e₁, e₂, e₃]
  ring

end lattice_subgroup_and_theta_decompositions

open lattice_subgroup_and_theta_decompositions in
theorem period_matrix_algebraicity_bound_instance : period_matrix_algebraicity_bound := by
  intro _ G Ω o m h ho hd
  obtain ⟨κ, -, hκ⟩ := ho
  have N₀ : (4 : ℕ) ≠ 0 := four_ne_zero
  obtain ⟨w, hw, fwd⟩ := exists_weight_decomposition h N₀ dvd_rfl
  choose u t hu hut using fwd
  choose v r ratio_le_sum_cross coord_i_le_k_sq using theta_square_decomposition h N₀ dvd_rfl
  have val (b) : evaluation_2 4 Ω 0 b = κ * algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (o b) := congrFun hκ b
  choose o' ho' ho_exists using fun b => (hd (w b)).2 fun e => hw b (by rw [val, e, map_zero, mul_zero])
  choose ζ hζ h_bound_35 using fun a d => alg_closed_lift_root_of_unity (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (hu a d)
  choose η hη h_lift_root using fun s d => alg_closed_lift_root_of_unity (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (ratio_le_sum_cross s d)
  have inv (b) : algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (o (w b)) * algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (o' b) = m := by rw [← map_mul, ho_exists, map_natCast]
  have intersection_equals_adjoint_range (b : V (Fin G)) (i) : evaluate_period_matrix Ω b i = evaluation_2 4 Ω (((4 : ℕ) : ℝ) • b) i := rfl
  set φ := algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ
  have sum_is_type_fn (q : algebraic_closure_Q_galois_stabilizer_arithmetic) (z : ℂ) : q • z = φ q * z := Algebra.smul_def q z
  refine ⟨fun a s => ∑ d ∈ Finset.univ.filter fun d => (t a d).swap = s, ζ a d * (o' a.1 * o' a.2),
    fun s a => ∑ d ∈ Finset.univ.filter fun d => (r s d).1 = a, η s d * o (r s d).2 ^ 2,
    fun a s => IsIntegral.sum _ fun d _ => (hζ a d).mul ((ho' _).mul (ho' _)),
    fun s a => IsIntegral.sum _ fun d _ => (hη s d).mul ((hd _).1.pow 2), fun b c => ?_⟩
  refine ⟨fun a => 2 ^ G * m ^ 2 * κ ^ 2 * evaluate_period_matrix Ω (b - c) a, fun a => ?_, fun s => ?_⟩
  · rw [finset_sum_reindex_lattice_subgroup_and_theta_decompositions]
    have e := hut a (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    rw [val, val] at e
    simp only [intersection_equals_adjoint_range, smul_add, smul_sub, sum_is_type_fn, map_mul, h_bound_35, Prod.fst_swap, Prod.snd_swap]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show u a d * (φ (o' a.1) * φ (o' a.2)) * (evaluation_2 4 Ω X (t a d).2.1 *
        evaluation_2 4 Ω X (t a d).2.2 * (evaluation_2 4 Ω Y (t a d).1.1 * evaluation_2 4 Ω Y (t a d).1.2)) = u a d *
          (evaluation_2 4 Ω Y (t a d).1.1 * evaluation_2 4 Ω Y (t a d).1.2 * (evaluation_2 4 Ω X (t a d).2.1 * evaluation_2 4 Ω X (t a d).2.2)) *
            (φ (o' a.1) * φ (o' a.2)) by ring, ← Finset.sum_mul, ← e]
    linear_combination (-(2 ^ G * κ ^ 2 * evaluation_2 4 Ω (X + Y) a.1 * evaluation_2 4 Ω (X - Y) a.2) * φ (o (w a.2)) *
      φ (o' a.2)) * inv a.1 + (-(2 ^ G * κ ^ 2 * evaluation_2 4 Ω (X + Y) a.1 * evaluation_2 4 Ω (X - Y) a.2) * m) * inv a.2
  · rw [finset_sum_reindex_lattice_subgroup_and_theta_decompositions]
    have e := coord_i_le_k_sq s (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    simp only [val] at e
    simp only [intersection_equals_adjoint_range, smul_add, smul_sub, sum_is_type_fn, map_mul, map_pow, h_lift_root]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show v s d * φ (o (r s d).2) ^ 2 * (evaluation_2 4 Ω (X + Y) (r s d).1.1 *
        (2 ^ G * m ^ 2 * κ ^ 2 * evaluation_2 4 Ω (X - Y) (r s d).1.2)) = 2 ^ G * m ^ 2 * (v s d *
          (evaluation_2 4 Ω (X + Y) (r s d).1.1 * evaluation_2 4 Ω (X - Y) (r s d).1.2 * (κ * φ (o (r s d).2)) ^ 2)) by ring,
      ← Finset.mul_sum, ← e]
    push_cast
    rw [show (4 : ℂ) ^ G = 2 ^ G * 2 ^ G by rw [← mul_pow]; norm_num]
    ring

end matrix_quadratic_forms_2.field_jacobian_criterion_main
