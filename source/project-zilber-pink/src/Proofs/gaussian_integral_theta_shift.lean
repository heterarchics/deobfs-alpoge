import Proofs.theta_transformation_formula
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
variable {g r : ℕ}

def zeta_eval_triple (g : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (fin_g_coproduct g → ℂ) where
  toFun z := Sum.elim z 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' a b := by ext (i | i) <;> simp
theorem sum_elim_inl_is_identity (z : Fin g → ℂ) : zeta_eval_triple g z ∘ .inl = z := rfl
theorem sum_elim_inr_is_zero (z : Fin g → ℂ) : zeta_eval_triple g z ∘ .inr = 0 := rfl
def section_retraction_structure (τ : triplet_structure g) (x : fin_g_coproduct g → ℂ) (z : Fin g → ℂ) : ℂ := base_scale_factor τ (x + zeta_eval_triple g z) * ex (-(x ∘ .inr ⬝ᵥ z) / 2)

theorem gaussian_integral_series_expansion (τ : triplet_structure g) (x : fin_g_coproduct g → ℂ) (z : Fin g → ℂ) : section_retraction_structure τ x z = ∑' n, ex ((cast_vec_int_to_rat n - x ∘ .inr) ⬝ᵥ τ *ᵥ (cast_vec_int_to_rat n - x ∘ .inr) / 2 +
    (cast_vec_int_to_rat n - x ∘ .inr) ⬝ᵥ (x ∘ .inl + z) + x ∘ .inr ⬝ᵥ x ∘ .inl / 2) := by
  rw [section_retraction_structure, base_scale_factor, ← tsum_mul_right]
  congr 1; ext n
  have e1 : (x + zeta_eval_triple g z) ∘ .inl = x ∘ .inl + z := rfl
  have e2 : (x + zeta_eval_triple g z) ∘ .inr = x ∘ .inr := funext fun i => add_zero _
  rw [term, e1, e2, ← exp_addition_formula, dotProduct_add (x ∘ .inr)]
  congr 1; ring
theorem gaussian_integral_zero_shift (τ : triplet_structure g) (x : fin_g_coproduct g → ℂ) : section_retraction_structure τ x 0 = base_scale_factor τ x := by simp [section_retraction_structure, complex_exponential_at_zero_equals_one]
theorem gaussian_even_symmetry (τ : triplet_structure g) (x : fin_g_coproduct g → ℂ) (z : Fin g → ℂ) : section_retraction_structure τ (-x) (-z) = section_retraction_structure τ x z := by
  rw [section_retraction_structure, section_retraction_structure, map_neg, ← neg_add, theta_negation_symmetry_torus_fourier_theta_series, show (-x) ∘ Sum.inr = -(x ∘ .inr) from rfl, neg_dotProduct_neg]
theorem theta_shift_by_lattice_theta_galois_valuation_bounds (τ : triplet_structure g) (x : fin_g_coproduct g → ℂ) (z : Fin g → ℂ) (n : lie_algebra_basis_structure g) :
    section_retraction_structure τ (x + cast_vec_int_to_rat n) z = ex (reindexed_product_function n / 2 + alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) (cast_vec_int_to_rat n) x / 2) * section_retraction_structure τ x z := by
  rw [section_retraction_structure, section_retraction_structure, add_right_comm, theta_shift_formula_torus_fourier_theta_series, show torus_fourier_theta_series.Z_F_family n = ex (reindexed_product_function n / 2) by rw [torus_fourier_theta_series.Z_F_family, dot_product_preserves_integers]; rfl, mul_right_comm,
    mul_comm (base_scale_factor _ _), ← mul_assoc, sesquilinear_form_add_right_torus_fourier_theta_series, bilin_form_J_negation _ (zeta_eval_triple g z), sum_elim_inl_is_identity, sum_elim_inr_is_zero, show (x + cast_vec_int_to_rat n) ∘ Sum.inr = x ∘ .inr + cast_vec_int_to_rat n ∘ .inr from rfl]
  simp only [← exp_addition_formula, add_dotProduct, dotProduct_zero]
  congr 2; ring
theorem theta_four_product_identity {τ : triplet_structure g} (h : τ ∈ symm_implies g) {a b c d y : fin_g_coproduct g → ℂ} {p q s t w : Fin g → ℂ} (e : a + b + c + d + y + y = 0)
    (e' : p + q + s + t + w + w = 0) : 2 ^ g * (section_retraction_structure τ a p * section_retraction_structure τ b q * section_retraction_structure τ c s * section_retraction_structure τ d t) =
      ∑ m : fin_g_coproduct g → Fin 2, ex (alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) y (cast_vec_int_to_rat (unit_factor_of_two m)) / 2) *
        (section_retraction_structure τ (a + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) (p + w) * section_retraction_structure τ (b + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) (q + w) *
          section_retraction_structure τ (c + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) (s + w) * section_retraction_structure τ (d + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) (t + w)) := by
  have R := base_case_trivial_2 h (a := a + zeta_eval_triple g p) (b := b + zeta_eval_triple g q) (c := c + zeta_eval_triple g s) (d := d + zeta_eval_triple g t) (y := y + zeta_eval_triple g w) (by
    have := congrArg (zeta_eval_triple g) e'
    simp only [map_add, map_zero] at this
    linear_combination e + this)
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  simp only [section_retraction_structure]
  refine Eq.trans (by ring) ((congrArg (· * (ex (-(a ∘ .inr ⬝ᵥ p) / 2) * ex (-(b ∘ .inr ⬝ᵥ q) / 2) * ex (-(c ∘ .inr ⬝ᵥ s) / 2) *
    ex (-(d ∘ .inr ⬝ᵥ t) / 2))) R).trans ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)))
  generalize cast_vec_int_to_rat (unit_factor_of_two m) = μ
  have u : ∀ x z, x + y + (2 : ℂ)⁻¹ • μ + zeta_eval_triple g (z + w) = x + zeta_eval_triple g z + (y + zeta_eval_triple g w) + (2 : ℂ)⁻¹ • μ := fun x z => by
    rw [map_add]; abel
  have c0_prime_bound : ∀ x : fin_g_coproduct g → ℂ, (x + y + (2 : ℂ)⁻¹ • μ) ∘ .inr = x ∘ .inr + y ∘ .inr + (2 : ℂ)⁻¹ • μ ∘ .inr := fun _ => rfl
  have r1 := dot_product_shift_identity_galois_descent_theta_functions e2 e'
  have fin24_to_fin4_integer_table := congrArg (μ ∘ .inr ⬝ᵥ ·) e'
  rw [u, u, u, u, mul_mul_mul_comm (base_scale_factor _ _), mul_mul_mul_comm (_ * base_scale_factor _ _), mul_mul_mul_comm (_ * base_scale_factor _ _), mul_right_comm,
    ← mul_assoc (ex (alternating_bilinear_form_siegel_parabolic_covering _ y _ / 2)), mul_right_comm (ex (alternating_bilinear_form_siegel_parabolic_covering _ y _ / 2))]
  simp only [← exp_addition_formula, c0_prime_bound, sesquilinear_form_add_left_torus_fourier_theta_series, bilin_form_J_negation (zeta_eval_triple g w), add_dotProduct _ (_ • _), smul_dotProduct, dotProduct_add (μ ∘ .inr), sum_elim_inl_is_identity, sum_elim_inr_is_zero,
    zero_dotProduct, dotProduct_zero, dotProduct_comm w, smul_eq_mul] at fin24_to_fin4_integer_table ⊢
  congr 2
  linear_combination r1 / 2 + fin24_to_fin4_integer_table / 4
theorem theta_nonvanishing_shift {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (x : fin_g_coproduct g → ℂ) (z : Fin g → ℂ) : ∃ m, section_retraction_structure τ (x + (2 : ℂ)⁻¹ • cast_vec_int_to_rat m) z ≠ 0 := by
  by_contra! z0
  replace z0 : ∀ m, base_scale_factor τ (x + zeta_eval_triple g z + (2 : ℂ)⁻¹ • cast_vec_int_to_rat m) = 0 := fun m =>
    add_right_comm x _ _ ▸ (mul_eq_zero.1 (z0 m)).resolve_right (complex_exp_ne_zero_torus_fourier_theta_series _)
  generalize x + zeta_eval_triple g z = x at z0
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (theta_function_nonzero hτ)
  replace hp : base_scale_factor τ p ≠ 0 := hp
  have analytic := fun p => ((theta_function_analytic hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
  rcases (analytic (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (analytic p) (fun t _ => by
    have := base_case_trivial_2 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
      (y := -(x + (p + t • -(x + x)))) (by abel)
    rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
    simpa only [z0, theta_negation_symmetry_torus_fourier_theta_series, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
      pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
  · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
  · exact hp (by simpa using w 0 trivial)
theorem theta_differentiable_in_z {τ : triplet_structure g} (h : τ ∈ symm_implies g) (x : fin_g_coproduct g → ℂ) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => section_retraction_structure τ x (z + s • v) := by
  simp only [section_retraction_structure, map_add, map_smul, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact ((theta_function_analytic h).2 _ _).mul (by fun_prop)

theorem exp_pow_eq_exp_mul_theta_galois_valuation_bounds (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← exp_mul_int, Int.cast_natCast]
theorem factorization_exponent_stability_result {M : ℕ} (h : 0 < M) (k : ℤ) : ∃ n : ℕ, ex (1 / (8 * M ^ 2)) ^ n = ex (k / (2 * M)) := by
  obtain ⟨n, s, e⟩ : ∃ (n : ℕ) (s : ℤ), n = k + 2 * M * s := ⟨(k % (2 * M)).toNat, -(k / (2 * M)), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨4 * M * n, (exp_pow_eq_exp_mul_theta_galois_valuation_bounds _ _).trans (ex_periodic_mod_two s ?_)⟩
  have e := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at e ⊢
  rw [e]; field_simp; ring
def vec_to_int {M : ℕ} (c : separating_model_data g M) : lie_algebra_basis_structure g := fun i => ((c i : ℕ) : ℤ)
def index_map_for_local_system (M : ℕ) (τ : triplet_structure g) (a : lie_algebra_basis_structure g) : (Fin g → ℂ) → ℂ := section_retraction_structure τ ((M : ℂ)⁻¹ • cast_vec_int_to_rat a)
theorem scaled_theta_neg_symmetry (M : ℕ) (τ : triplet_structure g) (a : lie_algebra_basis_structure g) (z : Fin g → ℂ) : index_map_for_local_system M τ (-a) (-z) = index_map_for_local_system M τ a z := by
  rw [index_map_for_local_system, index_map_for_local_system, map_neg, smul_neg, gaussian_even_symmetry]
theorem scaled_theta_zero_z_eq {M : ℕ} (τ : triplet_structure g) (c : separating_model_data g M) : index_map_for_local_system M τ (vec_to_int c) 0 = rational_theta_series M τ c :=
  (gaussian_integral_zero_shift _ _).trans ((avg_eq_smul_inv τ (vec_to_int c) M).symm.trans (by simp [rational_theta_series, vec_to_int]))
theorem truncated_composition_in_kernel {M : ℕ} (h : 0 < M) (a : lie_algebra_basis_structure g) : ∃ (c : separating_model_data g M) (k : ℤ), (∀ i, (M : ℤ) ∣ a i - vec_to_int c i) ∧
    ∀ τ z, index_map_for_local_system M τ a z = ex (k / (2 * M)) * index_map_for_local_system M τ (vec_to_int c) z := by
  have m0 : (0 : ℤ) < M := Int.natCast_pos.2 h
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  obtain ⟨c, n, rfl⟩ : ∃ (c : separating_model_data g M) (n : lie_algebra_basis_structure g), a = vec_to_int c + (M : ℤ) • n :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ m0.ne')).2 (Int.emod_lt_of_pos _ m0)⟩, fun i => a i / M,
      funext fun i => (Int.emod_add_mul_ediv _ _).symm.trans
        (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')).symm)⟩
  refine ⟨c, M * reindexed_product_function n + closure_transfer_across_spans n (vec_to_int c), fun i => ⟨n i, add_sub_cancel_left _ _⟩, fun τ z => ?_⟩
  rw [index_map_for_local_system, index_map_for_local_system, map_add, int_vec_to_complex_smul, smul_add, Int.cast_natCast, inv_smul_smul₀ this, theta_shift_by_lattice_theta_galois_valuation_bounds, sesquilinear_form_smul_right, bilinear_form_agreement_galois_descent_theta_functions]
  congr 2; push_cast; field_simp
theorem unit_factor_two {h : ℕ} (h0 : 0 < h) {κ : Type} (a m : κ → ℤ) :
    (((2 * h : ℕ) : ℂ))⁻¹ • cast_vec_int_to_rat (a + (h : ℤ) • m) = (((2 * h : ℕ) : ℂ))⁻¹ • cast_vec_int_to_rat a + (2 : ℂ)⁻¹ • cast_vec_int_to_rat m := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  rw [map_add, int_vec_to_complex_smul, smul_add, smul_smul]; congr 2; push_cast; field_simp
theorem zmod_char_group_homomorphism {M : ℕ} (h4 : 4 ∣ M) (h : 0 < M) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (a : lie_algebra_basis_structure g) :
    ∃ p : separating_model_data g M, rational_theta_series M τ p ≠ 0 ∧ ∀ i, 2 ∣ a i + vec_to_int p i := by
  obtain ⟨q, rfl⟩ : ∃ q, M = 2 * (2 * q) := h4.imp fun _ e => by omega
  obtain ⟨m, hm⟩ := theta_nonvanishing_shift hτ ((((2 * (2 * q) : ℕ) : ℂ))⁻¹ • cast_vec_int_to_rat a) 0
  rw [← unit_factor_two (by omega)] at hm
  obtain ⟨p, k, d, e⟩ := truncated_composition_in_kernel h (a + ((2 * q : ℕ) : ℤ) • m)
  refine ⟨p, scaled_theta_zero_z_eq τ p ▸ right_ne_zero_of_mul ((e τ 0).symm.trans_ne hm), fun i => ?_⟩
  obtain ⟨t, ht⟩ := d i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  push_cast at ht
  exact ⟨2 * q * t - q * m i + vec_to_int p i, by linear_combination ht⟩
theorem union_fourth_power {M : ℕ} (h2 : 2 ∣ M) (h : 0 < M) {a b c d s : lie_algebra_basis_structure g} (e : a + b + c + d = s + s) :
    ∃ (n : (fin_g_coproduct g → Fin 2) → ℕ) (p : (fin_g_coproduct g → Fin 2) → Fin 4 → separating_model_data g M), ∀ τ ∈ symm_implies g, ∀ x y z u w, x + y + z + u + w + w = 0 →
      2 ^ g * (index_map_for_local_system M τ a x * index_map_for_local_system M τ b y * index_map_for_local_system M τ c z * index_map_for_local_system M τ d u) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (index_map_for_local_system M τ (vec_to_int (p η 0)) (-(z + w)) * index_map_for_local_system M τ (vec_to_int (p η 1)) (-(u + w)) * index_map_for_local_system M τ (vec_to_int (p η 2)) (x + w) *
          index_map_for_local_system M τ (vec_to_int (p η 3)) (-(y + w))) := by
  obtain ⟨q, rfl⟩ := h2
  choose C k _ H using truncated_composition_in_kernel (g := g) h
  choose N hN using factorization_exponent_stability_result h
  let f : lie_algebra_basis_structure g → (fin_g_coproduct g → Fin 2) → lie_algebra_basis_structure g := fun a η => a + -s + (q : ℤ) • unit_factor_of_two η
  refine ⟨fun η => N (closure_transfer_across_spans (-s) (unit_factor_of_two η) + k (f a η) + k (-f b η) + k (-f c η) + k (-f d η)),
    fun η => ![C (-f c η), C (-f d η), C (f a η), C (-f b η)], fun τ hτ x y z u w e' => ?_⟩
  refine (theta_four_product_identity hτ (y := (((2 * q : ℕ) : ℂ))⁻¹ • cast_vec_int_to_rat (-s)) (by
    simp only [← smul_add, ← map_add]; rw [e]; simp) e').trans (Finset.sum_congr rfl fun η _ => ?_)
  simp only [← smul_add, ← map_add, ← unit_factor_two (show 0 < q by omega)]
  change _ * (index_map_for_local_system _ τ (f a η) _ * index_map_for_local_system _ τ (f b η) _ * index_map_for_local_system _ τ (f c η) _ * index_map_for_local_system _ τ (f d η) _) = _ * (index_map_for_local_system _ τ (vec_to_int (C (-f c η))) _ *
    index_map_for_local_system _ τ (vec_to_int (C (-f d η))) _ * index_map_for_local_system _ τ (vec_to_int (C (f a η))) _ * index_map_for_local_system _ τ (vec_to_int (C (-f b η))) _)
  rw [← scaled_theta_neg_symmetry _ _ (f b η), ← scaled_theta_neg_symmetry _ _ (f c η), ← scaled_theta_neg_symmetry _ _ (f d η), H (f a η), H (-f b η), H (-f c η), H (-f d η), hN,
    sesquilinear_form_smul_left_torus_fourier_theta_series, bilinear_form_agreement_galois_descent_theta_functions]
  simp only [Int.cast_add, add_div, exp_addition_formula]
  rw [inv_mul_eq_div, div_div, mul_comm _ (2 : ℂ)]
  ring

abbrev restrict_first_coords {R : Type} (Y : fin_g_coproduct (g + r) → R) : fin_g_coproduct g → R := Y ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
abbrev restrict_last_coords {R : Type} (Y : fin_g_coproduct (g + r) → R) : Fin r → R := (Y ∘ .inl) ∘ Fin.natAdd g
abbrev filter_mul_step {R : Type} (Y : fin_g_coproduct (g + r) → R) : Fin r → R := (Y ∘ .inr) ∘ Fin.natAdd g
theorem dot_product_split_theta_galois_valuation_bounds (u v : Fin (g + r) → ℂ) :
    u ⬝ᵥ v = u ∘ Fin.castAdd r ⬝ᵥ v ∘ Fin.castAdd r + u ∘ Fin.natAdd g ⬝ᵥ v ∘ Fin.natAdd g := Fin.sum_univ_add _
theorem symplectic_form_decomposition_theta_galois_valuation_bounds (X Y : fin_g_coproduct (g + r) → ℂ) :
    alternating_bilinear_form_siegel_parabolic_covering (J _ ℤ) X Y = alternating_bilinear_form_siegel_parabolic_covering (J _ ℤ) (restrict_first_coords X) (restrict_first_coords Y) + (filter_mul_step X ⬝ᵥ restrict_last_coords Y - restrict_last_coords X ⬝ᵥ filter_mul_step Y) := by
  rw [bilin_form_J_negation, bilin_form_J_negation, dot_product_split_theta_galois_valuation_bounds, dot_product_split_theta_galois_valuation_bounds]
  change -(restrict_first_coords X ∘ .inl ⬝ᵥ restrict_first_coords Y ∘ .inr + _) + (restrict_first_coords X ∘ .inr ⬝ᵥ restrict_first_coords Y ∘ .inl + _) = _
  ring
def gaussian_sum (T : triplet_structure (g + r)) (Y : fin_g_coproduct (g + r) → ℂ) : ℂ :=
  section_retraction_structure (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (restrict_first_coords Y) (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ filter_mul_step Y)) *
    ex (filter_mul_step Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ filter_mul_step Y - restrict_last_coords Y) / 2)
theorem gaussian_sum_expansion {T : triplet_structure (g + r)} (h : T.IsSymm) (Y : fin_g_coproduct (g + r) → ℂ) (U : (Fin g → ℤ) → Fin (g + r) → ℂ)
    (h1 : ∀ n, U n ∘ Fin.castAdd r = cast_vec_int_to_rat n - restrict_first_coords Y ∘ .inr) (h2 : ∀ n, U n ∘ Fin.natAdd g = -filter_mul_step Y) :
    gaussian_sum T Y = ∑' n, ex (U n ⬝ᵥ T *ᵥ U n / 2 + U n ⬝ᵥ Y ∘ .inl + Y ∘ .inr ⬝ᵥ Y ∘ .inl / 2) := by
  rw [gaussian_sum, gaussian_integral_series_expansion, ← tsum_mul_right]
  congr 1; ext n
  have a : ∀ {k : ℕ} (f : Fin k → _), (T *ᵥ U n) ∘ f = T.submatrix f (Fin.castAdd r) *ᵥ U n ∘ Fin.castAdd r +
      T.submatrix f (Fin.natAdd g) *ᵥ U n ∘ Fin.natAdd g := fun f => funext fun i => dot_product_split_theta_galois_valuation_bounds _ _
  have b : T.submatrix (Fin.natAdd g) (Fin.castAdd r) = (T.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ := by
    rw [transpose_submatrix, h.eq]
  rw [← exp_addition_formula, dot_product_split_theta_galois_valuation_bounds (U n), dot_product_split_theta_galois_valuation_bounds (U n), dot_product_split_theta_galois_valuation_bounds (Y ∘ .inr), a, a, b, h1, h2, mulVec_transpose]
  change ex _ = ex (_ + (_ ⬝ᵥ restrict_first_coords Y ∘ .inl + _) + (restrict_first_coords Y ∘ .inr ⬝ᵥ restrict_first_coords Y ∘ .inl + _) / 2)
  generalize cast_vec_int_to_rat n - restrict_first_coords Y ∘ .inr = u
  simp only [dotProduct_add, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_comm _ (u ᵥ* _),
    ← dotProduct_mulVec]
  congr 1; ring
theorem gaussian_sum_neg_invariant (T : triplet_structure (g + r)) (Y : fin_g_coproduct (g + r) → ℂ) : gaussian_sum T (-Y) = gaussian_sum T Y := by
  rw [gaussian_sum, gaussian_sum, show restrict_first_coords (-Y) = -restrict_first_coords Y from rfl, show filter_mul_step (-Y) = -filter_mul_step Y from rfl, show restrict_last_coords (-Y) = -restrict_last_coords Y from rfl, mulVec_neg,
    mulVec_neg, gaussian_even_symmetry, ← neg_sub', neg_dotProduct_neg]
theorem gaussian_sum_vanishing_tail (T : triplet_structure (g + r)) {Y : fin_g_coproduct (g + r) → ℂ} (h : filter_mul_step Y = 0) :
    gaussian_sum T Y = base_scale_factor (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (restrict_first_coords Y) := by
  simp [gaussian_sum, h, gaussian_integral_zero_shift, complex_exponential_at_zero_equals_one]
theorem gaussian_sum_shift_by_lattice (T : triplet_structure (g + r)) (Y : fin_g_coproduct (g + r) → ℂ) {D : fin_g_coproduct (g + r) → ℂ} {n : lie_algebra_basis_structure g} (h1 : restrict_first_coords D = cast_vec_int_to_rat n) (h2 : filter_mul_step D = 0) :
    gaussian_sum T (Y + D) = ex (reindexed_product_function n / 2 + alternating_bilinear_form_siegel_parabolic_covering (J _ ℤ) D Y / 2) * gaussian_sum T Y := by
  rw [gaussian_sum, gaussian_sum, show restrict_first_coords (Y + D) = restrict_first_coords Y + restrict_first_coords D from rfl, show filter_mul_step (Y + D) = filter_mul_step Y + filter_mul_step D from rfl,
    show restrict_last_coords (Y + D) = restrict_last_coords Y + restrict_last_coords D from rfl, symplectic_form_decomposition_theta_galois_valuation_bounds, h1, h2, add_zero, theta_shift_by_lattice_theta_galois_valuation_bounds, mul_right_comm, mul_comm (section_retraction_structure _ _ _), ← mul_assoc]
  simp only [← exp_addition_formula, dotProduct_add, dotProduct_sub, zero_dotProduct, dotProduct_comm (restrict_last_coords D)]
  congr 2; ring
section
variable {T : triplet_structure (g + r)} (h : T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ symm_implies g) {H : lie_algebra_basis_structure g → fin_g_coproduct (g + r) → ℂ}
  (h1 : ∀ m, restrict_first_coords (H m) = cast_vec_int_to_rat m) (h2 : ∀ m, filter_mul_step (H m) = 0) (h3 : ∀ m, restrict_last_coords (H m) = 0)
include h1 h2 h3
theorem gaussian_sum_half_lattice_shift (Y : fin_g_coproduct (g + r) → ℂ) (m : lie_algebra_basis_structure g) : gaussian_sum T (Y + (2 : ℂ)⁻¹ • H m) =
    section_retraction_structure (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (restrict_first_coords Y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat m)
      (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ filter_mul_step Y)) *
    ex (filter_mul_step Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ filter_mul_step Y - restrict_last_coords Y) / 2) := by
  rw [gaussian_sum, show restrict_first_coords (Y + (2 : ℂ)⁻¹ • H m) = restrict_first_coords Y + (2 : ℂ)⁻¹ • restrict_first_coords (H m) from rfl,
    show filter_mul_step (Y + (2 : ℂ)⁻¹ • H m) = filter_mul_step Y + (2 : ℂ)⁻¹ • filter_mul_step (H m) from rfl,
    show restrict_last_coords (Y + (2 : ℂ)⁻¹ • H m) = restrict_last_coords Y + (2 : ℂ)⁻¹ • restrict_last_coords (H m) from rfl, h1, h2, h3, smul_zero, add_zero, add_zero]
include h
theorem gaussian_sum_nonvanishing (Y : fin_g_coproduct (g + r) → ℂ) : ∃ m, gaussian_sum T (Y + (2 : ℂ)⁻¹ • H m) ≠ 0 :=
  (theta_nonvanishing_shift h _ _).imp fun m a => (gaussian_sum_half_lattice_shift h1 h2 h3 Y m).trans_ne (mul_ne_zero a (complex_exp_ne_zero_torus_fourier_theta_series _))
theorem gaussian_sum_multiplication_formula {a b c d y : fin_g_coproduct (g + r) → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (gaussian_sum T a * gaussian_sum T b * gaussian_sum T c * gaussian_sum T d) = ∑ m : fin_g_coproduct g → Fin 2, ex (alternating_bilinear_form_siegel_parabolic_covering (J _ ℤ) y (H (unit_factor_of_two m)) / 2) *
      (gaussian_sum T (a + y + (2 : ℂ)⁻¹ • H (unit_factor_of_two m)) * gaussian_sum T (b + y + (2 : ℂ)⁻¹ • H (unit_factor_of_two m)) * gaussian_sum T (c + y + (2 : ℂ)⁻¹ • H (unit_factor_of_two m)) *
        gaussian_sum T (d + y + (2 : ℂ)⁻¹ • H (unit_factor_of_two m))) := by
  have e1 : restrict_first_coords a + restrict_first_coords b + restrict_first_coords c + restrict_first_coords d + restrict_first_coords y + restrict_first_coords y = 0 := congrArg restrict_first_coords e
  have e2 : filter_mul_step a + filter_mul_step b + filter_mul_step c + filter_mul_step d + filter_mul_step y + filter_mul_step y = 0 := congrArg filter_mul_step e
  have g_inverse_lipschitz : restrict_last_coords a + restrict_last_coords b + restrict_last_coords c + restrict_last_coords d + restrict_last_coords y + restrict_last_coords y = 0 := congrArg restrict_last_coords e
  have x1 : ∀ x, restrict_first_coords (x + y) = restrict_first_coords x + restrict_first_coords y := fun _ => rfl
  have c0_prime_bound : ∀ x, filter_mul_step (x + y) = filter_mul_step x + filter_mul_step y := fun _ => rfl
  have n0_times_c0_cubed_bound : ∀ x, restrict_last_coords (x + y) = restrict_last_coords x + restrict_last_coords y := fun _ => rfl
  simp only [gaussian_sum_half_lattice_shift h1 h2 h3, symplectic_form_decomposition_theta_galois_valuation_bounds, h1, h2, h3, dotProduct_zero, sub_zero, add_zero, x1, c0_prime_bound, n0_times_c0_cubed_bound, mulVec_add, neg_add,
    add_sub_add_comm]
  simp only [gaussian_sum]
  generalize T.submatrix (Fin.castAdd r) (Fin.natAdd g) = Z, T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W
  have z := congrArg (Z *ᵥ ·) e2
  have w := congrArg (W *ᵥ ·) e2
  simp only [mulVec_add, mulVec_zero] at z w
  have R := theta_four_product_identity h e1 (p := -(Z *ᵥ filter_mul_step a)) (q := -(Z *ᵥ filter_mul_step b)) (s := -(Z *ᵥ filter_mul_step c)) (t := -(Z *ᵥ filter_mul_step d)) (w := -(Z *ᵥ filter_mul_step y))
    (by linear_combination -z)
  have q := congrArg (fun t => ex (t / 2)) (dot_product_shift_identity_galois_descent_theta_functions e2 (a' := W *ᵥ filter_mul_step a - restrict_last_coords a) (b' := W *ᵥ filter_mul_step b - restrict_last_coords b) (c' := W *ᵥ filter_mul_step c - restrict_last_coords c)
    (d' := W *ᵥ filter_mul_step d - restrict_last_coords d) (p' := W *ᵥ filter_mul_step y - restrict_last_coords y) (by linear_combination w - g_inverse_lipschitz))
  simp only [add_div, exp_addition_formula] at q
  refine Eq.trans (by ring) ((congrArg₂ (· * ·) R q.symm).trans ((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun m _ => by ring)))
end

end theta_series_lie_algebra.compatible_complex_real_algebra_structure
