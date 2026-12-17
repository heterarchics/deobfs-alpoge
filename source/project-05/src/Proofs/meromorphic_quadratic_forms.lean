import Proofs.analytic_system_height_bound
import Proofs.lattice_reduction_bounds

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

open NumberField Height Module multivariable_power_series_bounds

variable {g N M : ℕ}

theorem log_height_bound_main_matrix_quadratic_forms (hP : theta_function_recurrence) (hC : nonvanishing_theta_entry) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
      l χ u w (α β : ℂ),
      valid_kahler_potential Ω → covering_condition_matrix_quadratic_forms_3 χ → α ≠ 0 →
        tree_eval N M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) χ (gaussian_sum_kernel Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      tree_eval N M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) χ (gaussian_sum_kernel Ω) ∘ .inr ∘ .inr = β • (i ∘ w) →
        logHeight u ≤ logHeight w + c * finrank ℚ L) :
    schmidt_blow_up_height_bound g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, kappa_witness_2, hy⟩ := z.polarization_condition_dual_rational_subgroup
  obtain ⟨χ, m, n⟩ := exists_injective_map_nonvanishing hP hC hM h₄ z.symmetric_implies
  have sc_nnreal (b) : gauss_sum_shifted z.Ω (scale_lattice_point b) = κ * z.i (z.y b) := congrFun hy b
  have derivation_ideal_power (b) : gaussian_sum_kernel z.Ω (scale_lattice_point b) none = κ * z.i (z.y b) :=
    (hP g _ z.symmetric_implies _).1.trans (sc_nnreal b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [sc_nnreal, o, map_zero, mul_zero])
  have norm_quotient_bound : four_times_four_pow_g g ≠ 0 := by
    unfold four_times_four_pow_g
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * four_times_four_pow_g g + 1)) (fun x =>
    (w ^ four_times_four_pow_g g) x.1 * z.y x.2)
    ((∏ c, gauss_sum_shifted z.Ω (scale_lattice_point (χ c))) ^ 4 * κ ^ ((g + 2) * four_times_four_pow_g g + 1))
      ((M ^ g * μ) ^ four_times_four_pow_g g * κ) z.symmetric_implies m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ kappa_witness_2))
    (funext fun b => by simp [tree_eval, derivation_ideal_power, sc_nnreal, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * construction_of_derivation N z.Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l) I) ^ four_times_four_pow_g g * gaussian_sum_kernel z.Ω
        (scale_lattice_point b) none = _
      simp only [hw, derivation_ideal_power, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply,
        map_pow, mul_pow]
      ring)
  have residual_vector := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ four_times_four_pow_g g) x.1 * z.y x.2) ≤ four_times_four_pow_g g * logHeight w +
    logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ four_times_four_pow_g g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using residual_vector
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ four_times_four_pow_g g := Nat.one_le_cast.2 norm_quotient_bound.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_composition_matrix_quadratic_forms_2 {α : Type} [Primcodable α] {g M R : α →
    ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => bound_expression_g_M_R (g x) (M x) (R x) := by
  unfold bound_expression_g_M_R exponential_bound_parameter aux_bound_g factorial_power_bound_result linear_times_four_times_four_pow_g_plus_one four_times_four_pow_g
  fun_prop

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

open multivariable_power_series_bounds

variable {g N M : ℕ} {a : phase_space_pair (Fin g)} {χ : pair_of_fin_functions (Fin g) 2 →
    pair_of_fin_functions (Fin g) M} {γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)}

private theorem meromorphic_function_construction (hP : theta_function_recurrence) (hE : theta_modular_invariance) (hM : M ≠ 0) (h₂ : Even M)
    (ha : congruent_mod_lattice_matrix_quadratic_forms_3 M a 0) (j : Option (Fin g)) :
      bounded_order_power_series_expansion {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (scaled_symmetric_matrix M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.gamma_entry_root_of_unity_factor hP hM h₂ ha
  refine ((hE g M b j).is_of_fin_order_mul_const (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by
    omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem ratio_is_of_fin_order (hM : M ≠ 0) {a' : phase_space_pair (Fin g)} (ha : congruent_mod_lattice_matrix_quadratic_forms_3 M a 0)
    (ha' : congruent_mod_lattice_matrix_quadratic_forms_3 M a' 0) :
    IsOfFinOrder (complex_exponential_factor (symplectic_form_gaussian_sum_identities a' a)) := by
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 ha
  obtain ⟨l', rfl⟩ := congruence_zero_iff_lattice.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [complex_exponential_factor, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [symplectic_form_gaussian_sum_identities, scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair, dotProduct, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem meromorphic_function_from_divisor (hP : theta_function_recurrence) (hE : theta_modular_invariance) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (ha : congruent_mod_lattice_matrix_quadratic_forms_3 M a 0) (i : phase_space_sum_type g N M) :
      bounded_order_power_series_expansion {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)} (aux_bound_g g)
      fun ξ => tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (scaled_symmetric_matrix M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : pair_of_fin_functions (Fin g) n), n ∣ M → congruent_mod_lattice_matrix_quadratic_forms_3 M (scale_lattice_point b) 0 :=
    fun b hn => by
    simpa using (congruence_shift_by_lattice 0 b).congruence_divisibility_trans hM hn
  have h₀ : ∀ b : pair_of_fin_functions (Fin g) M,
    bounded_order_power_series_expansion {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)} (2 * g + 2) fun ξ =>
    γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (scaled_symmetric_matrix M ξ) (scale_lattice_point b) none :=
    fun b => by simpa using meromorphic_function_construction hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((bounded_order_power_series_expansion.finset_prod_x fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      ← hn',
      aux_bound_g, linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e),
      Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := bounded_order_power_series_expansion.det (F := fun ξ => of fun i j =>
      complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (scaled_symmetric_matrix M ξ) (a + scale_lattice_point (I i)) j)) fun i
        j =>
        (meromorphic_function_construction hP hE hM h₂ (((congruence_shift_by_lattice a (I i)).congruence_divisibility_trans hM hN).trans
          ha) j).is_of_fin_order_mul_const
          (ratio_is_of_fin_order hM ha (hp _ hN))
    refine (((hd.pow (four_times_four_pow_g g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [tree_eval, mul_left_comm (complex_exponential_factor _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (scaled_symmetric_matrix M ξ)
          (a + scale_lattice_point (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', aux_bound_g, linear_times_four_times_four_pow_g_plus_one, ← he]
      generalize four_times_four_pow_g g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e),
        Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : phase_space_pair (Fin g)}
  {χ : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) M} {γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)}

theorem lift_satisfies_matrix_quadratic_forms (b : pair_of_fin_functions (Fin g) N) :
    congruent_mod_lattice_matrix_quadratic_forms_3 N (scale_lattice_point b) (0 : phase_space_pair (Fin g)) := by
  simpa using congruence_shift_by_lattice (0 : phase_space_pair (Fin g)) b

theorem phase_map_structure_matrix_quadratic_forms_3.norm_map_invariance (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) (a : phase_space_pair (Fin g))
    (j : Option (Fin g)) :
    ‖γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω a j‖ = ‖gaussian_sum_kernel Ω (γ.map a) j‖ := by
  rw [phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, norm_mul, γ.phase_norm_one, one_mul]

theorem norm_of_composed_function (I : Option (Fin g) → pair_of_fin_functions (Fin g) N) (b : pair_of_fin_functions (Fin g) M) :
    ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖determinant_of_submatrix Ω fun i => γ.map (a + scale_lattice_point (I i))‖) ^ four_times_four_pow_g g * ‖γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3
        Ω (scale_lattice_point b) none‖ := by
  have e : (of fun i j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω
    (a + scale_lattice_point (I i)) j) =
      of fun i j =>
        (complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase (a + scale_lattice_point
          (I i))) * gaussian_sum_kernel Ω (γ.map (a + scale_lattice_point (I i))) j := by
    ext i j
    simp only [of_apply, phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, mul_assoc]
  have p : ‖∏ i, complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase
    (a + scale_lattice_point (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_eq_one_matrix_quadratic_forms, γ.phase_norm_one, one_mul]
  simp only [tree_eval]
  rw [e, det_scaled_matrix_eq_prod_times, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow,
    Complex.norm_natCast]

theorem phase_map_structure_matrix_quadratic_forms_3.exists_norm_preserving_shift (hP : theta_function_recurrence) (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) (hN : N ≠ 0)
    (sym_implies : valid_kahler_potential Ω) (a : phase_space_pair (Fin g))
    (I : Option (Fin g) → pair_of_fin_functions (Fin g) N) : ∃ J : Option (Fin g) → pair_of_fin_functions (Fin g) N,
      ‖determinant_of_submatrix Ω fun i => γ.map (a + scale_lattice_point (J i))‖ = ‖determinant_of_submatrix Ω fun i =>
        γ.map a + scale_lattice_point (I i)‖ := by
  choose J left_kernel_of_one_minus_eps using fun i => γ.congruence_map_shift a hN (I i)
  exact ⟨J, norm_invariant_under_equiv_matrix_quadratic_forms hP sym_implies left_kernel_of_one_minus_eps⟩

theorem derivative_factorization {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ
      (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem reduction_set_properties_matrix_quadratic_forms_3.composed_function_nonzero (hP : theta_function_recurrence) (hA : reduction_preserves_phase_equivalence) (hC : nonvanishing_theta_entry)
    (h : reduction_set_properties_matrix_quadratic_forms_3 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (sym_implies : valid_kahler_potential Ω) :
      tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.exists_nonvanishing_shift_matrix_quadratic_forms_4 hP hA hN₀ sym_implies (γ.map a)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := γ.exists_norm_preserving_shift hP hN₀ sym_implies a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω sym_implies 0
  obtain ⟨b, hb⟩ := γ.even_congruence_lattice_image hM h₂ (hq.congruence_divisibility_trans hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.equiv_scalar_root_of_unity hP
  intro e
  have e' : ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) (.inr (.inr (J, b)))‖ = 0 :=
    norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_of_composed_function, left_kernel_of_one_minus_eps, γ.norm_map_invariance, hj Ω sym_implies, norm_mul, hη, one_mul,
    (hP g Ω sym_implies q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM))
    (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem reduction_set_properties_matrix_quadratic_forms_3.imaginary_part_bounded (hP : theta_function_recurrence) (hB : theta_function_polynomial_bound_matrix_quadratic_forms_2) (h : reduction_set_properties_matrix_quadratic_forms_3 N R F) (hR : R ≠ 0)
    (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : covering_condition_matrix_quadratic_forms_3 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) ∘ .inr ∘ .inr‖ ≤ ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω)
        (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with b_def
  set A : ℝ := δ * ((M ^ g * c) ^ four_times_four_pow_g g * (1 / 2)) with ha_def_2
  set K : ℝ := (C * B ^ (Fintype.card (pair_of_fin_functions (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * four_times_four_pow_g g +
    1) with h_k_def_2
  have m_pos_x : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have h_num_ne_zero : 0 < A := by positivity
  have hu : 0 < 4 * t - four_times_four_pow_g g * s := by
    simp only [four_times_four_pow_g, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - four_times_four_pow_g g * s), fun Ω sym_implies b hb => ?_⟩
  have hS := h.symmetric_implies Ω sym_implies
  obtain ⟨hW, q, hq, hT⟩ := hd Ω sym_implies
  set T := Ω.trace.im
  have hasFDeriv_im_of_hasDerivAt : imaginary_part_coercivity (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.imaginary_part_bound Ω sym_implies x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have height_bound_bilinear : ∀ x, ‖γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_map_invariance]
    exact hB g R Ω hR hasFDeriv_im_of_hasDerivAt _ _
  have low : A * Real.exp (-(four_times_four_pow_g g * s) * T) ≤ δ * ‖tree_eval N M a χ
    (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := γ.exists_norm_preserving_shift hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.exists_large_gamma_entry hP hM h₂ hN sym_implies γ
    have e : A * Real.exp (-(four_times_four_pow_g g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ four_times_four_pow_g g * (1 / 2)) := by
      rw [show -(four_times_four_pow_g g * s) * T = four_times_four_pow_g g * (-s * T) by ring, Real.exp_nat_mul, ha_def_2]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_of_composed_function, left_kernel_of_one_minus_eps]
    gcongr
  have up : ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : congruent_mod_lattice_matrix_quadratic_forms_3 4 (γ.map.symm q) 0 := by
      rw [← γ.congruence_iff_mapped, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.congruence_divisibility_trans (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.congruence_iff_mapped, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (scale_lattice_point (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_map_invariance, (hP g Ω hS _).1]
      exact hT _ hc₀
    have lower_step_map : ∏ c ∈ Finset.univ.erase c₀,
      ‖γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (scale_lattice_point (χ c)) none‖ ≤ B ^ (Fintype.card
      (pair_of_fin_functions (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => height_bound_bilinear _
    have all : ‖∏ c, γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (scale_lattice_point (χ c)) none‖ ≤ C * Real.exp
      (-t * T) * B ^ (Fintype.card (pair_of_fin_functions (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small lower_step_map (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card
      (pair_of_fin_functions (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * four_times_four_pow_g g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_k_def_2]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [tree_eval]
    rw [norm_mul, norm_pow, norm_pow]
    have := height_bound_bilinear (scale_lattice_point b)
    gcongr
  have key : A * Real.exp ((4 * t - four_times_four_pow_g g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add,
      show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - four_times_four_pow_g g * s) * T = -(four_times_four_pow_g g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_num_ne_zero]
  have := Real.add_one_le_exp ((4 * t - four_times_four_pow_g g * s) * T)
  nlinarith

theorem reduction_set_properties_matrix_quadratic_forms_3.symmetric_matrix_is_zero (hP : theta_function_recurrence) (h : reduction_set_properties_matrix_quadratic_forms_3 N R F) (hM : M ≠ 0)
    (h₂ : Even M)
    (hN : N ∣ M) (sym_implies : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (morphism_evaluation_at_points : Z.IsSymm)
    (of_target : ∀ᶠ t : ℂ in nhds 0, valid_kahler_potential (Ω + t • Z))
    (diff : ∀ b : pair_of_fin_functions (Fin g) M, DifferentiableAt ℂ (fun t : ℂ =>
      gauss_sum_shifted (Ω + t • Z) (scale_lattice_point b)) 0)
    (ne : tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (Ω + t • Z)) (.inr (.inr l)))
      (c * tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, kernel_nonzero⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ =>
    γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (Ω + t • Z) (scale_lattice_point b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.gamma_entry_root_of_unity_factor hP hM h₂ (lift_satisfies_matrix_quadratic_forms b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [of_target] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := derivative_factorization (c := c) (b₀ := b₀)
    (f := fun (b : pair_of_fin_functions (Fin g) M) (t : ℂ) =>
      γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (Ω + t • Z) (scale_lattice_point b) none)
    (w := fun t : ℂ =>
      (M ^ g * (of fun i j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3
        (Ω + t • Z) (a + scale_lattice_point (I i)) j).det) ^
      four_times_four_pow_g g)
    (fun b => by simpa only [tree_eval, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [tree_eval, zero_smul, add_zero, Function.comp, Pi.zero_apply] using kernel_nonzero)
  refine h.fderiv_condition Ω sym_implies c' Z morphism_evaluation_at_points fun b => ?_
  obtain ⟨b', hb'⟩ :=
    γ.even_congruence_lattice_image hM h₂ ((lift_satisfies_matrix_quadratic_forms b).congruence_divisibility_trans hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.equiv_scalar_root_of_unity hP
  have hu : γ.phase (scale_lattice_point b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.phase_norm_one, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', valid_kahler_potential Ω' →
    gauss_sum_shifted Ω' (scale_lattice_point b) = (γ.phase (scale_lattice_point b') * η)⁻¹ * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω'
    (scale_lattice_point b') none := fun Ω' h' => by
    rw [phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (scale_lattice_point b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => gauss_sum_shifted (Ω + t • Z) (scale_lattice_point b)) (by
      filter_upwards [of_target] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.symmetric_implies Ω sym_implies), zero_smul, add_zero]
  ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

open multivariable_power_series_bounds Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem reduction_set_properties_matrix_quadratic_forms_3.divisibility_congruence_result (hP : theta_function_recurrence) (hA : reduction_preserves_phase_equivalence) (hC : nonvanishing_theta_entry)
    (hB : theta_function_polynomial_bound_matrix_quadratic_forms_2)
    (hE : theta_modular_invariance) (h : reduction_set_properties_matrix_quadratic_forms_3 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    schmidt_blow_up_height_bound g N M (auxiliary_height_coefficient (bound_expression_g_M_R g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine log_height_bound_main_matrix_quadratic_forms hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β sym_implies hχ hα hu hw =>
    ?_
  have ha : congruent_mod_lattice_matrix_quadratic_forms_3 M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) 0 := congruence_zero_iff_lattice.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := finite_covering_of hP hM h₂ hN ha χ
  have red : ∀ Ω, valid_kahler_potential Ω → ∃ s ξ, scaled_symmetric_matrix M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      tree_eval N M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) χ (gaussian_sum_kernel Ω) = c • tree_eval N M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) χ
        ((δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_3 (scaled_symmetric_matrix M ξ)) := fun Ω sym_implies => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω sym_implies
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' sym_implies st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := surjectivity_of_matrix_map hM (h.symmetric_implies _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.symmetric_implies _ hF) ▸ h₃.proportional_under_equiv hP sym_implies (h.symmetric_implies _ hF)⟩
  have back : ∀ s Ω', valid_kahler_potential Ω' → ∃ Ω, valid_kahler_potential Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      tree_eval N M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) χ ((δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω') = c • tree_eval N M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) χ (gaussian_sum_kernel Ω) :=
        fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.proportional_under_equiv (N := N) (a := scaled_lattice_vector_matrix_quadratic_forms_3 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (phase_space_sum_type g N M) S (bound_expression_g_M_R g M R) :=
    { domain := {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)}
      reduced := {ξ | scaled_symmetric_matrix M ξ ∈ F}
      value := fun s ξ => tree_eval N M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) χ ((δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_3 (scaled_symmetric_matrix M ξ))
      pos := by unfold bound_expression_g_M_R; positivity
      sym2_card_le_succ_sq := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      finite_cardinality_bound_twist_data_group_structure := card.trans (by unfold bound_expression_g_M_R; omega)
      isOpen := is_open_positive_definite_set
      isPreconnected := is_preconnected_positive_definite_set
      h_reduced_subset := fun ξ hξ => h.symmetric_implies _ hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positivity_preserved_under_imaginary_shift hξ ht
      weakly_holomorphic_modular_forms := fun s i => (meromorphic_function_from_divisor hP hE hM h₂ hN ha i).mono (by
        unfold bound_expression_g_M_R; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.proportional_under_equiv (N := N) (a := scaled_lattice_vector_matrix_quadratic_forms_3 M l) (χ := χ) hP h₁ h₃
        obtain ⟨index_map_2, rfl⟩ := surjectivity_of_matrix_map hM h₃.1
        exact ⟨index_map_2, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', index_map_2, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', index_map_2, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.imaginary_part_bound _ hξ).shift hR (B := bound_expression_g_M_R g M R) (by
          unfold bound_expression_g_M_R; omega) ht
        refine ⟨k.sign_of_bool (by positivity), fun s => (norm_bound_matrix_quadratic_forms_3 hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.lower_bound_on_norm_product (a := scaled_lattice_vector_matrix_quadratic_forms_3 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (factorial_power_bound_result g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ linear_times_four_times_four_pow_g_plus_one g * factorial_power_bound_result g M R ≤ bound_expression_g_M_R g M R by
          unfold bound_expression_g_M_R; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ bound_expression_g_M_R g M R := by unfold bound_expression_g_M_R; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω sym_implies
  refine height_inequality_bound_multivariable_power_series_bounds_3 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.symmetric_implies _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤
          (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by
            gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have of_target : ∀ᶠ t : ℂ in 𝓝 0, valid_kahler_potential (scaled_symmetric_matrix M (ξ + t • v)) :=
      line.continuousAt.eventually (is_open_positive_definite_set.mem_nhds (by simpa using h.symmetric_implies _ hξ))
    refine sym2_to_matrix_injective hM (h.symmetric_matrix_is_zero (a := scaled_lattice_vector_matrix_quadratic_forms_3 M l) (χ := χ)
      (γ := δ s) (c := c)
      hP hM h₂ hN hξ (operator_symmetry v)
      (by simpa only [matrix_map_linearity] using of_target) (fun b => ?_)
      (h.composed_function_nonzero hP hA hC hM h₂ hN (h.symmetric_implies _ hξ)) fun j => by
        simp only [← matrix_map_linearity]; exact hd j)
    have and_of_pred := (hE g M b none).choose_spec.1.system_value_analytic is_open_positive_definite_set _ of_target.self_of_nhds
    refine (and_of_pred.differentiableAt.comp 0 line).congr_of_eventuallyEq (of_target.mono fun t ht => ?_)
    simp only [← matrix_map_linearity, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.imaginary_part_bounded (a := scaled_lattice_vector_matrix_quadratic_forms_3 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, is_compact_preimage_under_map hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.composed_function_nonzero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem computable_good_parameters_exist : computable_good_parameters := by
  obtain ⟨N, R, h₁, h₂, h⟩ := zmod_witt_cast_ring_homomorphism
  refine ⟨N, fun g M => auxiliary_height_coefficient (bound_expression_g_M_R g M (R g)), h₁, auxiliary_height_coefficient_computable.comp
    (computable_composition_matrix_quadratic_forms_2 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.holds_matrix_quadratic_forms_4 theta_function_multiplicative_recurrence reduction_implies_equivalence_holds h₃, fun M hM hN =>
    hF.divisibility_congruence_result theta_function_multiplicative_recurrence reduction_implies_equivalence_holds theta_series_nonvanishing_entry theta_function_polynomial_bound_matrix_quadratic_forms_3 theta_modular_invariance_main h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end matrix_quadratic_forms

end
