import Proofs.theta_function_exp_sum_bound
import Proofs.lattice_congruence_mod

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}

private theorem root_of_unity_sum_single_index (hN : N ≠ 0) (l : ℤ) :
    ∑ b : Fin N, complex_exponential_factor (2 * ((l : ℂ) * (b : ℕ)) / N) = if (N : ℤ) ∣ l then (N : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := exp (2 * Real.pi * I / N) with zeta_m
  have h1 : ∀ b : ℕ, complex_exponential_factor (2 * ((l : ℂ) * b) / N) = (ζ ^ l) ^ b := fun b => by
    rw [zeta_m, ← exp_int_mul, ← exp_nat_mul, complex_exponential_factor]; congr 1; ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ N = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one,
        _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem root_of_unity_sum_multidim_matrix_quadratic_forms (hN : N ≠ 0) (l : ν → ℤ) :
    ∑ b : ν → Fin N, complex_exponential_factor (2 * (∑ i, (l i : ℂ) * (b i : ℕ)) / N) =
    if ∀ i, (N : ℤ) ∣ l i then (N : ℂ) ^ Fintype.card ν else 0 := by
  simp only [Finset.mul_sum, Finset.sum_div, complex_exp_sum_eq_prod]
  rw [← Fintype.prod_sum fun i (b : Fin N) => complex_exponential_factor (2 * ((l i : ℂ) * (b : ℕ)) / N)]
  simp only [root_of_unity_sum_single_index hN]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem poisson_summation_multidim_matrix_quadratic_forms (hN : N ≠ 0) {f : (ν → ℤ) → ℂ} (hf : Summable f) (q : ν → ℤ) :
    ∑ s : ν → Fin N, ∑' l, f l * complex_exponential_factor (2 * (∑ i, ((l i - q i : ℤ) : ℂ) * (s i : ℕ)) / N) =
      (N : ℂ) ^ Fintype.card ν * ∑' n : ν → ℤ, f fun i => q i + N * n i := by
  have hs : ∀ s : ν → Fin N,
      Summable fun l => f l * complex_exponential_factor (2 * (∑ i, ((l i - q i : ℤ) : ℂ) * (s i : ℕ)) / N) :=
        fun s => by
    refine Summable.of_norm (hf.norm.congr fun l => ?_)
    have := norm_eq_one_matrix_quadratic_forms (2 * (∑ i, ((l i - q i : ℤ) : ℝ) * (s i : ℕ)) / N)
    push_cast at this ⊢
    rw [norm_mul, this, mul_one]
  have hi : Function.Injective fun (n : ν → ℤ) i => q i + N * n i := fun n n' h => funext fun i =>
    mul_left_cancel₀ (Int.natCast_ne_zero.2 hN) (add_left_cancel (congrFun h i))
  rw [← Summable.tsum_finsetSum fun s _ => hs s]
  simp only [← Finset.mul_sum, root_of_unity_sum_multidim_matrix_quadratic_forms hN]
  rw [← hi.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun n => ?_
    rw [ite_eq_left fun i => ⟨n i, by simp⟩, mul_comm]
  · intro l hl
    have h : ∀ i, (N : ℤ) ∣ l i - q i := by
      by_contra h
      exact hl (by simp only [ite_eq_right h, mul_zero])
    choose n hn using h
    exact ⟨n, funext fun i => by simp only [← hn i]; ring⟩

theorem bounded_coefficient_matrix_approximation (hN : N ≠ 0) (a : phase_space_pair ν) (m : ν → ℤ) :
    ∃ c : pair_of_fin_functions ν N → ℂ, ∑ b, ‖c b‖ ≤ 1 ∧
    ∀ (Ω : Matrix ν ν ℂ) (K : ℕ) (p : (ν → ℝ) → ℂ), imaginary_form_dominates K Ω → exp_growth_bound_matrix_quadratic_forms p →
      ∑ b, c b * bilinear_phase_function Ω (a + scale_lattice_point b) p = theta_series_sum_matrix_quadratic_forms N Ω a.2 (fun i =>
        a.1 i + m i / N) p := by
  have morphism_evaluation_at_points : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  have hR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hC : (N : ℂ) ^ Fintype.card ν ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hN)
  obtain ⟨r, q, hm⟩ : ∃ (r : ν → Fin N) (q : ν → ℤ), ∀ i, m i = (r i : ℕ) + N * q i := by
    refine ⟨fun i => ⟨(m i % N).toNat, ?_⟩, fun i => m i / N, fun i => ?_⟩
    · have := Int.emod_lt_of_pos (m i) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hN))
      have := Int.emod_nonneg (m i) morphism_evaluation_at_points
      omega
    · simp [Int.toNat_of_nonneg (Int.emod_nonneg (m i) morphism_evaluation_at_points), Int.emod_add_mul_ediv]
  set u : ν → ℝ := fun i => a.1 i + (r i : ℝ) / N with hu
  let θ : (ν → Fin N) → ℝ :=
    fun s => ∑ i, (u i * (a.2 i + (s i : ℝ) / N) - 2 * (u i + q i) * ((s i : ℝ) / N))
  refine ⟨fun b => if b.1 = r then ((N : ℂ) ^ Fintype.card ν)⁻¹ * complex_exponential_factor (θ b.2) else 0, ?_,
    fun Ω K p k hp => ?_⟩
  · simp [Fintype.sum_prod_type, apply_ite norm, norm_eq_one_matrix_quadratic_forms, Finset.sum_ite_eq',
      Finset.sum_comm (γ := ν → Fin N), hN]
  · have hf := k.summable_shifted_product hp one_ne_zero a.2 u
    have key := poisson_summation_multidim_matrix_quadratic_forms hN hf q
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, mul_assoc, ← Finset.mul_sum]
    rw [inv_mul_eq_iff_eq_mul₀ hC]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (key.trans ?_)
    · rw [bilinear_phase_function, theta_series_sum_matrix_quadratic_forms, ← mul_assoc, ← tsum_mul_left]
      refine tsum_congr fun l => ?_
      have h1 : (a + scale_lattice_point (r, s)).1 = u := rfl
      have h2 : (a + scale_lattice_point (r, s)).2 = fun i => a.2 i + (s i : ℝ) / N := rfl
      rw [h1, h2, mul_left_comm, mul_assoc, mul_assoc, quadratic_form_complex_matrix_quadratic_forms, quadratic_form_complex_matrix_quadratic_forms, ← is_additive_to_multiplicative,
        ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
      congr 2
      rw [← add_assoc, add_left_comm, add_assoc (_ ⬝ᵥ _), add_right_inj]
      simp only [θ, embed_real_to_complex_gaussian_sum_identities, dotProduct, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_neg_distrib, ofReal_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    · have h3 : ∀ n : ν → ℤ, (fun i => u i + ((1 : ℕ) : ℝ) * ((q i + N * n i : ℤ) : ℝ)) =
          fun i => a.1 i + m i / N + N * n i := fun n => funext fun i => by
        rw [hm i, hu]
        push_cast
        field_simp
        ring
      simp only [theta_series_sum_matrix_quadratic_forms, h3]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem lower_bound_on_M (hM : def_factorial_power_bound g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold def_factorial_power_bound at hM
  nlinarith

private theorem exponential_polynomial_bound_matrix_quadratic_forms (hM : def_factorial_power_bound g ≤ M) :
    Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast lower_bound_on_M hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem exp_lt_half (hM : def_factorial_power_bound g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast lower_bound_on_M hM
  have := exponential_polynomial_bound_matrix_quadratic_forms hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem constant_one_evaluation_equals_gauss_sum (h : Ω.IsSymm) (a : phase_space_pair (Fin g)) :
    (bilinear_phase_function Ω a fun _ => 1) = gauss_sum_shifted Ω a :=
  (partial_theta_as a none).symm.trans (theta_none_identity h a)

private theorem hermite_reduction_conditions.approximation_error_bound_matrix_quadratic_forms_2 (h : hermite_reduction_conditions Ω) (hM : def_factorial_power_bound g ≤ M) {p : (Fin g →
    ℝ) → ℂ} (hp : exp_growth_bound_matrix_quadratic_forms p)
    {c : ℂ} (k : ∀ b : pair_of_fin_functions (Fin g) M, bilinear_phase_function Ω (scale_lattice_point b) p = c * bilinear_phase_function Ω
      (scale_lattice_point b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have transfer_integral_closure := lower_bound_on_M hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := bounded_coefficient_matrix_approximation (N := M) (by omega) (0 : phase_space_pair (Fin g)) m
  have one : exp_growth_bound_matrix_quadratic_forms fun _ : Fin g → ℝ => 1 := option_elim_has_property none
  have e₁ := hu Ω _ p h.gen_set_at_j hp
  have e₂ := hu Ω _ _ h.gen_set_at_j one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have boolean_component_weight (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.approximation_error_bound_matrix_quadratic_forms_3 hM boolean_component_weight hp 0
  have b₂ := h.approximation_error_bound_matrix_quadratic_forms_3 hM boolean_component_weight one 0
  have e : theta_series_sum_matrix_quadratic_forms M Ω 0 (fun i => m i / M) p = c * theta_series_sum_matrix_quadratic_forms M Ω 0 (fun i => m i / M) fun _ =>
    1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have quaternion_complex_linear_matrix : 0 < ‖quadratic_form_complex_matrix_quadratic_forms Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (complex_exp_never_zero _)
  rw [e] at b₁
  generalize theta_series_sum_matrix_quadratic_forms M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (quadratic_form_complex_matrix_quadratic_forms Ω 0 fun i => m i / M) = G at b₁ b₂ quaternion_complex_linear_matrix
  refine le_of_mul_le_mul_right ?_ quaternion_complex_linear_matrix
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem hermite_reduction_conditions.norm_product_lt_one (h : hermite_reduction_conditions Ω) (hM : def_factorial_power_bound g ≤ M)
    {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : pair_of_fin_functions (Fin g) M,
      bilinear_phase_function Ω (scale_lattice_point b) (fun x =>
        embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ D *ᵥ embed_real_to_complex_gaussian_sum_identities x) = c * bilinear_phase_function Ω (scale_lattice_point b) fun _ =>
          1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := lower_bound_on_M hM; omega]
  have hδ := exp_lt_half hM
  have h_delta_prime_bound := exponential_polynomial_bound_matrix_quadratic_forms hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.approximation_error_bound_matrix_quadratic_forms_2 hM (bounded_matrix_quadratic_form_matrix_quadratic_forms_3 d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ h_delta_prime_bound δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [embed_real_to_complex_gaussian_sum_identities, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : embed_real_to_complex_gaussian_sum_identities (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [embed_real_to_complex_gaussian_sum_identities, div_eq_inv_mul]
    have := (norm_le_norm_sub_add _ c).trans (add_le_add (key m hm) c0)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul, norm_inv,
      norm_natCast,
      inv_mul_le_iff₀ m0, inv_mul_le_iff₀ m0] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_pos δ0 (pow_pos m0 2)).le (sub_nonneg.2 c1)]
  have cast (l : Fin g) : (fun i => ((Pi.single l 1 : Fin g → ℤ) i : ℂ)) = Pi.single l 1 := by
    funext i
    simp [Pi.single_apply]
  have small (l i : Fin g) : |(Pi.single l 1 : Fin g → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have diag (l : Fin g) : ‖D l l‖ ≤ 4 * δ * M ^ 2 := by
    simpa [cast] using bound (Pi.single l 1) fun i => (small l i).trans one_le_two
  have off : ‖D i i + D j j + 2 * D i j‖ ≤ 4 * δ * M ^ 2 := by
    have := bound (Pi.single i 1 + Pi.single j 1) fun l =>
      (abs_add_le _ _).trans ((add_le_add (small i l) (small j l)).trans_eq one_add_one_eq_two)
    have e : (fun l => ((Pi.single i 1 + Pi.single j 1 : Fin g → ℤ) l : ℂ)) = Pi.single i 1 +
      Pi.single j 1 := by
      rw [← cast, ← cast]
      funext l
      simp
    rw [e] at this
    convert this using 2
    simp [mulVec_add, hD.apply i j]
    ring
  have two : ‖2 * D i j‖ ≤ ‖D i i + D j j + 2 * D i j‖ + ‖D i i‖ + ‖D j j‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    congr 1
    ring
  rw [norm_mul, Complex.norm_ofNat] at two
  linarith [diag i, diag j]

theorem hermite_reduction_conditions.existence_large_norm_shift (h : hermite_reduction_conditions Ω) (hM : def_factorial_power_bound g ≤ M) :
    ∃ b : pair_of_fin_functions (Fin g) M, 1 / 2 ≤ ‖gauss_sum_shifted Ω (scale_lattice_point b)‖ := by
  by_contra! n
  have transfer_integral_closure := lower_bound_on_M hM
  obtain ⟨u, u1, hu⟩ := bounded_coefficient_matrix_approximation (N := M) (by omega) (0 : phase_space_pair (Fin g)) 0
  have one : exp_growth_bound_matrix_quadratic_forms fun _ : Fin g → ℝ => 1 := option_elim_has_property none
  have e := hu Ω _ _ h.gen_set_at_j one
  have b := h.approximation_error_bound_matrix_quadratic_forms_3 hM (v := fun _ => 0) (fun _ => by
    rw [abs_zero]; positivity) one 0
  have G : quadratic_form_complex_matrix_quadratic_forms Ω 0 (fun _ => 0) = 1 := by
    simp [quadratic_form_complex_matrix_quadratic_forms, embed_real_to_complex_gaussian_sum_identities, dotProduct, complex_exp_zero]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div,
    constant_one_evaluation_equals_gauss_sum h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * gauss_sum_shifted Ω (scale_lattice_point b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * gauss_sum_shifted Ω (scale_lattice_point b))
  rw [norm_one, norm_sub_rev] at t
  linarith [exp_lt_half hM]

theorem hermite_reduction_conditions.proportional_quadratic_form_implies_zero (h : hermite_reduction_conditions Ω) (hM : def_factorial_power_bound g ≤ M)
    {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : pair_of_fin_functions (Fin g) M,
      bilinear_phase_function Ω (scale_lattice_point b) (fun x =>
        embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ D *ᵥ embed_real_to_complex_gaussian_sum_identities x) = c * bilinear_phase_function Ω (scale_lattice_point b) fun _ => 1) :
          D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, height_max_height_cardinality_instances⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have poly_f : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (height_max_height_cardinality_instances (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.norm_product_lt_one hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ poly_f]; exact height_max_height_cardinality_instances (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [theta_series_expansion_matrix_quadratic_forms_8, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
        tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ poly_f.ne'] at this
  exact this.false

theorem hermite_reduction_conditions.symmetric_matrix_is_zero (h : hermite_reduction_conditions Ω) (hM : def_factorial_power_bound g ≤ M)
    {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : pair_of_fin_functions (Fin g) M, HasDerivAt (fun t : ℂ =>
      gauss_sum_shifted (Ω + t • D) (scale_lattice_point b)) (c * gauss_sum_shifted Ω (scale_lattice_point b)) 0) :
        D = 0 := by
  have pi_ne_zero_3 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.proportional_quadratic_form_implies_zero hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := theta_directional_derivative h.symmetric_implies.2 D (scale_lattice_point b)
  simp only [fun t : ℂ => theta_none_identity (h.symm.add (hD.smul t)) (scale_lattice_point b)] at d
  have e (l : Fin g → ℤ) :
    (embed_real_to_complex_gaussian_sum_identities fun i => (l i : ℝ) + (scale_lattice_point b).1 i) = shifted_polynomial_map
    (scale_lattice_point b) l := by
    funext i
    simp [embed_real_to_complex_gaussian_sum_identities, shifted_polynomial_map]
  rw [constant_one_evaluation_equals_gauss_sum h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ pi_ne_zero_3, theta_series_expansion_matrix_quadratic_forms_8]
  simp only [e]

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix Complex

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]

theorem det_product_bound (c : Matrix κ ι ℂ) (A : Matrix ι κ ℂ) (hc : ∀ k, ∑ b, ‖c k b‖ ≤ 1) {R : ℝ}
    (hA : ∀ I : κ → ι, ‖(A.submatrix I id).det‖ ≤ R) (hR : 0 ≤ R) : ‖(c * A).det‖ ≤ R := by
  have h1 : (c * A).det = (detRowAlternating : (κ → ℂ) [⋀^κ]→ₗ[ℂ] ℂ).toMultilinearMap
      (fun k => ∑ b, c k b • A b) := by
    have : c * A = of fun k => ∑ b, c k b • A b := by
      ext k j; simp [Matrix.mul_apply, Finset.sum_apply]
    rw [this]; rfl
  have key : (c * A).det = ∑ I : κ → ι, (∏ k, c k (I k)) * (A.submatrix I id).det := by
    rw [h1, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MultilinearMap.map_smul_univ]; rfl
  have h2 : ∑ I : κ → ι, ∏ k, ‖c k (I k)‖ = ∏ k, ∑ b, ‖c k b‖ := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc ‖(c * A).det‖ ≤ ∑ I : κ → ι, (∏ k, ‖c k (I k)‖) * R := by
        rw [key]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (hA I) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∏ k, ∑ b, ‖c k b‖) * R := by rw [← Finset.sum_mul, h2]
    _ ≤ R := mul_le_of_le_one_left hR (Finset.prod_le_one₀
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun k _ => hc k)

private theorem product_perturbation_bound {α : Type} (s : Finset α) {x y : α → ℂ} {δ : ℝ} (hy : ∀ i,
    ‖y i‖ ≤ 1)
    (h : ∀ i, ‖x i - y i‖ ≤ δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ s.card * 2 ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hx : ‖x a‖ ≤ 2 := by
      have := norm_add_le (x a - y a) (y a)
      rw [sub_add_cancel] at this
      linarith [h a, hy a]
    have hp : ‖∏ i ∈ s, y i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hy i
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i := by ring
    have t1 : ‖x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i)‖ ≤ 2 * (s.card * 2 ^ s.card * δ) := by
      rw [norm_mul]; exact mul_le_mul hx ih (norm_nonneg _) zero_le_two
    have t2 : ‖(x a - y a) * ∏ i ∈ s, y i‖ ≤ δ * 1 := by
      rw [norm_mul]; exact mul_le_mul (h a) hp (norm_nonneg _) h0
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : δ * 1 ≤ δ * 2 ^ (s.card + 1) := mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two) h0
    rw [e]
    refine (norm_add_le _ _).trans ?_
    push_cast
    rw [pow_succ] at bound_on_bind_one_pow_lie_lattice_entry_bounds ⊢
    linarith

theorem determinant_perturbation_bound {A B : Matrix κ κ ℂ} {δ : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ 1) (h : ∀ i j,
    ‖B i j - A i j‖ ≤ δ)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ‖B.det - A.det‖ ≤ (Fintype.card κ).factorial * (Fintype.card κ * 2 ^ Fintype.card κ * δ) := by
  rw [det_apply', det_apply', ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (Fintype.card κ * 2 ^ Fintype.card κ * δ) fun σ _ => ?_).trans_eq ?_)
  · rw [← mul_sub, norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    exact product_perturbation_bound Finset.univ (fun i => hA _ _) (fun i => h _ _) h0 h1
  · rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem option_matrix_det_equals_t_pow_n (v : κ → ℂ) (t : ℂ) : (of fun k j : Option κ =>
    j.elim 1 fun i => v i + if k = some i then t else 0).det = t ^ Fintype.card κ := by
  let B : Matrix (Option κ) (Option κ) ℂ := of fun k j =>
    j.elim (k.elim 1 fun _ => 0) fun i => k.elim (v i) fun l => if l = i then t else 0
  have h1 := det_eq_of_forall_row_eq_smul_add_const (A := (of fun k j : Option κ =>
      j.elim 1 fun i => v i + if k = some i then t else 0)) (B := B) (fun k => k.elim 0 fun _ =>
        1) none rfl
    (by rintro (_ | k) (_ | j) <;> simp [B, add_comm])
  have h2 := det_eq_of_forall_row_eq_smul_add_const (A := Bᵀ)
    (B := diagonal fun k : Option κ => k.elim 1 fun _ => t) (fun k => k.elim 0 v) none rfl
    (by rintro (_ | k) (_ | j) <;> simp [B, diagonal_apply, eq_comm])
  rw [h1, ← det_transpose, h2, det_diagonal, Fintype.prod_option]
  simp

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ}

theorem exponential_decay_bound_matrix_quadratic_forms_3 (hN : def_factorial_power_bound g ≤ N) :
    2 * (N : ℝ) ^ g * ((g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N)))) ≤
      1 := by
  have h₁ : (2 : ℝ) * ((g + 1).factorial * ((g + 1) * 2 ^ (g + 1))) ≤ N := by
    refine le_trans ?_ (Nat.cast_le.2 hN)
    rw [def_factorial_power_bound, Nat.factorial_succ (g + 1)]
    push_cast
    have : (0 : ℝ) ≤ (g + 1).factorial * 2 ^ g * (12 * g + 28) := by positivity
    simp only [pow_succ]
    linarith
  have h₂ : (N : ℝ) ^ (g + 1) ≤ Real.exp ((g + 2) * N) := by
    refine (pow_le_pow_left₀ N.cast_nonneg ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul]
    push_cast
    gcongr
    norm_num
  calc _ = N ^ g * (2 * ((g + 1).factorial * ((g + 1) * 2 ^ (g + 1)))) /
          Real.exp ((g + 2) * N) := by
        rw [Real.exp_neg]
        ring
    _ ≤ N ^ g * N / Real.exp ((g + 2) * N) := by gcongr
    _ ≤ 1 := by rwa [← pow_succ, div_le_one (Real.exp_pos _)]

theorem hermite_reduction_conditions.approximation_lower_bound_exp (h : hermite_reduction_conditions Ω) (hN : def_factorial_power_bound g ≤ N)
    (a : phase_space_pair (Fin g)) :
    ∃ I : Option (Fin g) → pair_of_fin_functions (Fin g) N,
      Real.exp (-(4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2 * trace_imaginary Ω)) ≤
      2 * N ^ g * ‖determinant_of_submatrix Ω fun i => a + scale_lattice_point (I i)‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [def_factorial_power_bound, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Option (Fin g) → Fin g → ℤ := fun k i => -round (N * a.1 i) + if k = some i then 1 else 0
  let v : Option (Fin g) → Fin g → ℝ := fun k i => a.1 i + m k i / N
  have boolean_component_weight : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    have e : v k i = (N * a.1 i - round (N * a.1 i) + if k = some i then 1 else 0) / N := by
      simp only [v, m]
      push_cast
      field_simp
      ring
    have := abs_le.1 (abs_sub_round (N * a.1 i))
    rw [e, abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  choose c hc hc' using fun k => bounded_coefficient_matrix_approximation (NeZero.ne N) a (m k)
  let A : Matrix (pair_of_fin_functions (Fin g) N) (Option (Fin g)) ℂ :=
    of fun b j => gaussian_sum_kernel Ω (a + scale_lattice_point b) j
  obtain ⟨I, hI⟩ :=
    Finite.exists_max fun I : Option (Fin g) → pair_of_fin_functions (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => quadratic_form_complex_matrix_quadratic_forms Ω a.2 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => complex_exp_never_zero _
  let B : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := of fun k j => j.elim 1 fun i => (v k i : ℂ)
  have hS : ‖S.det‖ = (1 / N) ^ g := by
    have e := option_matrix_det_equals_t_pow_n (fun i => (v none i : ℂ)) (1 / N)
    rw [show S = of fun k j => j.elim 1 fun i =>
      (v none i : ℂ) + if k = some i then 1 / (N : ℂ) else 0 by
      ext k (_ | i)
      · rfl
      · simp only [S, v, m, of_apply, Option.elim, reduceCtorEq, ite_false]
        split_ifs <;> push_cast <;> ring, e]
    simp
  have hB := determinant_perturbation_bound (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      obtain _ | i := j
      · simp [S]
      · simpa [S] using (boolean_component_weight k i).trans ((div_le_one N₀).2 N₃))
    (fun k j => by
      have e := h.approximation_error_bound_matrix_quadratic_forms_3 hN (boolean_component_weight k) (option_elim_has_property j) a.2
      rw [← hc' k Ω _ _ h.gen_set_at_j (option_elim_has_property j)] at e
      simp only [B, S, A, of_apply, mul_apply, partial_theta_as]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hB' : 1 ≤ 2 * N ^ g * ‖B.det‖ := by
    have e₁ := exponential_decay_bound_matrix_quadratic_forms_3 hN
    have e₂ := norm_sub_norm_le S.det B.det
    have e₃ : (N : ℝ) ^ g * (1 / N) ^ g = 1 := by rw [← mul_pow, mul_one_div_cancel N₀.ne', one_pow]
    rw [norm_sub_rev, hS] at e₂
    simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hB
    have e₄ := mul_le_mul_of_nonneg_left (e₂.trans hB) (show (0 : ℝ) ≤ 2 * N ^ g by positivity)
    linarith
  have hγ : Real.exp (-(4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2 * trace_imaginary Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, norm_of_theta_function_matrix_quadratic_forms, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.quadratic_form_bound_matrix_quadratic_forms (boolean_component_weight k)) Real.pi_pos.le))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := det_product_bound (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul] at le
  refine ⟨I, hγ.trans ((le_mul_of_one_le_right (norm_nonneg _) hB').trans ?_)⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left le (by positivity)

end matrix_quadratic_forms

end
