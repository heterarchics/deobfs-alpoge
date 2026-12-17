module
public import Proofs.character_fourier_theta
public import Proofs.matrix_vector_lower_bound
public import Proofs.gaussian_theta_bounds_5
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def weighted_evaluation_map (t : upper_triangle_indices g → ℂ) (s : ℂ) : extended_domain_as_option g → ℂ :=
  fun i => i.elim 1 fun p => t p + s * half_indicator_diag g p

private theorem weighted_sum_diagonal_identity (f : upper_triangle_indices g → ℝ) :
    ∑ p, half_indicator_diag g p * f p = ∑ j, f (diagonal_index_gaussian_theta_transformations j) / 2 := by
  symm
  refine Fintype.sum_of_injective diagonal_index_gaussian_theta_transformations (fun i j h => ?_) _ _ (fun p hp => ?_) fun j => ?_
  · simpa [diagonal_index_gaussian_theta_transformations] using congrArg (fun p : upper_triangle_indices g => p.1.1) h
  · have kernel_nonzero : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [half_indicator_diag, kernel_nonzero]
  · simp [half_indicator_diag, diagonal_index_gaussian_theta_transformations]
    ring

private theorem integer_weighted_sum_diagonal_identity (m : upper_triangle_indices g → ℤ) :
    ∑ p, (m p : ℂ) * (half_indicator_diag g p : ℂ) = (diagonal_sum_gaussian_theta_transformations_3 m : ℂ) / 2 := by
  have h : ∑ p, half_indicator_diag g p * (m p : ℝ) = (diagonal_sum_gaussian_theta_transformations_3 m : ℝ) / 2 := by
    rw [weighted_sum_diagonal_identity, diagonal_sum_gaussian_theta_transformations_3, Int.cast_sum, Finset.sum_div]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem imaginary_part_quadratic_lower_bound_gaussian_theta_transformations_4 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : positive_definite_imaginary_bound c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

private theorem imaginary_part_shift_decomposition (t : upper_triangle_indices g → ℂ) (s : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (matrix_from_extended_function (weighted_evaluation_map t s)).map Complex.im *ᵥ x =
      x ⬝ᵥ (matrix_from_symmetric_function t).map Complex.im *ᵥ x + s.im * ∑ j, x j ^ 2 := by
  have hb : matrix_from_extended_function (weighted_evaluation_map t s) = matrix_from_symmetric_function fun p => t p + s * half_indicator_diag g p := rfl
  rw [hb, imaginary_part_quadratic_form_real, imaginary_part_quadratic_form_real]
  have h1 : ∀ p, (t p + s * half_indicator_diag g p).im * (2 * (x p.1.1 * x p.1.2)) =
      (t p).im * (2 * (x p.1.1 * x p.1.2)) + s.im * (half_indicator_diag g p * (2 * (x p.1.1 * x p.1.2))) := by
    intro p
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum, weighted_sum_diagonal_identity]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [diagonal_index_gaussian_theta_transformations]
  ring

private theorem shifted_character_membership {c : ℝ} (hc : 0 < c) {t : upper_triangle_indices g → ℂ} (ht : positive_definite_imaginary_bound c (matrix_from_symmetric_function t))
    {s : ℂ} (hs : -c ^ 2 < s.im) : weighted_evaluation_map t s ∈ invertible_matrix_opens g := by
  change symmetric_positive_definite_complex_matrix (matrix_from_symmetric_function fun p => t p + s * half_indicator_diag g p)
  refine (positive_definite_characterization _).2 fun x hx => ?_
  have key : 0 < x ⬝ᵥ (matrix_from_extended_function (weighted_evaluation_map t s)).map Complex.im *ᵥ x := by
    rw [imaginary_part_shift_decomposition]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj))⟩
    have h2 := imaginary_part_quadratic_lower_bound_gaussian_theta_transformations_4 hc ht x
    nlinarith [mul_pos (by linarith : 0 < c ^ 2 + s.im) hpos]
  refine lt_of_lt_of_eq ?_ (imaginary_part_quadratic_form_real _ x)
  exact key

private theorem theta_function_factorization_gaussian_theta_transformations (M d : ℕ) (m : upper_triangle_indices g → ℤ) (t : upper_triangle_indices g → ℂ) (s : ℂ) :
    theta_exponential_factor M d m (weighted_evaluation_map t s) = exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2) *
      exp ((diagonal_sum_gaussian_theta_transformations_3 m : ℂ) * (Real.pi * I * s / (M : ℂ) ^ 2)) := by
  have hsum : ∑ p, (m p : ℂ) * (t p + s * (half_indicator_diag g p : ℂ)) / (M : ℂ) ^ 2 =
      ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2 + s / (M : ℂ) ^ 2 * ∑ p, (m p : ℂ) * (half_indicator_diag g p : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [theta_exponential_factor, weighted_evaluation_map, Option.elim, one_pow, one_mul]
  rw [hsum, integer_weighted_sum_diagonal_identity, ← exp_add]
  congr 1
  ring

private theorem theta_norm_upper_bound_gaussian_theta_transformations {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (hY : ∀ u : Fin g → ℝ, δ * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u)
    (a : derivation_rank_kernel_structure g M) :
    ‖theta_series_zero_linear_term M τ a‖ ≤
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * δ) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) := by
  set b : Fin g → ℝ := fun j => ((a.1 j : ℕ) : ℝ) / M with hb
  set z : Fin g → ℂ := fun j => (0 : Fin g → ℂ) j + ((a.2 j : ℕ) : ℂ) / M with hz
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    refine (summable_shifted_gaussian_product 0 (mul_pos Real.pi_pos hδ) one_ne_zero 0 b).congr fun n => ?_
    simp
  have hs := summable_product_norm_unit_shift 0 hτ b z
  have hle : ∀ n : Fin g → ℤ, ‖multiset_product_of_reals 0 (fun j => n j + b j) * theta_function_kernel τ z fun j => n j + b j‖ ≤
      Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    intro n
    have hw : multiset_product_of_reals (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + b j) = 1 := by simp [multiset_product_of_reals]
    have hzi : (fun j => (z j).im) = 0 := by
      funext j
      simp [hz]
    rw [hw, one_mul, norm_of_theta_term, hzi, dotProduct_zero, mul_zero, sub_zero, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (hY fun j => (n j : ℝ) + b j) Real.pi_pos.le
    have h2 : ∑ j, (b j + 1 * n j) ^ 2 = ∑ j, ((n j : ℝ) + b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    nlinarith
  rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, rational_point_lattice_term, shifted_lattice_sum]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hG)

private theorem geometric_series_two_sided {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if 0 ≤ n then r ^ n.toNat else r ^ (-n - 1).toNat) (2 * (1 - r)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext k
    simp
  · convert hg using 1
    funext k
    have hk : ¬(0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
    simp only [hk, ↓reduceIte]
    congr 1
    omega

private theorem exp_quadratic_le_linear_bound {a b : ℝ} (ha : 0 < a) (corollary_Q : 0 ≤ b) (hb1 : b ≤ 1) (n : ℤ) :
    Real.exp (-a * (b + n) ^ 2) ≤
      if 0 ≤ n then Real.exp (-a) ^ n.toNat else Real.exp (-a) ^ (-n - 1).toNat := by
  have key : ∀ k : ℕ, (k : ℝ) ≤ |b + n| → Real.exp (-a * (b + n) ^ 2) ≤ Real.exp (-a) ^ k := by
    intro k hk
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have h2 : (k : ℝ) ^ 2 ≤ (b + n) ^ 2 := by
      rw [← sq_abs (b + n)]
      exact pow_le_pow_left₀ k.cast_nonneg hk 2
    nlinarith
  split_ifs with hn
  · refine key _ ?_
    have hc : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc, abs_of_nonneg (by linarith)]
    linarith
  · refine key _ ?_
    have hn' : n ≤ -1 := by omega
    have hc : (((-n - 1).toNat : ℕ) : ℝ) = -n - 1 := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega)
      exact_mod_cast h
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [hc, abs_of_nonpos (by linarith)]
    linarith

private theorem multidim_gaussian_sum_bound {a : ℝ} (ha : 0 < a) (b : Fin g → ℝ)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∑' n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ g := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsum := geometric_series_two_sided hr0 hr1
  have log_height_bound_2 : ∀ n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) =
      ∏ j, Real.exp (-a * (b j + n j) ^ 2) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [one_mul]
  simp only [log_height_bound_2]
  refine Real.tsum_le_of_sum_le (fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := s.biUnion fun n => Finset.univ.image n with hT
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    exact fun j => Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
  calc ∑ n ∈ s, ∏ j, Real.exp (-a * (b j + n j) ^ 2)
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), ∏ j, Real.exp (-a * (b j + n j) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
    _ = ∏ j, ∑ k ∈ T, Real.exp (-a * (b j + k) ^ 2) :=
        (Finset.prod_univ_sum (fun _ => T) fun j k => Real.exp (-a * (b j + k) ^ 2)).symm
    _ ≤ ∏ _j : Fin g, 2 * (1 - Real.exp (-a))⁻¹ := by
        gcongr with j
        refine (Finset.sum_le_sum fun k _ => exp_quadratic_le_linear_bound ha (hb j).1 (hb j).2 k).trans ?_
        refine sum_le_hasSum T (fun k _ => ?_) hsum
        split_ifs <;> positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem exp_reciprocal_inequality {a : ℝ} (ha : 0 < a) :
    2 * (1 - Real.exp (-a))⁻¹ ≤ 2 + 2 / a := by
  have he : Real.exp (-a) * (1 + a) ≤ 1 := by
    have h := Real.add_one_le_exp a
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-a)]
  have hpos : 0 < 1 - Real.exp (-a) := by nlinarith [Real.exp_pos (-a)]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  have h3 : (2 + 2 / a) * (1 - Real.exp (-a)) = 2 + 2 * (1 - Real.exp (-a) * (1 + a)) / a := by
    field_simp
    ring
  have h4 : 0 ≤ 2 * (1 - Real.exp (-a) * (1 + a)) / a := div_nonneg (by linarith) ha.le
  rw [h3]
  linarith

private theorem gaussian_sum_pi_bound {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (a : derivation_rank_kernel_structure g M) :
    ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * (c ^ 2 / 2)) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) ≤
      (2 + 2 / c ^ 2) ^ g := by
  have ha : 0 < Real.pi * (c ^ 2 / 2) := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : ∀ j, 0 ≤ ((a.1 j : ℕ) : ℝ) / M ∧ ((a.1 j : ℕ) : ℝ) / M ≤ 1 := by
    intro j
    refine ⟨by positivity, (div_le_one hMr).2 ?_⟩
    exact_mod_cast (a.1 j).isLt.le
  have hr1 : Real.exp (-(Real.pi * (c ^ 2 / 2))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hr : 0 ≤ 2 * (1 - Real.exp (-(Real.pi * (c ^ 2 / 2))))⁻¹ :=
    mul_nonneg zero_le_two (inv_nonneg.2 (sub_nonneg.2 hr1.le))
  refine (multidim_gaussian_sum_bound ha _ hb).trans (pow_le_pow_left₀ hr ?_ g)
  refine (exp_reciprocal_inequality ha).trans ?_
  have norm_inv_two_complex_le_one : 0 < c ^ 2 := by positivity
  have h : c ^ 2 ≤ Real.pi * (c ^ 2 / 2) := by nlinarith [Real.pi_gt_three]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) norm_inv_two_complex_le_one h
  linarith

private theorem height_bound_main_inequality {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hA : combined_approximation_property_gaussian_theta_transformations g c M)
    (H : localized_ring_gaussian_theta_transformations g) (B e : ℕ) (S : ℝ) (x₀ : invertible_matrix_opens g) (hH : admissible_series_representability ⊤ M H)
    (hB : ∀ d m, diagonal_sum_gaussian_theta_transformations_3 m < B → fourier_transform_linear_map M d m H = 0) (hx₀ : x₀.1 none = 1)
    (hS : positive_definite_imaginary_bound c (matrix_from_extended_function x₀.1)) (kernel_nonzero : H.1 x₀ ≠ 0)
    (ideal_restriction_norm_bound : S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖)
    (homogeneous_poly_norm_bound_variety_ideal_tools : ∀ (s : ℂ) (hs : weighted_evaluation_map (fun p => x₀.1 (some p)) s ∈ invertible_matrix_opens g),
      ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 ⟨_, hs⟩‖ ^ e) :
    (B : ℝ) ≤ (Real.log 2 + |Real.log ((2 + 2 / c ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2)) * (e + 1) := by
  set c₀ : ℝ := 1 / 2 with c_zero
  have hc₀ : 0 < c₀ := by rw [c_zero]; norm_num
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → ∃ a : derivation_rank_kernel_structure g M, c₀ ≤ ‖theta_series_zero_linear_term M τ a‖ :=
    matrix_vector_lower_bound hM hA
  have h_integral : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h_one_le_mul : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hM.ne')
  have norm_inv_two_complex_le_one : 0 < c ^ 2 := pow_pos hc 2
  have hδ : 0 < c ^ 2 / 2 := by positivity
  set A : ℝ := (2 + 2 / c ^ 2) ^ g with hA
  have h_one_le_a : 1 ≤ A := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 / c ^ 2 by positivity])
  set ℓ : ℝ := Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2) with hℓ
  have nonneg_l : 0 < ℓ := by positivity
  set t₀ : upper_triangle_indices g → ℂ := fun p => x₀.1 (some p) with ht₀
  have hS' : positive_definite_imaginary_bound c (matrix_from_symmetric_function t₀) := hS
  have hmem : ∀ s : ℂ, -c ^ 2 < s.im → weighted_evaluation_map t₀ s ∈ invertible_matrix_opens g := fun s hs => shifted_character_membership hc hS' hs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = exp (Real.pi * I * s / (M : ℂ) ^ 2) := ⟨_, fun s => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ × (upper_triangle_indices g → ℤ) → ℕ, ∀ q, k q = (diagonal_sum_gaussian_theta_transformations_3 q.2 - B).toNat :=
    ⟨_, fun q => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ × (upper_triangle_indices g → ℤ) → ℂ, ∀ q, u q =
      fourier_transform_linear_map M q.1 q.2 H * exp (2 * Real.pi * I * ∑ p, (q.2 p : ℂ) * t₀ p / (M : ℂ) ^ 2) :=
    ⟨_, fun q => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => ∑' q, u q * w ^ k q := ⟨_, rfl⟩
  have h_derivative_witness : ∀ s, ‖Q s‖ = Real.exp (Real.pi / (M : ℝ) ^ 2 * -s.im) := by
    intro s
    rw [hQ, Complex.norm_exp]
    congr 1
    have h : Real.pi * I * s / (M : ℂ) ^ 2 = ((Real.pi / (M : ℝ) ^ 2 : ℝ) : ℂ) * (I * s) := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  have log_height_bound_2 : ∀ s q, fourier_transform_linear_map M q.1 q.2 H * theta_exponential_factor M q.1 q.2 (weighted_evaluation_map t₀ s) =
      Q s ^ B * (u q * Q s ^ k q) := by
    intro s q
    rw [theta_function_factorization_gaussian_theta_transformations, hu, hQ]
    by_cases hq : fourier_transform_linear_map M q.1 q.2 H = 0
    · simp [hq]
    have pred_trace : (B : ℤ) ≤ diagonal_sum_gaussian_theta_transformations_3 q.2 := by
      by_contra h
      exact hq (hB _ _ (not_le.1 h))
    have hz : diagonal_sum_gaussian_theta_transformations_3 q.2 = (B : ℤ) + (k q : ℤ) := by
      rw [hk]
      omega
    have hc' : (diagonal_sum_gaussian_theta_transformations_3 q.2 : ℂ) = (B : ℂ) + (k q : ℂ) := by
      rw [hz]
      push_cast
      ring
    rw [hc', add_mul, exp_add, exp_nat_mul, exp_nat_mul]
    ring
  have h_im_bound_5 : ∀ s (hs : -c ^ 2 < s.im),
      HasSum (fun q => Q s ^ B * (u q * Q s ^ k q)) (H.1 ⟨_, hmem s hs⟩) ∧
        Summable fun q => ‖Q s ^ B * (u q * Q s ^ k q)‖ := by
    intro s hs
    have h := hH.fourier_series_converges_to_F hM ⟨weighted_evaluation_map t₀ s, hmem s hs⟩
    refine ⟨?_, ?_⟩
    · convert h.1 using 1
      funext q
      exact (log_height_bound_2 s q).symm
    · convert h.2 using 1
      funext q
      exact congrArg _ (log_height_bound_2 s q).symm
  have complex_sign_to_zmod2 : ∀ s (hs : -c ^ 2 < s.im), H.1 ⟨_, hmem s hs⟩ = Q s ^ B * f (Q s) := by
    intro s hs
    rw [← (h_im_bound_5 s hs).1.tsum_eq, tsum_mul_left, hf]
  set s₁ : ℂ := ((-(3 / 4 * c ^ 2) : ℝ) : ℂ) * I with hs₁
  have imaginary_part_eq : s₁.im = -(3 / 4 * c ^ 2) := by
    simp only [hs₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, add_zero]
  have hs₁ : -c ^ 2 < s₁.im := by rw [imaginary_part_eq]; linarith
  have h_delta_bound_7 : 0 < ‖Q s₁‖ := by rw [h_derivative_witness]; exact Real.exp_pos _
  have h_exp_ineq_2 : Real.exp ℓ < ‖Q s₁‖ := by
    rw [h_derivative_witness, imaginary_part_eq, Real.exp_lt_exp, hℓ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have transcendence_basis_implies_intermediate_field_generation : Summable fun q => ‖u q‖ * ‖Q s₁‖ ^ k q := by
    refine ((h_im_bound_5 s₁ hs₁).2.mul_left (‖Q s₁‖ ^ B)⁻¹).congr fun q => ?_
    have hB0 : ‖Q s₁‖ ^ B ≠ 0 := (pow_pos h_delta_bound_7 B).ne'
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 ‖Q s₁‖) := by
    rw [hf]
    refine differentiableOn_tsum_of_summable_norm transcendence_basis_implies_intermediate_field_generation (fun q => by fun_prop) Metric.isOpen_ball
      fun q w hw => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
      (norm_nonneg _)
  have hm0 : -c ^ 2 < (0 : ℂ).im := by rw [Complex.zero_im]; linarith
  have x_in_d : (⟨weighted_evaluation_map t₀ 0, hmem 0 hm0⟩ : invertible_matrix_opens g) = x₀ := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact hx₀.symm
    | some p => simp [weighted_evaluation_map, ht₀]
  have h_log_height_nonneg_2 : Q 0 = 1 := by rw [hQ]; simp
  have h_z_nonzero : H.1 x₀ = f 1 := by
    have h := complex_sign_to_zmod2 0 hm0
    rwa [x_in_d, h_log_height_nonneg_2, one_pow, one_mul] at h
  have h_norm_bound_26 : ‖H.1 x₀‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ e := by
    have h := homogeneous_poly_norm_bound_variety_ideal_tools 0 (hmem 0 hm0)
    rwa [x_in_d] at h
  have h_u_pos : 0 < S := by
    have h_h_pos : 0 < ‖H.1 x₀‖ := norm_pos_iff.2 kernel_nonzero
    by_contra hS0
    push Not at hS0
    nlinarith [pow_nonneg (norm_nonneg (fun a => (theta_series_with_characteristic M a).1 x₀)) e]
  have c0_norm_bound : c₀ ≤ ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ := by
    obtain ⟨a, ha⟩ := hθ (matrix_from_extended_function x₀.1) hS
    calc c₀ ≤ ‖theta_series_zero_linear_term M (matrix_from_extended_function x₀.1) a‖ := ha
      _ = ‖(theta_series_with_characteristic M a).1 x₀‖ := by rw [eval_of_single_coefficient, hx₀, one_mul]
      _ ≤ _ := norm_le_pi_norm (fun a => (theta_series_with_characteristic M a).1 x₀) a
  have h_im_lower_bound : ∀ s (hs : -c ^ 2 < s.im), -(c ^ 2 / 2) ≤ s.im →
      ‖fun a => (theta_series_with_characteristic M a).1 ⟨weighted_evaluation_map t₀ s, hmem s hs⟩‖ ≤ A := by
    intro s hs pfaffian_as_determinant_of_submatrix
    have h_poly_coeff_nonneg : 0 ≤ A := zero_le_one.trans h_one_le_a
    refine (pi_norm_le_iff_of_nonneg h_poly_coeff_nonneg).2 fun a => ?_
    rw [eval_of_single_coefficient, show (⟨weighted_evaluation_map t₀ s, hmem s hs⟩ : invertible_matrix_opens g).1 none = 1 from rfl, one_mul]
    have hY : ∀ v : Fin g → ℝ, c ^ 2 / 2 * ∑ j, v j ^ 2 ≤
        v ⬝ᵥ (matrix_from_extended_function (weighted_evaluation_map t₀ s)).map Complex.im *ᵥ v := by
      intro v
      rw [imaginary_part_shift_decomposition]
      have h1 := imaginary_part_quadratic_lower_bound_gaussian_theta_transformations_4 hc hS' v
      have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.im + c ^ 2 / 2) h2]
    refine (theta_norm_upper_bound_gaussian_theta_transformations hδ (hmem s hs) hY a).trans ?_
    exact gaussian_sum_pi_bound hc hM a
  have hr0 : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hr1 : 1 < Real.exp ℓ := by
    have h := Real.exp_lt_exp.2 nonneg_l
    rwa [Real.exp_zero] at h
  have hmax : ‖f 1‖ ≤ S * A ^ e / Real.exp ℓ ^ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ?_ (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1) : (1 : ℂ) ∈ Metric.ball 0 (Real.exp ℓ)))
    · refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact Metric.closedBall_subset_ball h_exp_ineq_2
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    set s : ℂ := -(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) with h_sigma_over_sqrt_m
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hQs : Q s = w := by
      rw [hQ, h_sigma_over_sqrt_m]
      have h : Real.pi * I * (-(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) / (M : ℂ) ^ 2 = log w := by
        push_cast
        calc (Real.pi : ℂ) * I * (-(I * log w) * ((M : ℂ) ^ 2 / Real.pi)) / (M : ℂ) ^ 2
            = -(I * I) * log w * ((Real.pi : ℂ) / Real.pi) * ((M : ℂ) ^ 2 / (M : ℂ) ^ 2) := by ring
          _ = log w := by rw [I_mul_I, div_self hπ, div_self h_one_le_mul]; ring
      rw [h, exp_log hw0]
    have im_eq_neg_c_sq : s.im = -(c ^ 2 / 2) := by
      rw [h_sigma_over_sqrt_m]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.log_re, hw, Real.log_exp, hℓ]
      field_simp
    have hs : -c ^ 2 < s.im := by rw [im_eq_neg_c_sq]; linarith
    have ratio_le_sum_cross := complex_sign_to_zmod2 s hs
    rw [hQs] at ratio_le_sum_cross
    rw [le_div_iff₀ (pow_pos hr0 B)]
    calc ‖f w‖ * Real.exp ℓ ^ B = ‖H.1 ⟨weighted_evaluation_map t₀ s, hmem s hs⟩‖ := by
          rw [ratio_le_sum_cross, norm_mul, norm_pow, hw, mul_comm]
      _ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 ⟨weighted_evaluation_map t₀ s, hmem s hs⟩‖ ^ e := homogeneous_poly_norm_bound_variety_ideal_tools s (hmem s hs)
      _ ≤ S * A ^ e := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (h_im_lower_bound s hs im_eq_neg_c_sq.ge) e) h_u_pos.le
  have key : S / 2 * c₀ ^ e ≤ S * A ^ e / Real.exp ℓ ^ B :=
    calc S / 2 * c₀ ^ e ≤ S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le c0_norm_bound e) (by positivity)
      _ ≤ ‖H.1 x₀‖ := ideal_restriction_norm_bound
      _ = ‖f 1‖ := by rw [h_z_nonzero]
      _ ≤ _ := hmax
  rw [le_div_iff₀ (pow_pos hr0 B)] at key
  have graded_eigenvector_fixed : c₀ ^ e * Real.exp ℓ ^ B ≤ 2 * A ^ e := by
    have h3 : S / 2 * (c₀ ^ e * Real.exp ℓ ^ B) ≤ S / 2 * (2 * A ^ e) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hA1 : 0 < A := lt_of_lt_of_le one_pos h_one_le_a
  have nonvanishing_log_representation := Real.log_le_log (by positivity) graded_eigenvector_fixed
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp] at nonvanishing_log_representation
  have hL : Real.log (A / c₀) = Real.log A - Real.log c₀ := Real.log_div hA1.ne' hc₀.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ nonneg_l]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have habs := le_abs_self (Real.log (A / c₀))
  have h_log_abs_nonneg := abs_nonneg (Real.log (A / c₀))
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left habs he, mul_nonneg h2 he, mul_nonneg h_log_abs_nonneg he]

theorem height_bound_linear_in_e {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hA : combined_approximation_property_gaussian_theta_transformations g c M) : ∃ C : ℝ,
    ∀ (H : localized_ring_gaussian_theta_transformations g) (B e : ℕ) (S : ℝ) (x₀ : invertible_matrix_opens g), admissible_series_representability ⊤ M H →
      (∀ d m, diagonal_sum_gaussian_theta_transformations_3 m < B → fourier_transform_linear_map M d m H = 0) → x₀.1 none = 1 →
      positive_definite_imaginary_bound c (matrix_from_extended_function x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : weighted_evaluation_map (fun p => x₀.1 (some p)) s ∈ invertible_matrix_opens g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) :=
  ⟨_, fun H B e S x₀ hH hB hx₀ hS kernel_nonzero ideal_restriction_norm_bound homogeneous_poly_norm_bound_variety_ideal_tools =>
    height_bound_main_inequality hc hM hA H B e S x₀ hH hB hx₀ hS kernel_nonzero ideal_restriction_norm_bound homogeneous_poly_norm_bound_variety_ideal_tools⟩

def explicit_height_constant_gaussian_theta_transformations (g M : ℕ) : ℕ :=
  (1 + 2 * M ^ (2 * g) * (2 + 2 * bound_expression g ^ 2) ^ g) * M ^ 2 * bound_expression g ^ 2 + 1

private theorem log_expression_bounded_by_constant (g : ℕ) {M : ℕ} (hM : 0 < M) :
    (Real.log 2 + |Real.log ((2 + 2 / (1 / (bound_expression g : ℝ)) ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * ((1 / (bound_expression g : ℝ)) ^ 2 / 2)) ≤ (explicit_height_constant_gaussian_theta_transformations g M : ℝ) := by
  have hD : (0 : ℝ) < bound_expression g := Nat.cast_pos.2 (bound_expression_is_positive g)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 2 / (1 / (bound_expression g : ℝ)) ^ 2 = 2 * (bound_expression g : ℝ) ^ 2 := by
    field_simp
  have hl : Real.pi / (M : ℝ) ^ 2 * ((1 / (bound_expression g : ℝ)) ^ 2 / 2) =
      Real.pi / (2 * ((M : ℝ) ^ 2 * (bound_expression g : ℝ) ^ 2)) := by
    field_simp
  rw [hc, hl, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
  set X : ℝ := (M : ℝ) ^ 2 * (bound_expression g : ℝ) ^ 2 with hX
  set A : ℝ := (2 + 2 * (bound_expression g : ℝ) ^ 2) ^ g with hA
  have h_log_height_nonneg_4 : 0 < X := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ (by nlinarith [sq_nonneg (bound_expression g : ℝ)])
  have hP : 1 ≤ (M : ℝ) ^ (2 * g) := one_le_pow₀ (by exact_mod_cast hM)
  have h_pow_pos_5 : A / (1 / 2) = 2 * A := by ring
  have h_log_nonneg_19 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have height_log_bound_2 : Real.log (2 * A) ≤ 2 * A - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [h_pow_pos_5, abs_of_nonneg h_log_nonneg_19]
  have ratio_le_sum_cross : (explicit_height_constant_gaussian_theta_transformations g M : ℝ) = (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by
    simp only [explicit_height_constant_gaussian_theta_transformations, hA, hX]
    push_cast
    ring
  rw [ratio_le_sum_cross]
  have shift_span_pair_third : A ≤ (M : ℝ) ^ (2 * g) * A := le_mul_of_one_le_left (by linarith) hP
  have hR : 0 ≤ (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A - (Real.log 2 + Real.log (2 * A))) h_log_height_nonneg_4.le,
    mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hR, mul_le_mul_of_nonneg_right shift_span_pair_third h_log_height_nonneg_4.le]

theorem height_bound_explicit_constant {g M : ℕ} (hM : 0 < M) (hA : combined_approximation_property_gaussian_theta_transformations g (1 / bound_expression g) M) :
    ∀ (H : localized_ring_gaussian_theta_transformations g) (B e : ℕ) (S : ℝ) (x₀ : invertible_matrix_opens g), admissible_series_representability ⊤ M H →
      (∀ d m, diagonal_sum_gaussian_theta_transformations_3 m < B → fourier_transform_linear_map M d m H = 0) → x₀.1 none = 1 →
      positive_definite_imaginary_bound (1 / bound_expression g) (matrix_from_extended_function x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : weighted_evaluation_map (fun p => x₀.1 (some p)) s ∈ invertible_matrix_opens g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ explicit_height_constant_gaussian_theta_transformations g M * (e + 1) :=
  fun H B e S x₀ hH hB hx₀ hS kernel_nonzero ideal_restriction_norm_bound homogeneous_poly_norm_bound_variety_ideal_tools =>
    (height_bound_main_inequality (one_div_pos.2 (Nat.cast_pos.2 (bound_expression_is_positive g))) hM hA H B e S x₀ hH hB hx₀ hS kernel_nonzero
      ideal_restriction_norm_bound homogeneous_poly_norm_bound_variety_ideal_tools).trans (mul_le_mul_of_nonneg_right (log_expression_bounded_by_constant g hM) (by positivity))

theorem height_bound_eventual_existence (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∃ C : ℝ,
    ∀ (H : localized_ring_gaussian_theta_transformations g) (B e : ℕ) (S : ℝ) (x₀ : invertible_matrix_opens g), admissible_series_representability ⊤ M H →
      (∀ d m, diagonal_sum_gaussian_theta_transformations_3 m < B → fourier_transform_linear_map M d m H = 0) → x₀.1 none = 1 →
      positive_definite_imaginary_bound c (matrix_from_extended_function x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : weighted_evaluation_map (fun p => x₀.1 (some p)) s ∈ invertible_matrix_opens g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) := by
  obtain ⟨M₀, h_continuous_bound⟩ := prop_eventually_holds g hc
  exact ⟨M₀, fun M hM omega1_relation => height_bound_linear_in_e hc omega1_relation (h_continuous_bound M hM)⟩

end bounded_height_framework_2.gaussian_theta_transformations
