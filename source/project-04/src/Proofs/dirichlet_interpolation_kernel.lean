import Proofs.mod_p_galois_torsion

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain
open Real Complex Filter Topology Set

namespace dirichlet_kernel_interpolation

def dirichlet_kernel_basis (n m i : ℕ) (t : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))

def interpolation_operator (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, φ (i / n) * dirichlet_kernel_basis n m i t

theorem interpolation_operator_holomorphic (φ : ℂ → ℂ) (n m : ℕ) : Differentiable ℂ (interpolation_operator φ n m) := by
  unfold interpolation_operator dirichlet_kernel_basis
  fun_prop

theorem interpolation_operator_periodic (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : interpolation_operator φ n m (t + 1) = interpolation_operator φ n m t := by
  unfold interpolation_operator dirichlet_kernel_basis
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : 2 * π * I * ((k : ℂ) - m) * (t + 1 - i / n) =
      2 * π * I * ((k : ℂ) - m) * (t - i / n) + (((k : ℤ) - m : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem kernel_cardinality_at_nodes (n m i j : ℕ) (hi : i < n) (hj : j < n) :
    dirichlet_kernel_basis n m i (j / n) = if j = i then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold dirichlet_kernel_basis
  split_ifs with hij
  · subst hij
    simp [hn]
  · set d : ℤ := (j : ℤ) - i with hd
    set w : ℂ := cexp (2 * π * I * d / n) with hw
    have log_height_bound : ∀ k : ℕ, cexp (2 * π * I * ((k : ℂ) - m) * ((j : ℂ) / n - i / n)) =
        w ^ k * cexp (-(2 * π * I * m * d / n)) := by
      intro k
      rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      rw [hd]; push_cast; field_simp; ring
    have hwn : w ^ n = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      have : (n : ℂ) * (2 * π * I * d / n) = d * (2 * π * I) := by field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hw1 : w ≠ 1 := by
      intro h1
      obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h1
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have term_rhlwzk : (d : ℂ) = N * n := by
        field_simp at hN
        linear_combination hN
      have h_d_le_n_2 : d = N * n := by exact_mod_cast term_rhlwzk
      have moller_character_formula : d = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left N h_d_le_n_2.symm)
        (by rw [hd, abs_lt]; constructor <;> omega)
      omega
    have hsum : ∑ k ∈ Finset.range n, w ^ k = 0 := by
      rw [geom_sum_eq hw1, hwn, sub_self, zero_div]
    simp_rw [log_height_bound, ← Finset.sum_mul, hsum, zero_mul, mul_zero]

theorem kernel_norm_bound_odd (n m i : ℕ) (hn : n = 2 * m + 1) (t : ℂ) :
    ‖dirichlet_kernel_basis n m i t‖ ≤ rexp (2 * π * m * |t.im|) := by
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have log_height_bound : ∀ k ∈ Finset.range n,
      ‖cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖ ≤ rexp (2 * π * m * |t.im|) := by
    intro k hk
    have hk' : (k : ℝ) ≤ 2 * m := by
      have := Finset.mem_range.1 hk
      exact_mod_cast (show k ≤ 2 * m by omega)
    have final_assembly_result : |(k : ℝ) - m| ≤ m := by
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hasFDeriv_re_of_hasDerivAt : (2 * π * I * ((k : ℂ) - m) * (t - i / n)).re = -(2 * π * ((k : ℝ) - m) * t.im) := by
      have h1 : ((i : ℂ) / n) = ((i / n : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      simp [Complex.mul_re, Complex.mul_im]
    rw [hasFDeriv_re_of_hasDerivAt]
    calc -(2 * π * ((k : ℝ) - m) * t.im) ≤ |2 * π * ((k : ℝ) - m) * t.im| := neg_le_abs _
      _ = 2 * π * |(k : ℝ) - m| * |t.im| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      _ ≤ 2 * π * m * |t.im| := by gcongr
  unfold dirichlet_kernel_basis
  calc ‖(n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖
      ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, rexp (2 * π * m * |t.im|) := by
        gcongr with k hk
        exact log_height_bound k hk
    _ = rexp (2 * π * m * |t.im|) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

theorem interpolant_norm_bound (φ : ℂ → ℂ) (n m : ℕ) (hn : n = 2 * m + 1) (ε : ℝ)
    (hφ : ∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) (t : ℂ) :
    ‖interpolation_operator φ n m t‖ ≤ n * ε * rexp (2 * π * m * |t.im|) := by
  unfold interpolation_operator
  calc ‖∑ i ∈ Finset.range n, φ (i / n) * dirichlet_kernel_basis n m i t‖
      ≤ ∑ i ∈ Finset.range n, ‖φ (i / n) * dirichlet_kernel_basis n m i t‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, ε * rexp (2 * π * m * |t.im|) := by
        gcongr with i hi
        rw [norm_mul]
        exact mul_le_mul (hφ i (Finset.mem_range.1 hi)) (kernel_norm_bound_odd n m i hn t) (norm_nonneg _)
          ((norm_nonneg _).trans (hφ i (Finset.mem_range.1 hi)))
    _ = n * ε * rexp (2 * π * m * |t.im|) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem interpolant_agrees_at_nodes (φ : ℂ → ℂ) (n m j : ℕ) (hj : j < n) : interpolation_operator φ n m (j / n) = φ (j / n) := by
  unfold interpolation_operator
  rw [Finset.sum_eq_single j]
  · simp [kernel_cardinality_at_nodes n m j j hj hj]
  · intro b hb hbj
    simp [kernel_cardinality_at_nodes n m b j (Finset.mem_range.1 hb) hj, Ne.symm hbj]
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

theorem periodicity_integer_multiple {f : ℂ → ℂ} {Y c : ℝ} (h : ∀ t : ℂ, |t.im| ≤ Y → f (t + c) = f t) (t : ℂ)
    (ht : |t.im| ≤ Y) (q : ℤ) : f (t + ((q * c : ℝ) : ℂ)) = f t := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h (t + ((((k : ℤ) : ℝ) * c : ℝ) : ℂ)) (by simpa using ht)
    rw [← ih, ← h1]
    congr 1
    push_cast
    ring
  | pred k ih =>
    have h1 := h (t + ((((-(k : ℤ) - 1 : ℤ) : ℝ) * c : ℝ) : ℂ)) (by simpa using ht)
    rw [← h1, ← ih]
    congr 1
    push_cast
    ring

def interpolant_error (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : ℂ := φ t - interpolation_operator φ n m t

theorem interpolant_error_vanishes_at_nodes (φ : ℂ → ℂ) (n m : ℕ) (hn : 0 < n) (Y : ℝ) (hY : 0 ≤ Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) (k : ℤ) : interpolant_error φ n m (k / n) = 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr0 : 0 ≤ k % n := Int.emod_nonneg k (by omega)
  have hrn : k % n < n := Int.emod_lt_of_pos k (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = k % n := ⟨(k % n).toNat, Int.toNat_of_nonneg hr0⟩
  have h_finrank_sum : r < n := by omega
  have hk : (k : ℤ) = r + n * (k / n) := by rw [hr]; have := Int.emod_add_mul_ediv k n; linarith
  have h_det_ne_zero_5 : (k : ℂ) / n = (r : ℂ) / n + ((((k / n : ℤ) : ℝ) * 1 : ℝ) : ℂ) := by
    have : (k : ℂ) = r + n * ((k / n : ℤ) : ℂ) := by exact_mod_cast hk
    rw [this]
    push_cast
    field_simp
  have delta_index_periodic : ∀ t : ℂ, |t.im| ≤ Y → interpolant_error φ n m (t + ((1 : ℝ) : ℂ)) = interpolant_error φ n m t := by
    intro t ht
    simp only [interpolant_error, Complex.ofReal_one, hper t ht, interpolation_operator_periodic]
  rw [h_det_ne_zero_5, periodicity_integer_multiple delta_index_periodic _ (by simpa using hY), interpolant_error, interpolant_agrees_at_nodes φ n m r h_finrank_sum, sub_self]

def sin_pi_n_t (n : ℕ) (t : ℂ) : ℂ := Complex.sin (π * n * t)

theorem sin_pi_n_t_has_deriv (n : ℕ) (t : ℂ) : HasDerivAt (sin_pi_n_t n) (Complex.cos (π * n * t) * (π * n)) t := by
  have h := ((hasDerivAt_id t).const_mul ((π : ℂ) * n)).csin
  simp only [id, mul_one] at h
  exact h

theorem sin_pi_n_t_zeros {n : ℕ} (hn : n ≠ 0) {t : ℂ} (h : sin_pi_n_t n t = 0) : ∃ k : ℤ, t = k / n := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨k, ?_⟩
  rw [eq_div_iff hn']
  have h2 : (π : ℂ) * (t * n - k) = 0 := by linear_combination hk
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hpi)

theorem sin_norm_exp_formula (w : ℂ) : ‖Complex.sin w‖ = ‖cexp (-w * I) - cexp (w * I)‖ / 2 := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  simp

theorem sin_norm_lower_bound_dirichlet_kernel_interpolation (w : ℂ) : (rexp |w.im| - rexp (-|w.im|)) / 2 ≤ ‖Complex.sin w‖ := by
  rw [sin_norm_exp_formula]
  have h1 : ‖cexp (-w * I)‖ = rexp w.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (w * I)‖ = rexp (-w.im) := by rw [Complex.norm_exp]; simp
  gcongr
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h, ← h1, ← h2]
    exact norm_sub_norm_le _ _
  · rw [abs_of_nonpos h, neg_neg, ← h1, ← h2, norm_sub_rev]
    exact norm_sub_norm_le _ _

theorem sin_norm_upper_bound_dirichlet_kernel_interpolation (w : ℂ) : ‖Complex.sin w‖ ≤ (rexp |w.im| + rexp (-|w.im|)) / 2 := by
  rw [sin_norm_exp_formula]
  have h1 : ‖cexp (-w * I)‖ = rexp w.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (w * I)‖ = rexp (-w.im) := by rw [Complex.norm_exp]; simp
  gcongr
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [h1, h2]
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_neg, add_comm]

def scaled_difference (ψ : ℂ → ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  if sin_pi_n_t n t = 0 then deriv ψ t / (π * n * Complex.cos (π * n * t)) else ψ t / sin_pi_n_t n t

theorem quotient_by_sin_differentiable {ψ : ℂ → ℂ} {n : ℕ} (hn : n ≠ 0) {t₀ : ℂ}
    (hψ : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℂ ψ t) (h0 : sin_pi_n_t n t₀ = 0 → ψ t₀ = 0) :
    DifferentiableAt ℂ (scaled_difference ψ n) t₀ := by
  by_cases hz : sin_pi_n_t n t₀ = 0
  · have psi_zero_eq := h0 hz
    have hc : Complex.cos (π * n * t₀) ≠ 0 := by
      intro hc
      have := Complex.sin_sq_add_cos_sq (π * n * t₀)
      rw [show Complex.sin (π * n * t₀) = 0 from hz, hc] at this
      norm_num at this
    have hpn : (π : ℂ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hn)
    have homogeneous_poly_deriv_at_zero : deriv (sin_pi_n_t n) t₀ ≠ 0 := by
      rw [(sin_pi_n_t_has_deriv n t₀).deriv]
      exact mul_ne_zero hc hpn
    have h_sin_pi_n_diff : Differentiable ℂ (sin_pi_n_t n) := fun t => (sin_pi_n_t_has_deriv n t).differentiableAt
    have kernel_nonzero : ∀ᶠ t in 𝓝[≠] t₀, sin_pi_n_t n t ≠ 0 := by
      rcases (h_sin_pi_n_diff.analyticAt t₀).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        apply homogeneous_poly_deriv_at_zero
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) h]
        simp
      · exact h
    have h1 : ∀ᶠ t in 𝓝[≠] t₀, scaled_difference ψ n t = dslope ψ t₀ t / dslope (sin_pi_n_t n) t₀ t := by
      refine (kernel_nonzero.and self_mem_nhdsWithin).mono fun t ⟨ht, htne⟩ => ?_
      have hsub : t - t₀ ≠ 0 := sub_ne_zero.2 htne
      simp only [scaled_difference, ht, ↓reduceIte]
      rw [dslope_of_ne _ htne, dslope_of_ne _ htne, slope_def_field, slope_def_field, psi_zero_eq, hz]
      field_simp
      ring
    have heq : scaled_difference ψ n =ᶠ[𝓝 t₀] fun t => dslope ψ t₀ t / dslope (sin_pi_n_t n) t₀ t := by
      refine (eventually_nhdsWithin_iff.1 h1).mono fun t ht => ?_
      by_cases h_norm_sq_nonneg : t = t₀
      · subst h_norm_sq_nonneg
        simp only [scaled_difference, hz, ↓reduceIte]
        rw [dslope_same, dslope_same, (sin_pi_n_t_has_deriv n t).deriv]
        ring
      · exact ht h_norm_sq_nonneg
    obtain ⟨U, pairwise_disjoint_x, hUo, h_bound_39⟩ := eventually_nhds_iff.1 hψ
    have moller_column_decomposition : DifferentiableAt ℂ (dslope ψ t₀) t₀ :=
      ((Complex.differentiableOn_dslope (hUo.mem_nhds h_bound_39)).2
        (fun y hy => (pairwise_disjoint_x y hy).differentiableWithinAt)).differentiableAt (hUo.mem_nhds h_bound_39)
    have modular_difference_expression_derivative : DifferentiableAt ℂ (dslope (sin_pi_n_t n) t₀) t₀ :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).2 h_sin_pi_n_diff.differentiableOn).differentiableAt
        Filter.univ_mem
    have hden : dslope (sin_pi_n_t n) t₀ t₀ ≠ 0 := by rw [dslope_same]; exact homogeneous_poly_deriv_at_zero
    exact (moller_column_decomposition.div modular_difference_expression_derivative hden).congr_of_eventuallyEq heq
  · have kernel_nonzero : ∀ᶠ t in 𝓝 t₀, sin_pi_n_t n t ≠ 0 := (sin_pi_n_t_has_deriv n t₀).continuousAt.eventually_ne hz
    have heq : scaled_difference ψ n =ᶠ[𝓝 t₀] fun t => ψ t / sin_pi_n_t n t := kernel_nonzero.mono fun t ht => by simp only [scaled_difference, ht, ↓reduceIte]
    exact (hψ.self_of_nhds.div (sin_pi_n_t_has_deriv n t₀).differentiableAt hz).congr_of_eventuallyEq heq

theorem quotient_times_sin_equals_psi {ψ : ℂ → ℂ} {n : ℕ} {t : ℂ} (h0 : sin_pi_n_t n t = 0 → ψ t = 0) :
    ψ t = scaled_difference ψ n t * sin_pi_n_t n t := by
  by_cases hz : sin_pi_n_t n t = 0
  · rw [h0 hz, hz, mul_zero]
  · simp only [scaled_difference, hz, ↓reduceIte]
    rw [div_mul_cancel₀ _ hz]

theorem quotient_periodicity {ψ : ℂ → ℂ} {n : ℕ} {Y : ℝ} (hY : 0 < Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → ψ (t + 1) = ψ t) (t : ℂ) (ht : |t.im| ≤ Y)
    (finrank_eq_2 : sin_pi_n_t n t = 0 → t.im = 0) : scaled_difference ψ n (t + ((2 : ℝ) : ℂ)) = scaled_difference ψ n t := by
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h2]
  have hs : sin_pi_n_t n (t + 2) = sin_pi_n_t n t := by
    unfold sin_pi_n_t
    rw [show (π : ℂ) * n * (t + 2) = π * n * t + n * (2 * π) by ring]
    exact Complex.sin_add_nat_mul_two_pi _ _
  have hc : Complex.cos (π * n * (t + 2)) = Complex.cos (π * n * t) := by
    rw [show (π : ℂ) * n * (t + 2) = π * n * t + n * (2 * π) by ring]
    exact Complex.cos_add_nat_mul_two_pi _ _
  have h_cont_diff_at : ∀ s : ℂ, |s.im| ≤ Y → ψ (s + 2) = ψ s := fun s hs => by
    rw [show s + 2 = s + 1 + 1 by ring, hper _ (by simpa using hs), hper s hs]
  unfold scaled_difference
  rw [hs, hc]
  split_ifs with hz
  · congr 1
    have hasFDeriv_im_of_hasDerivAt : |t.im| < Y := by rw [finrank_eq_2 hz, abs_zero]; exact hY
    have hopen : IsOpen {s : ℂ | |s.im| < Y} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hU : (fun s => ψ (s + 2)) =ᶠ[𝓝 t] ψ := by
      filter_upwards [hopen.mem_nhds hasFDeriv_im_of_hasDerivAt] with s hs using h_cont_diff_at s (le_of_lt hs)
    rw [← deriv_comp_add_const]
    exact hU.deriv_eq
  · rw [h_cont_diff_at t ht]

theorem continuous_periodic_bounded {f : ℂ → ℂ} {Y : ℝ} (hc : ∀ t : ℂ, |t.im| ≤ Y → ContinuousAt f t)
    (hp : ∀ t : ℂ, |t.im| ≤ Y → f (t + ((2 : ℝ) : ℂ)) = f t) :
    ∃ C, ∀ t : ℂ, |t.im| ≤ Y → ‖f t‖ ≤ C := by
  set K := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) '' (Icc 0 2 ×ˢ Icc (-Y) Y) with h_k_def_2
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKs : ∀ z ∈ K, |z.im| ≤ Y := by
    rintro _ ⟨p, ⟨_, hp2⟩, rfl⟩
    simpa using abs_le.2 hp2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn fun z hz => (hc z (hKs z hz)).continuousWithinAt
  refine ⟨C, fun t ht => ?_⟩
  set q : ℤ := -⌊t.re / 2⌋
  have hfl := Int.floor_le (t.re / 2)
  have floor_add_one_2 := Int.lt_floor_add_one (t.re / 2)
  have hmem : t + ((q * 2 : ℝ) : ℂ) ∈ K := by
    refine ⟨((t + ((q * 2 : ℝ) : ℂ)).re, (t + ((q * 2 : ℝ) : ℂ)).im), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, q, Int.cast_neg]; linarith
    · simp only [Complex.add_re, Complex.ofReal_re, q, Int.cast_neg]; linarith
    · simpa using abs_le.1 ht
    · exact Complex.re_add_im (t + ((q * 2 : ℝ) : ℂ))
  rw [← periodicity_integer_multiple hp t ht q]
  exact hC _ hmem

theorem phragmen_lindelof_stripe_bound {f : ℂ → ℂ} {Y C C₀ : ℝ} (hY : 0 < Y) (hd : ∀ t : ℂ, |t.im| ≤ Y → DifferentiableAt ℂ f t)
    (hb : ∀ t : ℂ, |t.im| ≤ Y → ‖f t‖ ≤ C₀) (h_edge_surj : ∀ t : ℂ, |t.im| = Y → ‖f t‖ ≤ C) (t : ℂ)
    (ht : |t.im| ≤ Y) : ‖f t‖ ≤ C := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (Complex.im ⁻¹' Ioo (-Y) Y) = Complex.im ⁻¹' Icc (-Y) Y := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
  refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) ?_ ?_ ?_ ?_ (abs_le.1 ht).1 (abs_le.1 ht).2
  · apply DifferentiableOn.diffContOnCl
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    intro z hz
    exact (hd z (abs_le.2 ⟨hz.1, hz.2⟩)).differentiableWithinAt
  · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound C₀ ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    simpa using hb z (abs_le.2 ⟨hz.1.le, hz.2.le⟩)
  · intro z hz
    exact h_edge_surj z (by rw [hz, abs_neg, abs_of_pos hY])
  · intro z hz
    exact h_edge_surj z (by rw [hz, abs_of_pos hY])

theorem exp_pi_le_25 : rexp π ≤ 25 := by
  have h1 : rexp π ≤ rexp 3.15 := Real.exp_le_exp.2 Real.pi_lt_d2.le
  have h2 : rexp 3.15 = rexp 1 ^ 3 * rexp 0.15 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h3 := Real.add_one_le_exp (-0.15)
  have h4 : rexp 0.15 * rexp (-0.15) = 1 := by rw [← Real.exp_add]; norm_num
  have h5 : rexp 0.15 ≤ 1 / 0.85 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.exp_pos 0.15]
  have reduction_coordinate_height_dichotomy : rexp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  calc rexp π ≤ rexp 1 ^ 3 * rexp 0.15 := h2 ▸ h1
    _ ≤ 2.7182818286 ^ 3 * (1 / 0.85) := mul_le_mul reduction_coordinate_height_dichotomy h5 (Real.exp_pos _).le (by norm_num)
    _ ≤ 25 := by norm_num

theorem composite_bound_valuation_degree_torsion {a A B E M x : ℝ} (ha4 : 4 ≤ a) (ha : a ≤ 25) (hA : a ≤ A) (hB : a ≤ B) (h_e_eq_zero : 0 ≤ E)
    (hE : E * B = A) (hM : 0 ≤ M) (hx : 0 ≤ x) :
    x * a + (M + x * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) ≤ 60 * x + 30 * M * A⁻¹ := by
  have h_poly_coeff_nonneg : 0 < A := by linarith
  set u := A⁻¹ with hu
  have lex_value_group : A * u = 1 := mul_inv_cancel₀ h_poly_coeff_nonneg.ne'
  have hu0 : 0 < u := inv_pos.2 h_poly_coeff_nonneg
  have eta_in_interval : u ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left (ha4.trans hA) hu0.le]
  have hD : 0 < (A - u) / 2 := by linarith
  have h1 : E * a ≤ A := by nlinarith [mul_le_mul_of_nonneg_left hB h_e_eq_zero]
  have h2 : 4 * E ≤ A := by nlinarith [mul_le_mul_of_nonneg_left ha4 h_e_eq_zero]
  have h_mul_identity : M * u * A = M := by rw [mul_assoc, mul_comm u A, lex_value_group, mul_one]
  have matrix_u_product_bound : M * u * u ≤ M * (1 / 4) * (1 / 4) := by
    have := mul_le_mul eta_in_interval eta_in_interval hu0.le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hM]
  have hxu : x * u ≤ x * (A / 16) := by
    apply mul_le_mul_of_nonneg_left _ hx
    nlinarith [mul_le_mul_of_nonneg_right eta_in_interval h_poly_coeff_nonneg.le]
  have key : (M + x * E) / ((A - u) / 2) * ((a + 1) / 2) ≤ 30 * M * u + 2 * x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left ha hM, mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hx]
  nlinarith [mul_le_mul_of_nonneg_left ha hx]

theorem int_div_nat_imag_zero (k : ℤ) (n : ℕ) : ((k : ℂ) / n).im = 0 := by
  rw [show (k : ℂ) / n = ((k / n : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_im _

theorem pi_n_mul_imag (n : ℕ) (t : ℂ) : ((π : ℂ) * n * t).im = π * n * t.im := by simp

end dirichlet_kernel_interpolation

open dirichlet_kernel_interpolation in
theorem periodic_analytic_strip_bound_main_result_and_hypothesis_chain_3 : dirichlet_kernel_interpolation := by
  intro φ Y M ε n hodd hY hφ hper complex_sign_to_zmod2 t ht
  obtain ⟨m, hm⟩ := hodd
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have hn : n ≠ 0 := quadratic_form_real_part_nonnegativity.ne'
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have log_height_nonneg_5 : 0 < Y := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hper 0 (by simp; linarith)).2
  have hε : 0 ≤ ε := (norm_nonneg _).trans (complex_sign_to_zmod2 0 quadratic_form_real_part_nonnegativity)
  have h_periodic_shift : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t := fun t ht => (hper t ht).1
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ t, sin_pi_n_t n t = 0 → interpolant_error φ n m t = 0 := fun t h => by
    obtain ⟨k, rfl⟩ := sin_pi_n_t_zeros hn h
    exact interpolant_error_vanishes_at_nodes φ n m quadratic_form_real_part_nonnegativity Y log_height_nonneg_5.le h_periodic_shift k
  have finrank_eq_2 : ∀ t, sin_pi_n_t n t = 0 → t.im = 0 := fun t h => by
    obtain ⟨k, rfl⟩ := sin_pi_n_t_zeros hn h
    exact int_div_nat_imag_zero k n
  have hdψ : ∀ t : ℂ, |t.im| ≤ Y → ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ (interpolant_error φ n m) s := fun t ht =>
    (hφ t ht).eventually_analyticAt.mono fun s hs => hs.differentiableAt.sub (interpolation_operator_holomorphic φ n m s)
  have h_q_in_omega_set : ∀ t : ℂ, |t.im| ≤ Y → DifferentiableAt ℂ (scaled_difference (interpolant_error φ n m) n) t := fun t ht =>
    quotient_by_sin_differentiable hn (hdψ t ht) (house_zero_eq_zero_house_function_and_theta_polynomials t)
  have h_periodicity : ∀ t : ℂ, |t.im| ≤ Y → interpolant_error φ n m (t + 1) = interpolant_error φ n m t := fun t ht => by
    simp only [interpolant_error, h_periodic_shift t ht, interpolation_operator_periodic]
  obtain ⟨C₀, hC₀⟩ := continuous_periodic_bounded (fun t ht => (h_q_in_omega_set t ht).continuousAt)
    (fun t ht => quotient_periodicity log_height_nonneg_5 h_periodicity t ht (finrank_eq_2 t))
  set a := rexp π with a_norm_sq
  set A := rexp (π * n * Y) with set_a_def
  set B := rexp (π * Y) with filter_set
  set E := rexp (2 * π * m * Y) with h_etale_chart_3
  have ha4 : 4 ≤ a := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  have hpi := Real.pi_pos
  have hA : a ≤ A := Real.exp_le_exp.2 (by nlinarith [mul_le_mul hnR hY zero_le_one (by linarith)])
  have hB : a ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have hb_applied : E * B = A := by
    rw [h_etale_chart_3, filter_set, set_a_def, ← Real.exp_add]
    congr 1
    rw [hm]; push_cast; ring
  have hA1 : 1 < A := by linarith
  have hD : 0 < (A - A⁻¹) / 2 := by
    have : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
    linarith
  have h_edge_surj : ∀ z : ℂ, |z.im| = Y → ‖scaled_difference (interpolant_error φ n m) n z‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) := by
    intro z hz
    have h_y_lt_im : |z.im| ≤ Y := hz.le
    have hs : sin_pi_n_t n z ≠ 0 := fun h => by
      have := finrank_eq_2 z h
      rw [this, abs_zero] at hz
      linarith
    simp only [scaled_difference, hs, ↓reduceIte]
    rw [norm_div]
    have hnum : ‖interpolant_error φ n m z‖ ≤ M + n * ε * E := by
      calc ‖interpolant_error φ n m z‖ ≤ ‖φ z‖ + ‖interpolation_operator φ n m z‖ := norm_sub_le _ _
        _ ≤ M + n * ε * E := by
          gcongr
          · exact (hper z h_y_lt_im).2
          · have := interpolant_norm_bound φ n m hm ε complex_sign_to_zmod2 z
            rwa [hz] at this
    have hden : (A - A⁻¹) / 2 ≤ ‖sin_pi_n_t n z‖ := by
      have := sin_norm_lower_bound_dirichlet_kernel_interpolation ((π : ℂ) * n * z)
      rw [pi_n_mul_imag, abs_mul, abs_mul, abs_of_pos hpi, Nat.abs_cast, hz] at this
      rw [set_a_def, ← Real.exp_neg]
      exact this
    exact div_le_div₀ (by positivity) hnum hD hden
  have hq : ‖scaled_difference (interpolant_error φ n m) n t‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) :=
    phragmen_lindelof_stripe_bound log_height_nonneg_5 h_q_in_omega_set hC₀ h_edge_surj t (ht.trans (by
      rw [div_le_iff₀ (by linarith)]; nlinarith))
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at ht
    linarith
  have hmt : 2 * π * m * |t.im| ≤ π := by
    have module_hom : (2 * m : ℝ) ≤ n := by rw [hm]; push_cast; linarith
    have h1 : (2 * m : ℝ) * |t.im| ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right module_hom (abs_nonneg t.im)]
    calc 2 * π * m * |t.im| = π * ((2 * m : ℝ) * |t.im|) := by ring
      _ ≤ π * 1 := mul_le_mul_of_nonneg_left h1 hpi.le
      _ = π := mul_one π
  have hint : ‖interpolation_operator φ n m t‖ ≤ n * ε * a := by
    exact (interpolant_norm_bound φ n m hm ε complex_sign_to_zmod2 t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmt) (mul_nonneg (Nat.cast_nonneg n) hε))
  have s_in_open_unit_ball : ‖sin_pi_n_t n t‖ ≤ (a + 1) / 2 := by
    refine (sin_norm_upper_bound_dirichlet_kernel_interpolation _).trans ?_
    rw [pi_n_mul_imag, abs_mul, abs_mul, abs_of_pos hpi, Nat.abs_cast]
    have h1 : rexp (π * n * |t.im|) ≤ a := Real.exp_le_exp.2 (by nlinarith)
    have h2 : rexp (-(π * n * |t.im|)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := abs_nonneg t.im; have := mul_nonneg hpi.le (Nat.cast_nonneg n (α := ℝ)); nlinarith)
    linarith
  have h_tendsto : ‖interpolant_error φ n m t‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) := by
    rw [quotient_times_sin_equals_psi (house_zero_eq_zero_house_function_and_theta_polynomials t), norm_mul]
    exact mul_le_mul hq s_in_open_unit_ball (norm_nonneg _) (div_nonneg (by positivity) hD.le)
  have hsplit : φ t = interpolation_operator φ n m t + interpolant_error φ n m t := by simp [interpolant_error]
  have exp_nilpotent_intertiner : rexp (-π * n * Y) = A⁻¹ := by rw [set_a_def, ← Real.exp_neg]; congr 1; ring
  have hfin := composite_bound_valuation_degree_torsion ha4 exp_pi_le_25 hA hB (Real.exp_pos _).le hb_applied hM
    (mul_nonneg (Nat.cast_nonneg n) hε)
  rw [hsplit, exp_nilpotent_intertiner]
  calc ‖interpolation_operator φ n m t + interpolant_error φ n m t‖ ≤ ‖interpolation_operator φ n m t‖ + ‖interpolant_error φ n m t‖ := norm_add_le _ _
    _ ≤ n * ε * a + (M + n * ε * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) := add_le_add hint h_tendsto
    _ ≤ 60 * n * ε + 30 * M * A⁻¹ := by linarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain
