import Mathlib
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace automorphic_forms.integer_matrix_properties
open Filter Topology

variable {G X : Type} [Group G] [MulAction G X] (h : X → X → ℂ) (j : G → X → ℂ) (n : X → ℝ)
def t_pow_r_eq (x y : X) : ℝ := ‖h x y‖ / (n x * n y)
structure good_kernel_structure_poincare_series_automorphic : Prop where
  pos : ∀ x, 0 < n x
  cocycle_property : ∀ γ δ x, j (γ * δ) x = j γ (δ • x) * j δ x
  excluded_index : ∀ γ x, n (γ • x) * ‖j γ x‖ = n x
  diag : ∀ x, h x x = (n x * n x : ℝ)
  one : ∀ x y, x ≠ y → 1 < t_pow_r_eq h n x y
  three_way_shifted_sum : ∃ (C : ℝ) (c : ℕ), ∀ (γ : G) x y, t_pow_r_eq h n (γ • y) y ≤ C * (t_pow_r_eq h n x y * t_pow_r_eq h n (γ • x) y) ^ c
  sum : ∀ y, ∃ m : ℕ, Summable fun γ : G => (t_pow_r_eq h n (γ • y) y)⁻¹ ^ m
def term (k : ℕ) (y x : X) (γ : G) : ℂ := (h (γ • x) y * j γ x)⁻¹ ^ k
def final_property (k : ℕ) (y x : X) : ℂ := ∑' γ, term h j k y x γ

variable {h j n} (K : good_kernel_structure_poincare_series_automorphic h j n)
include K
theorem good_kernel_structure_poincare_series_automorphic.nonvanishing_of_jacobian (γ : G) (x : X) : j γ x ≠ 0 := fun e => (K.pos x).ne' (by rw [← K.excluded_index γ x, e, norm_zero, mul_zero])
theorem good_kernel_structure_poincare_series_automorphic.self (x : X) : t_pow_r_eq h n x x = 1 := by
  have := mul_pos (K.pos x) (K.pos x)
  rw [t_pow_r_eq, K.diag, Complex.norm_real, Real.norm_of_nonneg this.le, div_self this.ne']
theorem good_kernel_structure_poincare_series_automorphic.upper_tail_sup (x y : X) : 1 ≤ t_pow_r_eq h n x y := by
  by_cases e : x = y
  · rw [e, K.self]
  · exact (K.one x y e).le
theorem good_kernel_structure_poincare_series_automorphic.kernel_nonzero (x y : X) : h x y ≠ 0 := fun e => by
  have := K.upper_tail_sup x y
  rw [t_pow_r_eq, e, norm_zero, zero_div] at this
  exact absurd this (by norm_num)
theorem good_kernel_structure_poincare_series_automorphic.term_norm_identity (k : ℕ) (y x : X) (γ : G) :
    ‖term h j k y x γ‖ * (n x * n y) ^ k = (t_pow_r_eq h n (γ • x) y)⁻¹ ^ k := by
  have h1 := norm_pos_iff.2 (K.nonvanishing_of_jacobian γ x)
  have h2 := norm_pos_iff.2 (K.kernel_nonzero (γ • x) y)
  rw [term, norm_pow, ← mul_pow, norm_inv, norm_mul, t_pow_r_eq, inv_div, ← K.excluded_index γ x]
  congr 1
  field_simp
theorem good_kernel_structure_poincare_series_automorphic.measure_m_equals_opaque_constant (k : ℕ) (y x : X) (δ : G) : final_property h j k y (δ • x) = j δ x ^ k * final_property h j k y x := by
  rw [final_property, final_property, ← tsum_mul_left, ← (Equiv.mulRight δ).tsum_eq fun γ => j δ x ^ k * term h j k y x γ]
  refine tsum_congr fun γ => ?_
  have := K.nonvanishing_of_jacobian δ x
  rw [Equiv.coe_mulRight, term, term, ← mul_pow, K.cocycle_property, mul_smul, ← mul_assoc, mul_inv _ (j δ x), mul_comm (j δ x),
    inv_mul_cancel_right₀ this]
theorem good_kernel_structure_poincare_series_automorphic.summable_kernel_inverse_bound (y : X) : ∃ (m : ℕ) (u : G → ℝ), Summable u ∧ ∀ (γ : G) x,
    (t_pow_r_eq h n x y * t_pow_r_eq h n (γ • x) y)⁻¹ ^ m ≤ u γ := by
  obtain ⟨C, c, hC⟩ := K.three_way_shifted_sum
  obtain ⟨m, hm⟩ := K.sum y
  refine ⟨c * m, _, hm.mul_left (C ^ m), fun γ x => ?_⟩
  have h1 := K.upper_tail_sup (γ • y) y
  have h2 := mul_pos (one_pos.trans_le (K.upper_tail_sup x y)) (one_pos.trans_le (K.upper_tail_sup (γ • x) y))
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  exact hC γ x y
theorem good_kernel_structure_poincare_series_automorphic.real_quadratic_operator (y : X) : ∃ m : ℕ, ∀ R : ℝ, ∃ u : G → ℝ, Summable u ∧ ∀ k, m ≤ k → ∀ x, t_pow_r_eq h n x y ≤ R → ∀ γ,
    ‖term h j k y x γ‖ * (n x * n y) ^ k ≤ u γ := by
  obtain ⟨m, u, hu, h1⟩ := K.summable_kernel_inverse_bound y
  refine ⟨m, fun R => ⟨_, hu.mul_left (R ^ m), fun k hk x hx γ => ?_⟩⟩
  have a1 := K.upper_tail_sup x y
  have a2 := K.upper_tail_sup (γ • x) y
  rw [K.term_norm_identity]
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
    (le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hx m) (h1 γ x) (by positivity)
      (pow_nonneg (by linarith) m)))
  rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by linarith)]
theorem good_kernel_structure_poincare_series_automorphic.bounded_on (y : X) : ∃ m : ℕ, ∀ k, m ≤ k → ∃ B : ℝ, ∀ x, ‖final_property h j k y x‖ * n x ^ k ≤ B := by
  obtain ⟨m, u, hu, h1⟩ := K.summable_kernel_inverse_bound y
  refine ⟨2 * m, fun k hk => ⟨(∑' γ, 2 ^ m * u γ) / n y ^ k, fun x => ?_⟩⟩
  have sign_form : BddBelow (Set.range fun γ : G => t_pow_r_eq h n (γ • x) y) := ⟨1, Set.forall_mem_range.2 fun γ => K.upper_tail_sup _ _⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => t_pow_r_eq h n (γ • x) y) one_pos
  have p1 := K.pos (δ • x)
  have p2 := K.pos y
  have h2 : ∀ γ, ‖term h j k y (δ • x) γ * ((n (δ • x) * n y) ^ k : ℝ)‖ ≤ 2 ^ m * u γ := fun γ => by
    have a1 := K.upper_tail_sup (δ • x) y
    have a2 := K.upper_tail_sup (γ • δ • x) y
    have a3 := csInf_le sign_form ⟨γ * δ, rfl⟩
    simp only [mul_smul] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.term_norm_identity]
    refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ (δ • x)) (by positivity)))
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded (hu.mul_left (2 ^ m)).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, term h j k y (δ • x) γ = _ from K.measure_m_equals_opaque_constant k y x δ, norm_mul, norm_pow] at h3
  rw [le_div_iff₀ (by positivity), ← K.excluded_index δ x]
  refine le_of_eq_of_le ?_ h3
  rw [mul_pow, mul_pow]
  ring
theorem good_kernel_structure_poincare_series_automorphic.fin (y : X) : Finite (MulAction.stabilizer G y) := by
  obtain ⟨m, hm⟩ := K.sum y
  refine Set.Finite.subset (hm.tendsto_cofinite_zero.eventually_lt_const one_pos) fun γ (hγ : γ • y = y) hh => ?_
  simp only [Set.mem_setOf_eq, hγ, K.self, inv_one, one_pow, lt_irrefl] at hh
open Classical in
theorem good_kernel_structure_poincare_series_automorphic.ultralimit (y x : X) (e : ℕ) (he : 0 < e) (hx : ∀ γ : G, γ • x = y → x = y ∧ j γ x ^ e = 1) :
    Tendsto (fun m => final_property h j (e * m) y x * ((n x * n y) ^ (e * m) : ℝ)) atTop
      (𝓝 (∑' γ : G, if γ • x = y then 1 else 0)) := by
  obtain ⟨m₀, hm⟩ := K.real_quadratic_operator y
  obtain ⟨u, hu, h1⟩ := hm (t_pow_r_eq h n x y)
  have p := mul_pos (K.pos x) (K.pos y)
  have twisted_coeval_term : ∀ k γ, ‖term h j k y x γ * ((n x * n y) ^ k : ℝ)‖ = ‖term h j k y x γ‖ * (n x * n y) ^ k := fun k γ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [final_property, ← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence hu (fun γ => ?_) ((eventually_ge_atTop m₀).mono fun m hm γ =>
    (twisted_coeval_term _ γ).trans_le (h1 _ (hm.trans (Nat.le_mul_of_pos_left m he)) x le_rfl γ))
  split_ifs with a
  · obtain ⟨rfl, a1⟩ := hx γ a
    refine tendsto_const_nhds.congr fun m => ?_
    rw [term, a, K.diag, Complex.ofReal_pow, ← mul_pow, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 p.ne'), one_mul, pow_mul, inv_pow, a1, inv_one, one_pow]
  · have a1 := K.one _ _ a
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [twisted_coeval_term, K.term_norm_identity, pow_mul (t_pow_r_eq h n _ _)⁻¹]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ a1) he.ne')
theorem good_kernel_structure_poincare_series_automorphic.p_adic_limit_matrix_exists (y : X) : ∃ e₀ : ℕ, 0 < e₀ ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ e, 0 < e → e₀ ∣ e →
    Tendsto (fun m => final_property h j (e * m) y y * ((n y * n y) ^ (e * m) : ℝ)) atTop (𝓝 s) := by
  classical
  have := K.fin y
  have hf : (MulAction.stabilizer G y : Set G).Finite := Set.toFinite _
  let χ : MulAction.stabilizer G y →* ℂˣ := MonoidHom.mk' (fun γ => Units.mk0 (j γ y) (K.nonvanishing_of_jacobian _ _)) fun γ δ =>
    Units.ext ((K.cocycle_property γ δ y).trans (by rw [δ.2]; rfl))
  refine ⟨Nat.card (MulAction.stabilizer G y), Nat.card_pos, _, ?_, fun e he ⟨d, hd⟩ => K.ultralimit y y e he fun γ hγ => ⟨rfl, ?_⟩⟩
  · rw [tsum_eq_sum (s := hf.toFinset) fun γ hγ => if_neg fun a : γ • y = y => hγ (hf.mem_toFinset.2 a),
      Finset.sum_congr rfl fun γ hγ => if_pos (show γ • y = y from hf.mem_toFinset.1 hγ), Finset.sum_const, nsmul_one]
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hf.mem_toFinset.2 (one_smul G y)))
  · have h1 := congrArg Units.val ((map_pow χ ⟨γ, hγ⟩ _).symm.trans ((congrArg χ pow_card_eq_one').trans (map_one χ)))
    rw [Units.val_pow_eq_pow_val] at h1
    rw [hd, pow_mul, show j γ y ^ _ = 1 from h1, one_pow]
theorem good_kernel_structure_poincare_series_automorphic.spectrum_ncard (y : X) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop, final_property h j (e * m) y y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.p_adic_limit_matrix_exists y
  exact ⟨e, he, ((h1 e he dvd_rfl).eventually_ne hs).mono fun m hm => left_ne_zero_of_mul hm⟩
theorem good_kernel_structure_poincare_series_automorphic.inst_mem_setOf (y t : X) (specialization_transfer_preservation_polynomial_evaluation_and_n : ∀ γ : G, γ • y ≠ t) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop,
    final_property h j (e * m) t t * final_property h j (e * m) y y - final_property h j (e * m) y t * final_property h j (e * m) t y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.p_adic_limit_matrix_exists y
  obtain ⟨e', coroot_commutes_with_other_e, s', hs', h_coeff_eq_15⟩ := K.p_adic_limit_matrix_exists t
  have p := mul_pos he coroot_commutes_with_other_e
  have h2 := K.ultralimit t y _ p fun γ a => absurd a (specialization_transfer_preservation_polynomial_evaluation_and_n γ)
  have h3 := K.ultralimit y t _ p fun γ a => absurd (inv_smul_eq_iff.2 a.symm) (specialization_transfer_preservation_polynomial_evaluation_and_n γ⁻¹)
  simp only [specialization_transfer_preservation_polynomial_evaluation_and_n, if_false, tsum_zero] at h2
  have h4 := ((h_coeff_eq_15 _ p (dvd_mul_left _ _)).mul (h1 _ p (dvd_mul_right _ _))).sub (h3.mul h2)
  rw [mul_zero, sub_zero] at h4
  refine ⟨_, p, (h4.eventually_ne (mul_ne_zero hs' hs)).mono fun m hm e0 => hm ?_⟩
  push_cast
  simp only [mul_pow]
  linear_combination ((n t : ℂ) ^ (e * e' * m) * (n y : ℂ) ^ (e * e' * m)) ^ 2 * e0

end automorphic_forms.integer_matrix_properties
