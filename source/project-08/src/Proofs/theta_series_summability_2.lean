module
public import Proofs.theta_series_modular_lift

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Real Matrix UpperHalfPlane Function.Periodic

namespace theta_series_summability

theorem summable_product_of_nonneg_summable (g : ℤ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg : Summable g) :
    ∀ k : ℕ, Summable fun v : Fin k → ℤ => ∏ i, g (v i)
  | 0 => Summable.of_finite
  | k + 1 => by
    have h := Summable.mul_of_nonneg hg (summable_product_of_nonneg_summable g hg0 hg k) (fun j => hg0 j)
      (fun v => Finset.prod_nonneg fun i _ => hg0 (v i))
    refine (Equiv.summable_iff (Fin.consEquiv fun _ : Fin (k + 1) => ℤ)).mp (h.congr fun w => ?_)
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

theorem gaussian_sum_summable {T : ℝ} (hT : 0 < T) :
    Summable fun v : Fin 3 → ℤ => Real.exp (-π * (T * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  have h1 : Summable fun j : ℤ => Real.exp (-π * (T * (j : ℝ) ^ 2)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun j => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  refine (summable_product_of_nonneg_summable _ (fun j => (Real.exp_pos _).le) h1 3).congr fun v => ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def theta_term_theta_series_summability_2 (p : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (τ : ℂ) (x : Fin 3 → ZMod p)
    (v : Fin 3 → ℤ) : ℂ :=
  if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

theorem theta_sum_expansion {p : ℕ} [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (x : Fin 3 → ZMod p) : theta_series_mod_p κ τ x = ∑' v, theta_term_theta_series_summability_2 p κ τ x v := rfl

theorem norm_exp_qparam (p : ℕ) (hp : p ≠ 0) (τ : ℂ) (N : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * (N : ℂ) / (48 * p))‖ =
      Real.exp (-π * (τ.im / (24 * p) * (N : ℝ))) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : 2 * π * Complex.I * τ * (N : ℂ) / (48 * p) =
      (Complex.I * τ) * ((2 * π * N / (48 * p) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.norm_exp, h, Complex.re_mul_ofReal, Complex.I_mul_re]
  congr 1
  field_simp
  ring

theorem coeff_bounded_by_one_theta_series_summability_2 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (v : Fin 3 → ℤ) :
    |κ v| ≤ 1 := by
  have h : κ v ^ 2 ≤ 1 := by
    rw [hκ.1 v]
    split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem exponential_sum_term_bound {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ)
    (τ : ℂ) (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ‖theta_term_theta_series_summability_2 p κ τ x v‖ ≤ Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  unfold theta_term_theta_series_summability_2
  split_ifs
  · rw [norm_mul, norm_exp_qparam p hp]
    have hk : ‖(κ v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast coeff_bounded_by_one_theta_series_summability_2 hκ v
    calc ‖(κ v : ℂ)‖ * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ)))
        ≤ 1 * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = _ := one_mul _
  · simpa using (Real.exp_pos _).le

theorem summable_theta_term_norm {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : is_valid_theta_kernel n κ) {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 3 → ZMod p) :
    Summable fun v => ‖theta_term_theta_series_summability_2 p κ τ x v‖ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  exact Summable.of_nonneg_of_le (fun v => norm_nonneg _) (exponential_sum_term_bound hp hκ τ x)
    (gaussian_sum_summable (by positivity))

def quotient_index (n : ℕ) (v : Fin 3 → ℤ) : ℕ := ((v ⬝ᵥ v - 2 * n) / 48).toNat

theorem dot_product_nonneg_theta_series_summability_2 (v : Fin 3 → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem dot_product_decomposition_theta_series_summability_2 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ)
    {v : Fin 3 → ℤ} (boolean_component_weight : κ v ≠ 0) : v ⬝ᵥ v = 48 * (quotient_index n v : ℤ) + 2 * n := by
  have hsq : κ v ^ 2 ≠ 0 := pow_ne_zero 2 boolean_component_weight
  rw [hκ.1 v] at hsq
  split_ifs at hsq with hc
  · obtain ⟨c, hc'⟩ := hc.2.symm.dvd
    have h0 := dot_product_nonneg_theta_series_summability_2 v
    have hc0 : 0 ≤ c := by omega
    unfold quotient_index
    rw [hc', Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_of_nonneg hc0]
    omega
  · exact absurd rfl hsq

theorem mem_piFinset_of_dot_product {v : Fin 3 → ℤ} {N : ℤ} (h : v ⬝ᵥ v = N) :
    v ∈ Fintype.piFinset fun _ => Finset.Icc (-N) N := by
  rw [Fintype.mem_piFinset]
  intro i
  have hi : v i * v i ≤ N := h ▸ Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (v i)
  have h2 := Int.le_self_sq (-v i)
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

noncomputable def bounded_integer_vectors_sum_sq_eq_2n (p n : ℕ) (x : Fin 3 → ZMod p) (m : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(48 * m + 2 * n : ℤ)) (48 * m + 2 * n)).filter
    fun v => v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x

theorem mem_bounded_integer_vectors_of_dot_and_div {p n : ℕ} {x : Fin 3 → ZMod p} {m : ℕ} {v : Fin 3 → ℤ} :
    v ∈ bounded_integer_vectors_sum_sq_eq_2n p n x m ↔ v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x := by
  unfold bounded_integer_vectors_sum_sq_eq_2n
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_piFinset_of_dot_product h.1, h⟩⟩

theorem qparam_shift_identity {p : ℕ} (hp : p ≠ 0) (n m : ℕ) (τ : ℂ) :
    Complex.exp (2 * π * Complex.I * τ * ((48 * m + 2 * n : ℤ) : ℂ) / (48 * p)) /
      qParam (24 * p) τ ^ n = qParam p τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

theorem indicator_decomposition_theta_series_summability_2 {p n : ℕ} (hp : p ≠ 0) (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : is_valid_theta_kernel n κ) (τ : ℂ) (x : Fin 3 → ZMod p) (m : ℕ) (v : Fin 3 → ℤ) :
    (quotient_index n ⁻¹' {m}).indicator (fun v => theta_term_theta_series_summability_2 p κ τ x v / qParam (24 * p) τ ^ n) v =
      if v ∈ bounded_integer_vectors_sum_sq_eq_2n p n x m then (κ v : ℂ) * qParam p τ ^ m else 0 := by
  by_cases hs : v ∈ bounded_integer_vectors_sum_sq_eq_2n p n x m
  · simp only [hs, ↓reduceIte]
    obtain ⟨psi_single_dot_v_eq_psi_v, hx⟩ := mem_bounded_integer_vectors_of_dot_and_div.1 hs
    have total_coeff_degree : quotient_index n v = m := by
      unfold quotient_index
      rw [psi_single_dot_v_eq_psi_v]
      omega
    rw [Set.indicator_of_mem (by simpa using total_coeff_degree)]
    simp only [theta_term_theta_series_summability_2, hx, ↓reduceIte]
    rw [psi_single_dot_v_eq_psi_v, mul_div_assoc]
    push_cast
    rw [← qparam_shift_identity hp n m τ]
    push_cast
    rfl
  · simp only [hs, ↓reduceIte]
    by_cases total_coeff_degree : quotient_index n v = m
    · rw [Set.indicator_of_mem (by simpa using total_coeff_degree)]
      by_cases hx : (fun i => (v i : ZMod p)) = x
      · by_cases hk : κ v = 0
        · simp [theta_term_theta_series_summability_2, hx, hk]
        · exact absurd (mem_bounded_integer_vectors_of_dot_and_div.2 ⟨by rw [dot_product_decomposition_theta_series_summability_2 hn hκ hk, total_coeff_degree], hx⟩) hs
      · simp [theta_term_theta_series_summability_2, hx]
    · exact Set.indicator_of_notMem (by simpa using total_coeff_degree) _

end theta_series_summability

open theta_series_summability in
theorem q_expansion_integer_coefficients_existence : q_expansion_exists := by
  intro p n _ κ _ hn hκ x
  have h_n_le_19 : n ≤ 19 := by omega
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨fun m => ∑ v ∈ bounded_integer_vectors_sum_sq_eq_2n p n x m, κ v, fun τ => ?_, ?_⟩
  · have hF : Summable fun v => ‖theta_term_theta_series_summability_2 p κ τ x v / qParam (24 * p) τ ^ n‖ := by
      simpa [norm_div] using
        (summable_theta_term_norm hp hκ τ.im_pos x).div_const ‖qParam (24 * p) (τ : ℂ) ^ n‖
    have has_fderiv_series : HasSum (fun v => theta_term_theta_series_summability_2 p κ τ x v / qParam (24 * p) τ ^ n)
        (theta_series_mod_p κ τ x / qParam (24 * p) τ ^ n) := by
      rw [theta_sum_expansion]
      exact (summable_norm_iff.mp (summable_theta_term_norm hp hκ τ.im_pos x)).hasSum.div_const _
    have last_component : ∀ m, ∑' v : ↑(quotient_index n ⁻¹' {m}), theta_term_theta_series_summability_2 p κ τ x v / qParam (24 * p) τ ^ n =
        ((∑ v ∈ bounded_integer_vectors_sum_sq_eq_2n p n x m, κ v : ℤ) : ℂ) * qParam p τ ^ m := by
      intro m
      rw [tsum_subtype (quotient_index n ⁻¹' {m})
          (fun v => theta_term_theta_series_summability_2 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n),
        tsum_congr (indicator_decomposition_theta_series_summability_2 hp h_n_le_19 hκ τ x m),
        tsum_eq_sum (s := bounded_integer_vectors_sum_sq_eq_2n p n x m) (fun v boolean_component_weight => by simp [boolean_component_weight]),
        Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_mul]
      push_cast
      rfl
    have h_tsum_eq_2 : ∀ m, ∑' v : ↑(quotient_index n ⁻¹' {m}), ‖theta_term_theta_series_summability_2 p κ τ x v / qParam (24 * p) τ ^ n‖ =
        ∑ v ∈ bounded_integer_vectors_sum_sq_eq_2n p n x m, ‖(κ v : ℂ) * qParam p τ ^ m‖ := by
      intro m
      rw [tsum_subtype (quotient_index n ⁻¹' {m})
        (fun v => ‖theta_term_theta_series_summability_2 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n‖)]
      rw [tsum_congr fun v => (norm_indicator_eq_indicator_norm _ v).symm]
      rw [tsum_congr fun v => congrArg norm (indicator_decomposition_theta_series_summability_2 hp h_n_le_19 hκ τ x m v)]
      rw [tsum_eq_sum (s := bounded_integer_vectors_sum_sq_eq_2n p n x m) (fun v boolean_component_weight => by simp [boolean_component_weight])]
      exact Finset.sum_congr rfl fun v boolean_component_weight => by simp [boolean_component_weight]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
        (hF.hasSum.tsum_fiberwise (quotient_index n)).summable
      rw [h_tsum_eq_2 m]
      show ‖((∑ v ∈ bounded_integer_vectors_sum_sq_eq_2n p n x m, κ v : ℤ) : ℂ) * _‖ ≤ _
      push_cast
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    · convert has_fderiv_series.tsum_fiberwise (quotient_index n) using 1
      funext m
      rw [last_component m]
  · exact (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by
      rw [mem_bounded_integer_vectors_of_dot_and_div]
      simp).symm

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
