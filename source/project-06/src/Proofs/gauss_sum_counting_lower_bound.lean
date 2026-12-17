module
public import Proofs.symplectic_mod_p_invariance
public import Proofs.matrix_entry_sum
public import Proofs.coprime_pair_counting
public import Proofs.prime_sum_lower_bound
public import Proofs.log_t_inequalities

@[expose] public section

namespace gauss_sum_counting_bounds

private theorem lower_bound_on_counting_function_gauss_sum_counting_bounds_3 {p : ℕ} [hpf : Fact p.Prime]
    (G : Matrix (Fin 2) (Fin 2) (ZMod p)) (hG : G.det = 1) (hG₀ : G 1 0 ≠ 0) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤ fiber_card p G T := by
  classical
  have hp := hpf.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨half_t_lower, hpL⟩ := half_T_size_lower_bounds hp2 hT hT₀
  have h_le_smul_symm : 2 * p * (T / (2 * p)) ≤ T := Nat.mul_div_le T (2 * p)
  have h_tl_upper_bound : T < 2 * p * (T / (2 * p) + 1) := by
    have h1 := Nat.div_add_mod T (2 * p)
    have h2 := Nat.mod_lt T (show 0 < 2 * p by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  set L := T / (2 * p) with hL
  set P := (Finset.Ioc (L / 8) L).filter Nat.Prime with hP
  have aeval_in_k0 : ∀ l ∈ P, l.Prime ∧ 2 * p < l ∧ L + 1 ≤ 8 * l ∧ l ≤ L := by
    intro l hl
    simp only [hP, Finset.mem_filter, Finset.mem_Ioc] at hl
    exact ⟨hl.2, by omega, by omega, hl.1.2⟩
  have all_primes_nonzero : ∀ l ∈ P, (l : ZMod p) ≠ 0 := by
    intro l hl
    obtain ⟨ring_equiv_mul_div_identity, intertwining_structured_decomposition_partition_3, -, -⟩ := aeval_in_k0 l hl
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp ring_equiv_mul_div_identity).1 hdvd
    omega
  have h_exists_13 : ∀ l ∈ P, p_plus_inverse_val p (G 1 0) l * l ≤ T := by
    intro l hl
    obtain ⟨-, -, -, h_lift_mem_span⟩ := aeval_in_k0 l hl
    have h1 : p_plus_inverse_val p (G 1 0) l * l ≤ 2 * p * l :=
      Nat.mul_le_mul_right _ (inverse_upper_bound (G 1 0) l).le
    have h2 : 2 * p * l ≤ 2 * p * L := Nat.mul_le_mul_left _ h_lift_mem_span
    omega
  have h_t : ∀ l ∈ P, T ≤ 17 * p * l := by
    intro l hl
    obtain ⟨-, -, z_sub_x_ne_zero, -⟩ := aeval_in_k0 l hl
    have h1 : 2 * p * (L + 1) ≤ 2 * p * (8 * l) := Nat.mul_le_mul_left _ z_sub_x_ne_zero
    have h2 : 2 * p * (8 * l) ≤ 17 * p * l := by
      have e1 : 2 * p * (8 * l) = 16 * (p * l) := by ring
      have e2 : 17 * p * l = 17 * (p * l) := by ring
      omega
    omega
  have hs : ∀ c ∈ P.image (fun l => p_plus_inverse_val p (G 1 0) l * l),
      2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = G 1 0 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨ring_equiv_mul_div_identity, -, -, -⟩ := aeval_in_k0 l hl
    refine ⟨?_, h_exists_13 l hl, inverse_times_l_equals_c0 _ (all_primes_nonzero l hl)⟩
    have h1 := inverse_lower_bound p (G 1 0) l
    have h2 := ring_equiv_mul_div_identity.two_le
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ p_plus_inverse_val p (G 1  0) l * l := Nat.mul_le_mul (by omega) h2
  have h_factorization_9 := matrix_entry_sum_bound G hG (isUnit_iff_ne_zero.2 hG₀) _ hs
  rw [Finset.sum_image fun l hl l' hl' h => injective_inverse_times_prime (G 1 0)
    ⟨(aeval_in_k0 l hl).1, (aeval_in_k0 l hl).2.1.le⟩ ⟨(aeval_in_k0 l' hl').1, (aeval_in_k0 l' hl').2.1.le⟩ h] at h_factorization_9
  have hper : ∀ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤
      count_coprime_pairs_mod_p p (p_plus_inverse_val p (G 1 0) l * l) (G 0 0) (G 1 1) := by
    intro l hl
    obtain ⟨ring_equiv_mul_div_identity, intertwining_structured_decomposition_partition_3, -, -⟩ := aeval_in_k0 l hl
    exact lower_bound_on_counting_function_gauss_sum_counting_bounds_2 hp ring_equiv_mul_div_identity intertwining_structured_decomposition_partition_3 hG₀ (h_exists_13 l hl)
      (l_power_bound_from_T hp2 hT hT₀ (h_t l hl)) _ _
  have hk : (0 : ℝ) < 3 * p * (Nat.log 2 p + 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2)
      ≤ (L : ℝ) ^ 2 / (64 * Real.log L) / (3 * p * (Nat.log 2 p + 2)) :=
        ratio_T_half_T_inequality hp2 hT hT₀
    _ ≤ (∑ l ∈ P, (l : ℝ)) / (3 * p * (Nat.log 2 p + 2)) := by
        gcongr
        exact Nat.prime_sum_lower_bound_prime_sum_bounds half_t_lower
    _ = ∑ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) := Finset.sum_div _ _ _
    _ ≤ ∑ l ∈ P, (count_coprime_pairs_mod_p p (p_plus_inverse_val p (G 1 0) l * l) (G 0 0) (G 1 1) : ℝ) :=
        Finset.sum_le_sum hper
    _ ≤ fiber_card p G T := by exact_mod_cast h_factorization_9

theorem lower_bound_on_counting_function_SL2 {p : ℕ} [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      fiber_card p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T := by
  have det_bound_divisibility : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.det_coe
  by_cases h : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · rw [← symplectic_invariance]
    refine lower_bound_on_counting_function_gauss_sum_counting_bounds_3 _ ?_ ?_ hT hT₀
    · rw [Matrix.det_mul, det_bound_divisibility, Matrix.det_fin_two_of]
      ring
    · have h2 := det_bound_divisibility
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at h2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, h,
        zero_mul, mul_one, zero_add]
      exact right_ne_zero_of_mul (h2 ▸ one_ne_zero)
  · exact lower_bound_on_counting_function_gauss_sum_counting_bounds_3 _ det_bound_divisibility h hT hT₀

end gauss_sum_counting_bounds
