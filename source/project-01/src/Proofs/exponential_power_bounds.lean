module
public import Proofs.iterative_lattice_bound

@[expose] public section

namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.dual_extension_main_theorem

private theorem four_n_le_two_pow_n {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem power_bound_exponential_iterative_lattice_bound {M e : ℕ} (hM : 10 ≤ M) (he : 2 ≤ e) :
    (2 * M * 2 ^ e + 2) ^ M * (1 + 2 ^ M) ≤ 2 ^ (M ^ 2 * e) := by
  have h4 := four_n_le_two_pow_n (n := M) (by omega)
  have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hbase : 2 * M * 2 ^ e + 2 ≤ 2 ^ (e + M) := by
    rw [pow_add]
    nlinarith
  have house_one_le_one_house_function_and_theta_polynomials : 1 + 2 ^ M ≤ 2 ^ (M + 1) := by
    have := Nat.one_le_two_pow (n := M)
    rw [pow_succ]
    omega
  have exp_nilpotent_intertiner : (e + M) * M + (M + 1) ≤ M ^ 2 * e := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 10 := ⟨M - 10, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
    ring_nf
    nlinarith [Nat.zero_le (n ^ 2 * d), Nat.zero_le (n * d), Nat.zero_le (n ^ 2)]
  calc (2 * M * 2 ^ e + 2) ^ M * (1 + 2 ^ M) ≤ (2 ^ (e + M)) ^ M * 2 ^ (M + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase M) house_one_le_one_house_function_and_theta_polynomials
    _ = 2 ^ ((e + M) * M + (M + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (M ^ 2 * e) := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

private theorem simplified_power_bound {M e : ℕ} (hM : 10 ≤ M) (he : 2 ≤ e) :
    2 * 2 ^ e * (1 + M * 2 ^ M) ≤ 2 ^ (M ^ 2 * e) := by
  have hlt : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hsq : 1 + M * 2 ^ M ≤ 2 ^ (2 * M) := by
    rw [two_mul, pow_add]
    nlinarith
  have exp_nilpotent_intertiner : 1 + e + 2 * M ≤ M ^ 2 * e := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 10 := ⟨M - 10, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
    ring_nf
    nlinarith [Nat.zero_le (n ^ 2 * d), Nat.zero_le (n * d), Nat.zero_le (n ^ 2)]
  calc 2 * 2 ^ e * (1 + M * 2 ^ M) ≤ 2 * 2 ^ e * 2 ^ (2 * M) := Nat.mul_le_mul_left _ hsq
    _ = 2 ^ (1 + e + 2 * M) := by rw [pow_add, pow_add, pow_one]
    _ ≤ 2 ^ (M ^ 2 * e) := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

theorem auxiliary_sequence_bound_iterative_lattice_bound_2 : auxiliary_sequence_bound_iterative_lattice_bound_3 := by
  intro M K hM
  refine ⟨fun k => (2 : ℝ) ^ M ^ (2 * (K - k) + 2),
    fun k => 2 * M * 2 ^ M ^ (2 * (K - (k + 1)) + 2), ?_, ?_, ?_⟩
  · simp
  · intro k _
    dsimp only
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : M ≤ M ^ (2 * (K - k) + 2) := Nat.le_self_pow (by omega) M
    have h3 : 2 ^ M ≤ 2 ^ M ^ (2 * (K - k) + 2) := Nat.pow_le_pow_right (by norm_num) h2
    exact_mod_cast h1.trans_le h3
  · intro k hk
    dsimp only
    obtain ⟨j, hj⟩ : ∃ j, K - (k + 1) = j := ⟨_, rfl⟩
    have hkj : K - k = j + 1 := by omega
    have hkj' : K - (k + 1) = j := hj
    simp only [hkj, hkj']
    set e := M ^ (2 * j + 2) with e_def
    have he : 2 ≤ e := by
      have : M ≤ M ^ (2 * j + 2) := Nat.le_self_pow (by omega) M
      omega
    have exp_nilpotent_intertiner : M ^ (2 * (j + 1) + 2) = M ^ 2 * e := by rw [e_def, ← pow_add]; ring_nf
    rw [exp_nilpotent_intertiner]
    have hg := power_bound_exponential_iterative_lattice_bound hM he
    have hs := simplified_power_bound hM he
    constructor
    · exact_mod_cast hg
    · have h_rs_bound : (2 : ℝ) * 2 ^ e * (1 + M * 2 ^ M) ≤ 2 ^ (M ^ 2 * e) := by exact_mod_cast hs
      have hc : (0 : ℝ) < 2 ^ e := by positivity
      have hB : (0 : ℝ) < 2 ^ (M ^ 2 * e) := by positivity
      have m_pos_x : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have ha : (1 + (M : ℝ) * 2 ^ M) / 2 ^ (M ^ 2 * e) ≤ 1 / (2 * 2 ^ e) :=    by
        rw [div_le_div_iff₀ hB (by positivity)]
        linarith
      have hb : (M : ℝ) / ((((2 * M * 2 ^ e : ℕ) : ℝ)) + 1) ≤ 1 / (2 * 2 ^ e)   := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 + (M : ℝ) * 2 ^ M) / 2 ^ (M ^ 2 * e) + M / ((((2 * M * 2 ^ e :    ℕ) : ℝ)) + 1)
          ≤ 1 / (2 * 2 ^ e) + 1 / (2 * 2 ^ e) := add_le_add ha hb
        _ = 1 / 2 ^ e := by field_simp; ring

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.dual_extension_main_theorem
