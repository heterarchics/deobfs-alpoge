import Proofs.witt_vector_approximation

section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition

private lemma two_n_plus_seven_le_two_pow_n_plus_six (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma two_cE_le_cE {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := two_n_plus_seven_le_two_pow_n_plus_six n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma pow_mul_c_pow_le_pow_tower {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have h_smul_eq : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left h_smul_eq E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (two_cE_le_cE hc hE)

private lemma iterated_function_monotone (a : ℕ) : Monotone (tower_growth_function_number_field_approximation_and_witt_vectors a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma a_plus_ten_sq_ge_seven (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma iterated_apply_positive (a i b : ℕ) : 1 ≤ (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma iterated_add_bound (a b Q : ℕ) : tower_growth_function_number_field_approximation_and_witt_vectors a (b + Q) ≤ (Q + 2) ^ tower_growth_function_number_field_approximation_and_witt_vectors a b := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (pow_mul_c_pow_le_pow_tower (by omega) (by omega) (by omega) (a_plus_ten_sq_ge_seven a))

private lemma iterated_le_pow_of_le_pow (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    tower_growth_function_number_field_approximation_and_witt_vectors a x ≤ y ^ tower_growth_function_number_field_approximation_and_witt_vectors a M := by
  have is_step_fn : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc tower_growth_function_number_field_approximation_and_witt_vectors a x ≤ tower_growth_function_number_field_approximation_and_witt_vectors a (y ^ M) := iterated_function_monotone a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ tower_growth_function_number_field_approximation_and_witt_vectors a M := pow_mul_c_pow_le_pow_tower hy (by omega) (by omega) (a_plus_ten_sq_ge_seven a)

theorem iterate_bound_on_shifted_value_main : iterate_bound_on_shifted_value := by
  intro a i b Q
  induction i with
  | zero => simpa using iterated_add_bound a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (tower_growth_function_number_field_approximation_and_witt_vectors a) (i + 1) b]
    exact iterated_le_pow_of_le_pow a (by omega) (iterated_apply_positive a i b) ih

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
