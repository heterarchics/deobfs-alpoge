import Proofs.height_lattice_definitions
section

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
theorem scaling_factor_at_least_one {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) : 1 ≤ scaling_factor_height_and_lattice_definitions r a := by
  unfold scaling_factor_height_and_lattice_definitions
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)

theorem opaque_fn_times_r_le_sup {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (scaling_factor_height_and_lattice_definitions r a - 1) * r ≤ Finset.univ.sup a := by
  unfold scaling_factor_height_and_lattice_definitions
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _

theorem sup_le_sum {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem scaled_component_bounded_by_r_squared {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    scaled_component_height_and_lattice_definitions r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold scaled_component_height_and_lattice_definitions scaling_factor_height_and_lattice_definitions
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)

theorem opaque_fn_product_bound {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    a i + 1 ≤ scaling_factor_height_and_lattice_definitions r a * scaled_component_height_and_lattice_definitions r a i + scaling_factor_height_and_lattice_definitions r a := by
  have hk := scaling_factor_at_least_one hr a
  have h1 := Nat.div_add_mod (a i) (scaling_factor_height_and_lattice_definitions r a)
  have h2 := Nat.mod_lt (a i) (show 0 < scaling_factor_height_and_lattice_definitions r a by omega)
  unfold scaled_component_height_and_lattice_definitions
  omega

theorem opaque_theorem : scaling_properties := by
  intro N r a hr
  have hk := scaling_factor_at_least_one hr a
  have hsum : (∑ i, a i) + N ≤ scaling_factor_height_and_lattice_definitions r a * (∑ i, scaled_component_height_and_lattice_definitions r a i) + N * scaling_factor_height_and_lattice_definitions r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => opaque_fn_product_bound hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have h_ker_finrank_eq : (scaling_factor_height_and_lattice_definitions r a - 1) * r ≤ ∑ i, a i :=
    (opaque_fn_times_r_le_sup r a).trans (sup_le_sum a)
  refine ⟨scaled_component_bounded_by_r_squared hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, scaled_component_height_and_lattice_definitions r a i
    set k := scaling_factor_height_and_lattice_definitions r a
    have km1_r_le_a : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast h_ker_finrank_eq
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have finrank_pos_4 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have log_height_division_bound : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ finrank_pos_4]; exact km1_r_le_a
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left log_height_division_bound hN
    rw [mul_div_assoc]
    nlinarith
  · unfold scaling_factor_height_and_lattice_definitions
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (sup_le_sum a)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
