import Proofs.galois_descent_vanishing_transfer
import Proofs.integer_matrix_mod_equivalence

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer

theorem exp_int_one (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem exp_complex_nonzero (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem ex_pow_monotone (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem primitive_root_exp_one_over_n {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem exp_inv_pow_is_one {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have exp_half_product : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (primitive_root_exp_one_over_n p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [ex_pow_monotone, ← exp_int_one (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem theta_shift_by_integer (t0 : cocycle_and_monotonicity) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : fin_g_coproduct g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : valuation_ring_structure g, (coefficient_true_branch τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * coefficient_true_branch τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have theta_nonvanishing_bound : (N : ℚ) ≠ 0 := by positivity
  have height_bound_implications : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem gauss_sum_equality_under_congruence (t0 : cocycle_and_monotonicity) {N : ℕ} (hN : 0 < N) {a b : fin_g_coproduct g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : valuation_ring_structure g) :
    (coefficient_true_branch τ fun i => (a i : ℚ) / N) = coefficient_true_branch τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := theta_shift_by_integer t0 hN N h
  have height_bound_implications : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, exp_int_one, one_mul]
theorem matrix_congruence_implies_divisibility {K : ℕ} {A B : real_matrix g ℤ} (h : approx_mod_integer K A B) (a : fin_g_coproduct g → ℤ) (i : fin_g_coproduct g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem identity_congruence_implies_divisibility {K : ℕ} {A : real_matrix g ℤ} (h : approx_mod_integer K A 1) (a : fin_g_coproduct g → ℤ) (i : fin_g_coproduct g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := matrix_congruence_implies_divisibility (mod_equiv_symm h) a i
  rwa [one_mulVec] at this
theorem coefficient_sum_formula (M : ℕ) (τ : valuation_ring_structure g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : rational_theta_series M τ c = coefficient_true_branch τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [rational_theta_series]
theorem even_length_avg_formula (l : ℕ) (τ : valuation_ring_structure g) (a : finite_index_full_lattice g) : theta_function_evaluation_at_scaled_point (2 * l) τ a = coefficient_true_branch τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold theta_function_evaluation_at_scaled_point; congr 1; funext i; push_cast; ring

theorem gauss_sum_transformation_under_galois (t0 : cocycle_and_monotonicity) {M : ℕ} (M0 : 0 < M) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) {u : ℕ → real_matrix g ℤ}
    (hu : approx_mod_integer (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', is_Galois_equivariant_pair σ τ τ' u → rational_theta_series M τ c₀ ≠ 0 →
      rational_theta_series M τ' c₀ ≠ 0 ∧ (approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (unit_is_type_fn l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * unit_is_type_fn l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := theta_shift_by_integer t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using identity_congruence_implies_divisibility hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := exp_inv_pow_is_one M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, kappa_witness, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← coefficient_sum_formula] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (exp_complex_nonzero _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N theta_nonvanishing_bound d a => ?_⟩
  · rw [coefficient_sum_formula, gauss_sum_equality_under_congruence t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := identity_congruence_implies_divisibility h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [unit_is_type_fn, unit_is_type_fn, map_div₀, even_length_avg_formula, even_length_avg_formula, hκ (4 * l) N theta_nonvanishing_bound (by convert d using 1; ring), e1, e2]
    field_simp

theorem congruence_mod_four_implies_congruence_mod_K {K : ℕ} {A : real_matrix g ℤ} (d : 4 ∣ K) (h : approx_mod_integer 4 A 1) (h' : approx_mod_integer K A 1 ∨ approx_mod_integer K A (-1)) :
    approx_mod_integer K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := rel_dvd_of_dvd d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem galois_height_theory_from_modular_bound (a2 : index_type_option) (h4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (t0 : cocycle_and_monotonicity) : galois_height_theory := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ four_element_fin_vector
  have c2 := congruence_mod_four_implies_congruence_mod_K (lv.2.1.mul_left 2) four_element_fin_vector (congruence_mod_2M lv hγ)
  obtain ⟨k, hk⟩ := gauss_sum_transformation_under_galois t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl four_element_fin_vector)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l integral_operator_analytic => ?_⟩
  · funext c
    rw [boltzmann_factor, boltzmann_factor, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, unit_is_type_fn l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (rel_dvd_of_dvd ⟨16 * l ^ 2, by ring⟩ c), one_mul, unit_is_type_fn, unit_is_type_fn, even_length_avg_formula, even_length_avg_formula,
      gauss_sum_equality_under_congruence t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (identity_congruence_implies_divisibility c a i)]

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
