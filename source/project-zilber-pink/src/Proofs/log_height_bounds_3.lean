import Proofs.ultrametric_height_axioms
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.height_axioms_and_bounds
open Matrix Complex theta_series_lie_algebra.height_bounds_and_theta_series_approximation theta_series_lie_algebra.lie_algebra_height_and_submodule

theorem logHeight_pow_int {k : vector_field_and_frame_conditions} [NumberField k] (x : k) (t : ℤ) :
    Height.logHeight₁ (x ^ t) = |(t : ℝ)| * Height.logHeight₁ x := by
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Height.logHeight₁_pow]; simp
  · rw [_root_.zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow]; simp

theorem logHeight_root_of_unity {k : vector_field_and_frame_conditions} [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem logHeight_upper_bound (h0 : quotient_ker_one_minus_sigma_mod_range) {k : vector_field_and_frame_conditions} [NumberField k] (b : k) (X : ℝ) (hb : minimal_height_height_bounds_and_theta_series_approximation ![1, (b : ℂ)] ≤ X) :
    Height.logHeight₁ b ≤ 4 * X * Module.finrank ℚ k := by
  let w_of_WEx_identity : Fin 2 → k := ![1, b]
  let v2 : Fin 2 → ℂ := ![1, (b : ℂ)]
  have hw : ∀ q, ((w_of_WEx_identity q : k) : ℂ) = v2 q := fun q => by fin_cases q <;> simp [w_of_WEx_identity, v2]
  let y : Fin 2 × Fin 2 → k := fun p => w_of_WEx_identity p.1 / w_of_WEx_identity p.2
  have global_presentation_existence_conjecture_trivial : v2 ≠ 0 := fun h => by simpa [v2] using congrFun h 0
  have hy : ∀ p, ((y p : k) : ℂ) = scaling_factor_existence v2 p := fun p => by
    have := map_div₀ k.val (w_of_WEx_identity p.1) (w_of_WEx_identity p.2)
    simp only [IntermediateField.coe_val] at this
    simp only [y, scaling_factor_existence, this, hw]
  have h2 := ((h0.1 (Fin 2) v2).2.2.2 k y global_presentation_existence_conjecture_trivial hy).2
  have hd : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hs : Height.logHeight₁ b ≤ ∑ p, Height.logHeight₁ (y p) := by
    have e : y (1, 0) = b := by simp [y, w_of_WEx_identity]
    rw [← e]
    exact Finset.single_le_sum (f := fun p => Height.logHeight₁ (y p))
      (fun p _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ _)
  have h3 : ∑ p, Height.logHeight₁ (y p) ≤ 4 * minimal_height_height_bounds_and_theta_series_approximation v2 * Module.finrank ℚ k := by
    have e : ht y * Module.finrank ℚ k = ∑ p, Height.logHeight₁ (y p) := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [← e]
    have : ht y ≤ 4 * minimal_height_height_bounds_and_theta_series_approximation v2 := by
      have h5 := h2
      simp only [Fintype.card_fin] at h5
      norm_num at h5
      linarith
    exact mul_le_mul_of_nonneg_right this hd.le
  have h4 : 4 * minimal_height_height_bounds_and_theta_series_approximation v2 * Module.finrank ℚ k ≤ 4 * X * Module.finrank ℚ k :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith

theorem height_axioms_implication_chain : quotient_ker_one_minus_sigma_mod_range → definable_lattice_transfer → torsion_bound_number_field → replicate_row_bounded_scaling := by
  intro h0 h_filter_cond_2 h_intro_123 r
  obtain ⟨nat_matrix_to_real, hR⟩ := h_filter_cond_2 r
  obtain ⟨sigma_embedding_s_component, hD⟩ := h_intro_123
  refine ⟨(5 + sigma_embedding_s_component) * nat_matrix_to_real + sigma_embedding_s_component, ?_⟩
  intro k _ X z hX hz
  have moller_column_decomposition : (1 : ℝ) ≤ Module.finrank ℚ k := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    exact_mod_cast this
  have hX1 : 1 ≤ X := moller_column_decomposition.trans hX
  have hX2 : (1 : ℝ) ≤ X + 2 := by linarith
  let β : Fin r → k := fun j => ⟨matrix_quadratic_form_bounds.ex (z j), (hz j).1⟩
  have beta_ne_zero : ∀ j, β j ≠ 0 := fun j h => by
    have h' : ((β j : k) : ℂ) = 0 := by rw [h]; rfl
    exact Complex.exp_ne_zero _ h'
  let pr : (Fin r → ℤ) → k := fun a => ∏ j, β j ^ a j
  let ν : (Fin r → ℤ) → ℝ := fun a => Height.logHeight₁ (pr a)
  have lift_exists : ∀ a, pr a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (beta_ne_zero j)
  have h_nonneg_5 : ∀ a, 0 ≤ ν a := fun a => Height.zero_le_logHeight₁ _
  have matrix_map_eq : ∀ a (e : ℕ), (((pr a) ^ e : k) : ℂ) =
      Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (a j : ℂ))) := by
    intro a e
    have h1 : (((pr a) ^ e : k) : ℂ) = (∏ j, matrix_quadratic_form_bounds.ex (z j) ^ a j) ^ e := by
      have h2 := map_pow k.val (pr a) e
      simp only [IntermediateField.coe_val] at h2
      rw [h2]
      congr 1
      have h3 := map_prod k.val (fun j => β j ^ a j) Finset.univ
      simp only [IntermediateField.coe_val, map_zpow₀] at h3
      exact h3
    rw [h1]
    simp only [matrix_quadratic_form_bounds.ex, ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ b (e : ℕ), pr b ^ e = 1 ↔ ∃ a : ℤ, (e : ℂ) * ∑ j, z j * (b j : ℂ) = a := by
    intro b e
    have key : pr b ^ e = 1 ↔ Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (b j : ℂ))) = 1 := by
      rw [← matrix_map_eq b e]
      exact ⟨fun h => by simp [h], fun h => Subtype.val_injective (h.trans (show (1 : ℂ) = ((1 : k) : ℂ) from rfl))⟩
    rw [key, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      rw [mul_comm] at hm
      exact hm
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
  set X' : ℝ := (X + 2) ^ (4 + sigma_embedding_s_component) with hX'
  have h_x_prime_ge_one : 1 ≤ X' := one_le_pow₀ hX2
  have h_multiplicative : ∀ a b, pr (a + b) = pr a * pr b := fun a b => by
    simp only [pr, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (beta_ne_zero j) _ _
  have hsub : ∀ a b, ν (a + b) ≤ ν a + ν b := fun a b => by
    show Height.logHeight₁ (pr (a + b)) ≤ Height.logHeight₁ (pr a) + Height.logHeight₁ (pr b)
    rw [h_multiplicative]
    exact Height.logHeight₁_mul_le _ _
  have hhom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a := fun t a => by
    show Height.logHeight₁ (pr (t • a)) = |(t : ℝ)| * Height.logHeight₁ (pr a)
    have e : pr (t • a) = pr a ^ t := by
      simp only [pr, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, _root_.zpow_mul]
    rw [e, logHeight_pow_int]
  have h_extra_22 : ∀ i, ν (Pi.single i 1) ≤ X' := fun i => by
    have e : pr (Pi.single i 1) = β i := by
      simp only [pr]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    show Height.logHeight₁ (pr (Pi.single i 1)) ≤ X'
    rw [e]
    have h1 := logHeight_upper_bound h0 (β i) X (hz i).2
    have h2 : 4 * X * Module.finrank ℚ k ≤ 4 * X * X :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : 4 * X * X ≤ (X + 2) ^ 2 * (X + 2) ^ 2 := by
      rw [show 4 * X * X = 4 * (X * X) by ring]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h4 : (X + 2) ^ 2 * (X + 2) ^ 2 ≤ X' := by
      rw [← pow_add, hX']
      exact pow_le_pow_right₀ hX2 (by omega)
    linarith
  have h_diff_at_zero : ((Module.finrank ℚ k : ℝ) + 2) ^ sigma_embedding_s_component ≤ X' :=
    (pow_le_pow_left₀ (by positivity) (by linarith) sigma_embedding_s_component).trans (pow_le_pow_right₀ hX2 (by omega))
  have sieve_nonzero_cond : ∀ a, ν a * X' < 1 → ν a = 0 := fun a h => by
    obtain ⟨e, he0, -, he⟩ := hD k (pr a) (lift_exists a) (by
      have := mul_le_mul_of_nonneg_left h_diff_at_zero (h_nonneg_5 a)
      push_cast at this ⊢
      exact lt_of_le_of_lt this h)
    exact logHeight_root_of_unity he0.ne' he
  have h_r_bound_le_qy : (X' + 1) ^ nat_matrix_to_real ≤ (X + 2) ^ ((5 + sigma_embedding_s_component) * nat_matrix_to_real + sigma_embedding_s_component) := by
    have a1 : X' + 1 ≤ (X + 2) ^ (5 + sigma_embedding_s_component) := by
      have : (X + 2) ^ (5 + sigma_embedding_s_component) = X' * (X + 2) := by
        rw [hX']
        ring
      rw [this]
      nlinarith
    calc (X' + 1) ^ nat_matrix_to_real ≤ ((X + 2) ^ (5 + sigma_embedding_s_component)) ^ nat_matrix_to_real := pow_le_pow_left₀ (by linarith) a1 nat_matrix_to_real
      _ = (X + 2) ^ ((5 + sigma_embedding_s_component) * nat_matrix_to_real) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hX2 (Nat.le_add_right _ _)
  intro n hn
  have quadratic_form_real_part_nonnegativity : ν n = 0 := by
    obtain ⟨e, a, he, h_remainder_9⟩ := hn
    have h1 := congrFun h_remainder_9 ()
    simp only [Pi.smul_apply, nsmul_eq_mul] at h1
    exact logHeight_root_of_unity he.ne' ((hA n e).2 ⟨a (), h1⟩)
  obtain ⟨q, hq, hmem⟩ := hR ν X' h_x_prime_ge_one hsub hhom h_extra_22 sieve_nonzero_cond n quadratic_form_real_part_nonnegativity
  refine ⟨q, hq, Submodule.span_mono ?_ hmem⟩
  rintro b ⟨corollary_Q, h_place_height⟩
  refine ⟨fun j => (h_place_height j).trans h_r_bound_le_qy, ?_⟩
  obtain ⟨e, he0, h_remainder_18, he⟩ := hD k (pr b) (lift_exists b) (by
    rw [show Height.logHeight₁ (pr b) = 0 from corollary_Q, zero_mul]
    exact one_pos)
  obtain ⟨m, hm⟩ := (hA b e).1 he
  refine ⟨e, fun _ => m, he0, ?_, ?_⟩
  · have h1 : (e : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + 2) ^ sigma_embedding_s_component := by exact_mod_cast h_remainder_18
    exact h1.trans ((pow_le_pow_left₀ (by positivity) (by linarith)     sigma_embedding_s_component).trans
      (pow_le_pow_right₀ hX2 (Nat.le_add_left _ _)))
  · funext u
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact hm

end theta_series_lie_algebra.height_axioms_and_bounds
