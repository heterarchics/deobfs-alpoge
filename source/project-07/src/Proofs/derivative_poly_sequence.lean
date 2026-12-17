module
public import Proofs.iterated_derivation_bound
public import Proofs.bounded_integer_combinations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

namespace degree_and_log_height_estimates

section h_section_8
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem derivative_of_constant_poly (p : F[X]) : coefficients_bounded_map (C p) = C (derivative p) := by
  ext1 i; rw [poly_poly_derivative_coeff_spec, coeff_C, coeff_C]; split_ifs <;> simp

theorem derivative_of_monomial (n : ℕ) (a : F[X]) : coefficients_bounded_map (monomial n a) = monomial n (derivative a) := by
  ext1 i; rw [poly_poly_derivative_coeff_spec, coeff_monomial, coeff_monomial]; split_ifs <;> simp

def recursive_step_poly (B R : F[X]) (E : F[X][X]) (m : ℕ) (A : F[X][X]) : F[X][X] :=
  coefficients_bounded_map A * (C B * C R) + derivative A * (E * C B) -
    A * (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))

def recursive_poly_sequence (B R : F[X]) (E A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | m + 1 => recursive_step_poly B R E m (recursive_poly_sequence B R E A m)

variable {t y : K} {D : Derivation F K K}

theorem derivative_of_aeval_degree_and_log_height_estimates (hD : D t = 1) (p : F[X]) : D (aeval t p) = aeval t (derivative p) := by
  rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]

theorem derivation_eval2_product_rule (hD : D t = 1) (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) = (coefficients_bounded_map A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, poly_poly_derivative_additive, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [derivative_of_monomial, derivative_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, map_natCast,
      derivative_of_aeval_degree_and_log_height_estimates hD, nsmul_eq_mul]
    ring

theorem derivative_power_product_identity (B R : F[X]) (m : ℕ) :
    B * R * derivative (B ^ (m + 1) * R ^ m) =
      (((m : F[X]) + 1) * (derivative B * R) + m * (B * derivative R)) * (B ^ (m + 1) * R ^ m) := by
  rcases m with _ | m
  · simp; ring
  · simp only [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring

theorem iterated_derivative_formula_degree_and_log_height_estimates (hD : D t = 1) {B R : F[X]} {E A : F[X][X]} {f : K}
    (hR : aeval t R * D y = E.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)
    (hf : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) (m : ℕ) :
    aeval t (B ^ (m + 1) * R ^ m) * D^[m] f = (recursive_poly_sequence B R E A m).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  induction m with
  | zero => simpa [recursive_poly_sequence] using hf
  | succ m ih =>
    have h2 := congrArg D ih
    rw [Derivation.leibniz, derivation_eval2_product_rule hD, derivative_of_aeval_degree_and_log_height_estimates hD, smul_eq_mul, smul_eq_mul] at h2
    have h4 := congrArg (aeval t) (derivative_power_product_identity B R m)
    simp only [map_mul, map_add, map_natCast, map_one] at h4
    rw [Function.iterate_succ_apply', recursive_poly_sequence, recursive_step_poly]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_natCast, eval₂_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h2 ih hR ⊢
    simp only [map_mul, map_pow] at h2 ih h4 ⊢
    linear_combination (aeval t B * aeval t R) * h2 + (aeval t B * eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y (derivative (recursive_poly_sequence B R E A m))) * hR -
      (D^[m] f) * h4 - (((m : K) + 1) * (aeval t (derivative B) * aeval t R) + m * (aeval t B * aeval t (derivative R))) * ih
end h_section_8

section Step
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]


theorem hensel_step_correctness {B R : F[X]} {E A : F[X][X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : coefficient_bounded_lemmas z 1 (C B)) (hR : coefficient_bounded_lemmas z 1 (C R)) (hE : coefficient_bounded_lemmas z 1 E)
    (d_a_param : bounded_bivariate_polynomial (C B) s) (derivative_of_twist_at_zero : bounded_bivariate_polynomial (C R) s) (lifted_point_value : bounded_bivariate_polynomial E s)
    (hA : coefficient_bounded_lemmas x N A) (dA : bounded_bivariate_polynomial A d) :
    bounded_bivariate_polynomial (recursive_step_poly B R E m A) (d + (s + s)) ∧
    coefficient_bounded_lemmas (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (recursive_step_poly B R E m A) := by
  set L := d + (s + s) + 1 with hL
  have h_biv_poly_bound : bounded_bivariate_polynomial (C (derivative B)) s := by rw [← derivative_of_constant_poly]; exact degree_bound_map_degree_and_log_height_estimates d_a_param
  have bounded_bivariate_poly : bounded_bivariate_polynomial (C (derivative R)) s := by rw [← derivative_of_constant_poly]; exact degree_bound_map_degree_and_log_height_estimates derivative_of_twist_at_zero
  have hB' : coefficient_bounded_lemmas z (s * 1) (C (derivative B)) := by rw [← derivative_of_constant_poly]; exact hB.coefficients_bounded_map d_a_param
  have hR' : coefficient_bounded_lemmas z (s * 1) (C (derivative R)) := by rw [← derivative_of_constant_poly]; exact hR.coefficients_bounded_map derivative_of_twist_at_zero
  have matrix_fderiv : bounded_bivariate_polynomial (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))
      (0 + (s + s)) := by
    rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
    exact degree_bound_add_degree_and_log_height_estimates (natDegree_mul_le_2 (bivariate_polynomial_bounded_at_zero _) (natDegree_mul_le_2 h_biv_poly_bound derivative_of_twist_at_zero))
      (natDegree_mul_le_2 (bivariate_polynomial_bounded_at_zero _) (natDegree_mul_le_2 d_a_param bounded_bivariate_poly))
  refine ⟨?_, ?_⟩
  · unfold recursive_step_poly
    refine degree_bound_sub_degree_and_log_height_estimates (degree_bound_add_degree_and_log_height_estimates (natDegree_mul_le_2 (degree_bound_map_degree_and_log_height_estimates dA) (natDegree_mul_le_2 d_a_param derivative_of_twist_at_zero))
      (natDegree_mul_le_2 (derivative_degree_bound_coefficient dA) (natDegree_mul_le_2 lifted_point_value d_a_param))) (natDegree_le_of_le (natDegree_mul_le_2 dA matrix_fderiv) (by omega))
  · have t1 := (hA.coefficients_bounded_map dA).mul (hB.mul hR d_a_param derivative_of_twist_at_zero) (degree_bound_map_degree_and_log_height_estimates dA) (natDegree_mul_le_2 d_a_param derivative_of_twist_at_zero)
    have t2 := (hA.poly_height_bound_derivative dA).mul (hE.mul hB lifted_point_value d_a_param) (derivative_degree_bound_coefficient dA) (natDegree_mul_le_2 lifted_point_value d_a_param)
    have hM : coefficient_bounded_lemmas (fun p : κ × κ => z p.1 * z p.2) ((2 * m + 1) * L ^ 3)
        (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R))) := by
      rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
      refine (((hB'.mul hR h_biv_poly_bound derivative_of_twist_at_zero).le_integer_shift (m + 1)).add ((hB.mul hR' d_a_param bounded_bivariate_poly).le_integer_shift m)).mono ?_
      calc (m + 1) * ((s + s + 1) * ((s + s + 1) * (s * 1 * 1))) + m * ((s + s + 1) * ((s + s + 1) * (1 * (s * 1))))
          ≤ (m + 1) * (L * (L * L)) + m * (L * (L * L)) := by gcongr <;> omega
        _ = (2 * m + 1) * L ^ 3 := by ring
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := hA.mul hM dA matrix_fderiv
    unfold recursive_step_poly
    refine ((t1.add t2).sub_2 bound_on_bind_one_pow_lie_lattice_entry_bounds).mono ?_
    calc (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (0 + (s + s)) + 1) * ((d + (0 + (s + s)) + 1) * (N * ((2 * m + 1) * L ^ 3)))
        ≤ L * (L * (L * N * (L * (L * 1)))) + L * (L * (L * N * (L * (L * 1)))) +
          L * (L * (N * ((2 * m + 1) * L ^ 3))) := by gcongr <;> omega
      _ = (2 * m + 3) * L ^ 5 * N := by ring
end Step

section Iterate
variable {F : Type} [Field F] [NumberField F]
open Height

def recursive_product_bound (g s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * recursive_product_bound g s m

omit [NumberField F] in
theorem step_degree_and_point_count {ι κ : Type} [Fintype ι] [Fintype κ] {B R : F[X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : coefficient_bounded_lemmas z 1 (C B)) (hR : coefficient_bounded_lemmas z 1 (C R)) (d_a_param : bounded_bivariate_polynomial (C B) s) (derivative_of_twist_at_zero : bounded_bivariate_polynomial (C R) s)
    (hQ : coefficient_bounded_lemmas x N (C (B ^ (m + 1) * R ^ m))) (weighted_sum_with_log_term : bounded_bivariate_polynomial (C (B ^ (m + 1) * R ^ m)) d) :
    bounded_bivariate_polynomial (C (B ^ (m + 1 + 1) * R ^ (m + 1))) (d + (s + s)) ∧
    coefficient_bounded_lemmas (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (C (B ^ (m + 1 + 1) * R ^ (m + 1))) := by
  have e : C (B ^ (m + 1 + 1) * R ^ (m + 1)) = C (B ^ (m + 1) * R ^ m) * (C B * C R) := by
    rw [← map_mul, ← map_mul]; ring_nf
  rw [e]
  refine ⟨natDegree_mul_le_2 weighted_sum_with_log_term (natDegree_mul_le_2 d_a_param derivative_of_twist_at_zero), (hQ.mul (hB.mul hR d_a_param derivative_of_twist_at_zero) weighted_sum_with_log_term (natDegree_mul_le_2 d_a_param derivative_of_twist_at_zero)).mono ?_⟩
  set L := d + (s + s) + 1 with hL
  have complexification_tensor_lift : 1 ≤ L := by omega
  calc L * (L * (N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) ≤ L * (L * (N * (L * (L * (1 * 1))))) := by
        gcongr <;> omega
    _ = L ^ 4 * N := by ring
    _ ≤ L ^ 5 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right complexification_tensor_lift (by norm_num))
    _ ≤ (2 * m + 3) * L ^ 5 * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem main_construction_existence_degree_and_log_height_estimates {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] {B R : F[X]} {E A : F[X][X]} {g s : ℕ}
    {x₀ : ι₀ → F} {z : κ → F} (hB : coefficient_bounded_lemmas z 1 (C B)) (hR : coefficient_bounded_lemmas z 1 (C R)) (hE : coefficient_bounded_lemmas z 1 E)
    (d_a_param : bounded_bivariate_polynomial (C B) s) (derivative_of_twist_at_zero : bounded_bivariate_polynomial (C R) s) (lifted_point_value : bounded_bivariate_polynomial E s) (hA : coefficient_bounded_lemmas x₀ 1 A) (dA : bounded_bivariate_polynomial A g)
    (hB₀ : coefficient_bounded_lemmas x₀ 1 (C B)) (h_bivariate_bounded : bounded_bivariate_polynomial (C B) g) (hx₀ : ∃ k, x₀ k = 1) (hz : ∃ k, z k = 1) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F),
      Fintype.card ι = Fintype.card ι₀ * (Fintype.card κ * Fintype.card κ) ^ m ∧
      logHeight x = logHeight x₀ + m * (2 * logHeight z) ∧ (∃ k, x k = 1) ∧
      bounded_bivariate_polynomial (recursive_poly_sequence B R E A m) (g + m * (s + s)) ∧ coefficient_bounded_lemmas x (recursive_product_bound g s m) (recursive_poly_sequence B R E A m) ∧
      bounded_bivariate_polynomial (C (B ^ (m + 1) * R ^ m)) (g + m * (s + s)) ∧
      coefficient_bounded_lemmas x (recursive_product_bound g s m) (C (B ^ (m + 1) * R ^ m)) := by
  induction m with
  | zero => exact ⟨ι₀, inferInstance, x₀, by simp, by simp, hx₀, by simpa [recursive_poly_sequence] using dA,
      by simpa [recursive_poly_sequence, recursive_product_bound] using hA, by simpa using h_bivariate_bounded, by simpa [recursive_product_bound] using hB₀⟩
  | succ m ih =>
    obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_weighted_sum, h_key_result, weighted_sum_with_log_term, hQ⟩ := ih
    obtain ⟨val_D_L, h_k_lt_z⟩ := hz
    have st := hensel_step_correctness (m := m) hB hR hE d_a_param derivative_of_twist_at_zero lifted_point_value h_key_result h_weighted_sum
    have sq := step_degree_and_point_count hB hR d_a_param derivative_of_twist_at_zero hQ weighted_sum_with_log_term
    refine ⟨ι × (κ × κ), inferInstance, fun p => x p.1 * (z p.2.1 * z p.2.2), ?_, ?_,
      ⟨(k, (val_D_L, val_D_L)), by simp [hk, h_k_lt_z]⟩, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, hcard, pow_succ]; ring
    · have hx0 : x ≠ 0 := fun h => by simp [h] at hk
      have norm_nonneg_z : z ≠ 0 := fun h => by simp [h] at h_k_lt_z
      have hw0 : (fun q : κ × κ => z q.1 * z q.2) ≠ 0 := fun h => by
        have := congrFun h (val_D_L, val_D_L); simp [h_k_lt_z] at this
      rw [logHeight_fun_mul_eq hx0 hw0, logHeight_fun_mul_eq norm_nonneg_z norm_nonneg_z, hh]; push_cast; ring
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact st.1
    · simpa [recursive_poly_sequence, recursive_product_bound, show g + m * (s + s) + (s + s) + 1 = g + m * (s + s) + (s + s) + 1 from rfl,
        mul_assoc] using st.2
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact sq.1
    · simpa [recursive_product_bound, mul_assoc] using sq.2
end Iterate
theorem recursive_product_upper_bound (g s : ℕ) (m : ℕ) : recursive_product_bound g s m ≤ (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
  induction m with
  | zero => simp [recursive_product_bound]
  | succ m ih =>
    simp only [recursive_product_bound]
    have hf : (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by
      calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ (3 * (m + 2)) * ((m + 2) * (g + 2 * s + 1)) ^ 5 := by
            gcongr
            · omega
            · nlinarith
        _ = 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by ring
    have hm : (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
      gcongr; omega
    calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * recursive_product_bound g s m
        ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) * (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m :=
          Nat.mul_le_mul hf (ih.trans hm)
      _ = _ := by ring

theorem recursive_product_at_least_one (g s : ℕ) : ∀ m, 1 ≤ recursive_product_bound g s m
  | 0 => le_rfl
  | m + 1 => by
    simp only [recursive_product_bound]; have := recursive_product_at_least_one g s m
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end degree_and_log_height_estimates

open degree_and_log_height_estimates

def degree_growth_coefficient (g c : ℕ) : ℕ := 100 * (g + c + 1) ^ 5

private lemma ht_zero_eq_zero_height_growth_bounds_4 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma ht_const_poly_coeff_le {F : Type} [Field F] [NumberField F] (p : F[X]) {b : ℝ} (h0 : 0 ≤ b)
    (hp : ∀ j, ht (p.coeff j) ≤ b) (i j : ℕ) : ht (((C p).coeff i).coeff j) ≤ b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [coeff_C_zero]; exact hp j
  · rw [coeff_C_of_ne_zero hi]; simpa [ht_zero_eq_zero_height_growth_bounds_4] using h0

private lemma linear_degree_bound (g c m : ℕ) : g + m * ((g + c) + (g + c)) ≤ degree_growth_coefficient g c * (m + 1) := by
  unfold degree_growth_coefficient
  have h : g + c + 1 ≤ (g + c + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  nlinarith [Nat.mul_le_mul_right (m + 1) h]

private lemma combined_real_bound {diophantine_approximation_data_diophantine_homogeneous_fraction H L m c1 c2 matrix_divisibility_implies_subspace_preservation : ℝ} (hS1 : 1 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction) (hH : 0 ≤ H) (l_pos : 0 ≤ L) (hm0 : 0 ≤ m)
    (h1 : c1 ≤ 3 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 + m * (16 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 4)) (h2 : c2 ≤ m * (3 + 6 * L + 15 * diophantine_approximation_data_diophantine_homogeneous_fraction))
    (h3 : matrix_divisibility_implies_subspace_preservation ≤ 2 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 * H + m * (6 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 3 * (1 + H))) :
    c1 + c2 + matrix_divisibility_implies_subspace_preservation ≤ 100 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 * (m + 1) * (1 + H + L) := by
  have p2 : diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have two_pow_le_ack_three : diophantine_approximation_data_diophantine_homogeneous_fraction ^ 3 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have pow_four_le_two_pow : diophantine_approximation_data_diophantine_homogeneous_fraction ^ 4 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p1 : diophantine_approximation_data_diophantine_homogeneous_fraction ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := by simpa using pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 5)
  have p0 : 1 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := one_le_pow₀ hS1
  have q_bracket_bound : m * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 4 ≤ m * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := mul_le_mul_of_nonneg_left pow_four_le_two_pow hm0
  have pm_identity : m * diophantine_approximation_data_diophantine_homogeneous_fraction ≤ m * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := mul_le_mul_of_nonneg_left p1 hm0
  have ev_negation_identity : m * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 3 ≤ m * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := mul_le_mul_of_nonneg_left two_pow_le_ack_three hm0
  have four_arg_typed_product : m * 1 ≤ m * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := mul_le_mul_of_nonneg_left p0 hm0
  have field_extension_rational_function_closure : (m * L) * 1 ≤ (m * L) * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := mul_le_mul_of_nonneg_left p0 (mul_nonneg hm0 l_pos)
  have pointwise_has_witness : diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 * H ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 * H := mul_le_mul_of_nonneg_right p2 hH
  have h_mono_bound : (m * H) * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 3 ≤ (m * H) * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := mul_le_mul_of_nonneg_left two_pow_le_ack_three (mul_nonneg hm0 hH)
  have r1 : 0 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 * L := by positivity
  have r2 : 0 ≤ m * H * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := by positivity
  have real_inequality_convexity : 0 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 * H := by positivity
  have zmod4_eval_ring_hom : 0 ≤ m * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := by positivity
  have etale_lifting_2 : 0 ≤ m * L * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := by positivity
  have invariant_poly_extension : 0 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := by positivity
  linarith

theorem iterated_derivation_height_bound_heights_valuations_kahler {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {D : Derivation F K K} (hD : D t = 1) {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hf : homogeneous_eval_membership_relation F t y g H f)
    (hy : homogeneous_eval_membership_relation F t y c (c * (1 + H)) (D y)) (m : ℕ) :
    homogeneous_eval_membership_relation F t y (degree_growth_coefficient g c * (m + 1)) (degree_growth_coefficient g c * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f) := by
  classical
  obtain ⟨A, B, hB0, dA, d_a_param, h_remaining_5, h_m_bound, hfe⟩ := hf
  obtain ⟨E, R, r_nonneg, lifted_point_value, derivative_of_twist_at_zero, span_eps_eq_span_h, hRh, h_y_decomp⟩ := hy
  set s := g + c with hs
  have bivariate_degree_bound : bounded_bivariate_polynomial (C B) g := degree_bound_const_embed d_a_param
  have h_bivariate_bound : ∀ k, bounded_bivariate_polynomial (![A, C B] k) g := by intro k; fin_cases k <;> simpa
  have h_extra_36 : ∀ k, bounded_bivariate_polynomial (![E, C B, C R] k) s := by
    intro k; fin_cases k
    · exact natDegree_le_of_le lifted_point_value (by omega)
    · exact natDegree_le_of_le bivariate_degree_bound (by omega)
    · exact natDegree_le_of_le (degree_bound_const_embed derivative_of_twist_at_zero) (by omega)
  have hA := coefficients_bounded_from_degree ![A, C B] h_bivariate_bound 0
  have hB₀ := coefficients_bounded_from_degree ![A, C B] h_bivariate_bound 1
  have hE := coefficients_bounded_from_degree ![E, C B, C R] h_extra_36 0
  have hB := coefficients_bounded_from_degree ![E, C B, C R] h_extra_36 1
  have hR := coefficients_bounded_from_degree ![E, C B, C R] h_extra_36 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA hB₀ hE hB hR
  obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_weighted_sum, h_key_result, weighted_sum_with_log_term, hQ⟩ := main_construction_existence_degree_and_log_height_estimates hB hR hE (h_extra_36 1) (h_extra_36 2) (h_extra_36 0) hA dA
    hB₀ bivariate_degree_bound ⟨none, rfl⟩ ⟨none, rfl⟩ m
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set diophantine_approximation_data_diophantine_homogeneous_fraction : ℝ := (s : ℝ) + 1 with map_r_eq_s
  have hS1 : 1 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction := by simp [map_r_eq_s]
  set L := Real.log ((m : ℝ) + 1) with hessian_def
  have l_pos : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : (g : ℝ) + 1 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction := by simp [map_r_eq_s, hs]
  have hc : (c : ℝ) + 1 ≤ diophantine_approximation_data_diophantine_homogeneous_fraction := by simp [map_r_eq_s, hs]
  have hc1 : Real.log (Fintype.card ι) ≤ 3 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 + m * (16 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 4) := by
    rw [hcard]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (0 : ℝ) < 2 * ((g + 1) * (g + 1)) + 1 := by positivity
    have h2 : (0 : ℝ) < (3 * ((s + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) := by positivity
    rw [Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow]
    have e1 := Real.log_le_self h1.le
    have e2 := Real.log_le_self h2.le
    have eval_rename_sum_inr_eq_aeval_map : 2 * (((g : ℝ) + 1) * (g + 1)) + 1 ≤ 3 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 := by nlinarith
    have bounded_rational_projection_from_linear_map : (3 * (((s : ℝ) + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) ≤ 16 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 4 := by
      rw [← map_r_eq_s]; nlinarith [pow_le_pow_left₀ zero_le_one hS1 2]
    nlinarith
  have norm_inv_two_complex_le_one : Real.log (recursive_product_bound g s m) ≤ m * (3 + 6 * L + 15 * diophantine_approximation_data_diophantine_homogeneous_fraction) := by
    have hb := recursive_product_upper_bound g s m
    have hb1 := recursive_product_at_least_one g s m
    have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5 := by positivity
    calc Real.log (recursive_product_bound g s m) ≤ Real.log ((3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5) ^ m) := by
          apply Real.log_le_log (by exact_mod_cast hb1)
          exact_mod_cast hb
      _ = m * (Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1)) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ m * (3 + 6 * L + 15 * diophantine_approximation_data_diophantine_homogeneous_fraction) := by
          have e1 : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans le_rfl
          have e2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (g : ℝ) + 2 * s + 1)
          have eval_rename_sum_inr_eq_aeval_map : (g : ℝ) + 2 * s + 1 ≤ 3 * diophantine_approximation_data_diophantine_homogeneous_fraction := by simp [map_r_eq_s, hs]; nlinarith
          have : Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1) ≤ 3 + 6 * L + 15 * diophantine_approximation_data_diophantine_homogeneous_fraction := by linarith
          exact mul_le_mul_of_nonneg_left this hm0
  have h_condition : ∀ k i j, ht (((![E, C B, C R] k).coeff i).coeff j) ≤ (c + 1) * (1 + H) := by
    intro k i j
    have h_card_mul_le : (c : ℝ) * (1 + H) ≤ (c + 1) * (1 + H) := by nlinarith
    have h_apply_8 : H ≤ (c + 1) * (1 + H) := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have h0 : (0 : ℝ) ≤ (c + 1) * (1 + H) := by positivity
    fin_cases k
    · exact (span_eps_eq_span_h i j).trans h_card_mul_le
    · exact ht_const_poly_coeff_le B h0 (fun j => (h_m_bound j).trans h_apply_8) i j
    · exact ht_const_poly_coeff_le R h0 (fun j => (hRh j).trans h_card_mul_le) i j
  have hx0 : ∀ k i j, ht (((![A, C B] k).coeff i).coeff j) ≤ H := by
    intro k i j
    fin_cases k
    · exact h_remaining_5 i j
    · exact ht_const_poly_coeff_le B hH h_m_bound i j
  have hc3 : Height.logHeight x / finrank ℚ F ≤ 2 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 * H + m * (6 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 3 * (1 + H)) := by
    have a1 := logHeight_polynomial_product_bound ![A, C B] g hx0
    have a2 := logHeight_polynomial_product_bound ![E, C B, C R] s h_condition
    rw [hh, add_div, mul_div_assoc, mul_div_assoc]
    push_cast at a1 a2
    have exponential_size_bound : 2 * ((g : ℝ) + 1) ^ 2 * H ≤ 2 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 * H := by gcongr
    have product_le_exponential : 2 * (3 * ((s : ℝ) + 1) ^ 2 * ((c + 1) * (1 + H))) ≤ 6 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 3 * (1 + H) := by
      rw [← map_r_eq_s]
      have : diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 * ((c + 1) * (1 + H)) ≤ diophantine_approximation_data_diophantine_homogeneous_fraction ^ 2 * (diophantine_approximation_data_diophantine_homogeneous_fraction * (1 + H)) := by gcongr
      nlinarith
    have card_le_two_pow_threshold : 2 * (Height.logHeight (extract_coefficient ![E, C B, C R] s) / finrank ℚ F) ≤ 6 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 3 * (1 + H) := by linarith
    have complex_expression_le_bound := mul_le_mul_of_nonneg_left card_le_two_pow_threshold hm0
    linarith
  have hbound : ∀ u, bounded_integer_combinations x (recursive_product_bound g s m) u →
      ht u ≤ (degree_growth_coefficient g c : ℝ) * ((m : ℝ) + 1) * (1 + H + L) := by
    intro u hu
    refine (height_bound_under_linear_condition (recursive_product_at_least_one g s m) hk hu).trans ?_
    have hP : (degree_growth_coefficient g c : ℝ) = 100 * diophantine_approximation_data_diophantine_homogeneous_fraction ^ 5 := by simp [degree_growth_coefficient, map_r_eq_s, hs]
    rw [hP]
    exact combined_real_bound hS1 hH l_pos hm0 hc1 norm_inv_two_complex_le_one hc3
  refine ⟨recursive_poly_sequence B R E A m, B ^ (m + 1) * R ^ m, mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ r_nonneg), ?_, ?_,
    fun i j => ?_, fun j => ?_, iterated_derivative_formula_degree_and_log_height_estimates hD h_y_decomp hfe m⟩
  · exact natDegree_le_of_le h_weighted_sum (linear_degree_bound g c m)
  · have := weighted_sum_with_log_term.2 0
    rw [coeff_C_zero] at this
    exact this.trans (linear_degree_bound g c m)
  · exact hbound _ (h_key_result i j)
  · have := hQ 0 j
    rw [coeff_C_zero] at this
    exact hbound _ this

end valuation_height_bounds_4.heights_valuations_kahler
