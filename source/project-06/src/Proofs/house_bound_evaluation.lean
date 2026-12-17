import Proofs.binomial_poly_construction
import Proofs.house_sum_coefficient_bound

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
open NumberField Polynomial height_bound_transcendence

variable {K : Type} [Field K] [NumberField K]

theorem house_of_double_conjugate (r : 𝓞 K) : total_house (C (C r)) = house (r : K) := by
  rw [house_of_constant_poly]
  by_cases h : r = 0
  · subst h
    simp [house]
  · rw [support_C h, Finset.sum_singleton, coeff_C_zero]

theorem house_of_X_le_one : total_house (X : (𝓞 K)[X][X]) ≤ 1 := by
  have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
  rw [total_house, support_X, Finset.sum_singleton, coeff_X_one, ← C_1, support_C one_ne_zero, Finset.sum_singleton,
    coeff_C_zero]
  simp [h1]

theorem house_of_C_X_le_one : total_house (C X : (𝓞 K)[X][X]) ≤ 1 := by
  rw [house_of_constant_poly]
  simp [house]

theorem house_sum_finset_le {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    total_house (∑ i ∈ s, F i) ≤ ∑ i ∈ s, total_house (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [total_house]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (iterated_house_add_le _ _).trans (by linarith)

theorem house_pow_bound {P : (𝓞 K)[X][X]} {B : ℝ} (hB : 1 ≤ B) (h : total_house P ≤ B) (n : ℕ) :
    total_house (P ^ n) ≤ B ^ n :=
  (norm_le_pow_of_pow P n).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hB h) n)

theorem house_coe_eq_self (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

theorem mv_polynomial_support_card_bound_diophantine_approximation_core {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ deg_lex_monomial_order ∈ G.support, deg_lex_monomial_order 0 ≤ δ ∧ deg_lex_monomial_order 1 ≤ δ := by
    intro deg_lex_monomial_order hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun deg_lex_monomial_order ↦ (deg_lex_monomial_order 0, deg_lex_monomial_order 1)) ?_ ?_
        · intro deg_lex_monomial_order hmo
          have := hle deg_lex_monomial_order hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem house_eval_bound (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ N κ : ℕ} (hN : 1 ≤ N) (h_power_bound : N ≤ δ)
    (hG : G₀.totalDegree ≤ N) (hκ : κ ≤ N) {E : ℝ} (fourier_parity : 1 ≤ E) (hE : ∀ d, house ((G₀.coeff d : 𝓞 K) : K) ≤ E) :
    house (((homogeneous_part G₀ N).eval (κ : 𝓞 K) : 𝓞 K) : K) ≤ 2 * E * ((δ : ℝ) + 1) ^ (δ + 2) ∧
      total_house (shear_map G₀ N ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) κ) ≤ (2 * E * ((δ : ℝ) + 1) ^ (δ + 2)) ^ (2 * δ + 2) := by
  set D : ℝ := (δ : ℝ) + 1 with hd_def
  set a : 𝓞 K := (homogeneous_part G₀ N).eval (κ : 𝓞 K) with ha
  set B : ℝ := 2 * E * D ^ (δ + 2) with hB
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hN.trans h_power_bound
  have hD1 : 1 ≤ D := by rw [hd_def]; linarith
  have h_kappa_le_d : (κ : ℝ) ≤ D := by
    rw [hd_def]
    have : (κ : ℝ) ≤ δ := by exact_mod_cast hκ.trans h_power_bound
    linarith
  have h_dist_bound_4 : (δ : ℝ) ≤ D := by rw [hd_def]; linarith
  have hS : (G₀.support.card : ℝ) ≤ D ^ 2 := by
    rw [hd_def]; exact_mod_cast mv_polynomial_support_card_bound_diophantine_approximation_core G₀ (hG.trans h_power_bound)
  have h_prime_2 : ∀ n, 1 ≤ D ^ n := fun n ↦ one_le_pow₀ hD1
  have h_one_le_pow_5 : 1 ≤ E * D ^ (δ + 2) := by nlinarith [h_prime_2 (δ + 2)]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have etale_lifting_3 : 2 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have h_intro_var2 : D ≤ B := by
    have h := pow_le_pow_right₀ hD1 (show 1 ≤ δ + 2 by omega)
    rw [pow_one] at h
    rw [hB]; nlinarith
  have haK : ((a : 𝓞 K) : K) = ∑ d ∈ G₀.support,
      (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0) := by
    rw [ha, homogeneous_part, eval_finset_sum]
    change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_factor_nonzero : house ((a : 𝓞 K) : K) ≤ E * D ^ (δ + 2) := by
    rw [haK]
    refine (house_sum_le_sum_house _ _).trans ?_
    have log_height_bound_2 : ∀ d ∈ G₀.support, house (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0)
        ≤ E * D ^ δ := fun d hd ↦ by
      have hs := support_degree_bound_fin2 hG hd
      split_ifs
      · refine (house_mul_le _ _).trans ?_
        refine mul_le_mul (hE d) ((house_pow_le _ _).trans ?_) (house_nonneg _) (by linarith)
        have hk : house (κ : K) = κ := by simpa using house_coe_eq_self (K := K) κ
        rw [hk]
        calc (κ : ℝ) ^ d 0 ≤ D ^ d 0 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_kappa_le_d _
          _ ≤ D ^ δ := pow_le_pow_right₀ hD1 (by omega)
      · simp only [house, map_zero, norm_zero]
        positivity
    calc _ ≤ ∑ d ∈ G₀.support, E * D ^ δ := Finset.sum_le_sum log_height_bound_2
      _ = G₀.support.card * (E * D ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D ^ δ) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = E * D ^ (δ + 2) := by ring
  refine ⟨h_factor_nonzero.trans (by rw [hB]; linarith), ?_⟩
  have hc : ∀ d, total_house (C (C (G₀.coeff d))) ≤ E := fun d ↦ by rw [house_of_double_conjugate]; exact hE d
  have hA : total_house (C (C a)) ≤ E * D ^ (δ + 2) := by rw [house_of_double_conjugate]; exact h_factor_nonzero
  have hκs : total_house (C (C (κ : 𝓞 K))) ≤ D := by rw [house_of_double_conjugate, house_coe_eq_self]; exact h_kappa_le_d
  have h_house_bound_12 : ∀ r : 𝓞 K, total_house (C (C r * X)) ≤ total_house (C (C r)) := fun r ↦ by
    rw [map_mul]
    refine (house_norm_mul_le_root_height_bounds_3 _ _).trans ?_
    nlinarith [house_of_C_X_le_one (K := K), iterated_house_nonneg (C (C r))]
  have h_total_house_bound : total_house (C (C (κ : 𝓞 K)) * X) ≤ D := by
    refine (house_norm_mul_le_root_height_bounds_3 _ _).trans ?_
    nlinarith [house_of_X_le_one (K := K), iterated_house_nonneg (C (C (κ : 𝓞 K)))]
  have h_linear_map_3 : total_house (linear_2 a κ) ≤ B := by
    rw [linear_2]
    refine (iterated_house_add_le _ _).trans ?_
    have h1 := (h_house_bound_12 a).trans hA
    have h2 : D ≤ E * D ^ (δ + 2) := by nlinarith [pow_le_pow_right₀ hD1 (by omega : 1 ≤ δ + 2), pow_one D]
    rw [hB]; linarith
  have hX1 : ∀ n, total_house ((X : (𝓞 K)[X][X]) ^ n) ≤ 1 := fun n ↦ by
    simpa using house_pow_bound le_rfl house_of_X_le_one n
  have htail : ∀ p, total_house (tail_sum_nnreal a κ p) ≤ p * B ^ (p - 1) := fun p ↦ by
    refine (house_sum_finset_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range p, B ^ (p - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_range] at hi
            refine (house_norm_mul_le_root_height_bounds_3 _ _).trans ?_
            calc _ ≤ B ^ i * B ^ (p - 1 - i) := mul_le_mul (house_pow_bound hB1 h_linear_map_3 i)
                    (house_pow_bound hB1 (h_total_house_bound.trans h_intro_var2) _) (iterated_house_nonneg _)
                    (by positivity)
              _ = B ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      _ = p * B ^ (p - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have log_height_bound_2 : ∀ d ∈ G₀.support, total_house (term G₀ N a κ d) ≤ E * δ * B ^ (2 * δ) := fun d hd ↦ by
    have hs := support_degree_bound_fin2 hG hd
    unfold term
    split_ifs with h
    · rw [map_mul, map_pow, map_mul, map_pow]
      refine (house_norm_mul_le_root_height_bounds_3 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (iterated_house_nonneg _)).trans ?_
      rw [mul_one]
      refine (house_norm_mul_le_root_height_bounds_3 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (house_norm_mul_le_root_height_bounds_3 _ _) (iterated_house_nonneg _)).trans ?_
      have h1 := house_pow_bound hB1 (hA.trans (by rw [hB]; linarith)) (N - 1 - (d 0 + d 1))
      have h2 := house_pow_bound hB1 h_linear_map_3 (d 0)
      have h4 : 0 ≤ B ^ (2 * δ) := pow_nonneg hB0 _
      calc total_house (C (C (G₀.coeff d))) * total_house (C (C a) ^ (N - 1 - (d 0 + d 1))) *
            total_house (linear_2 a κ ^ d 0) ≤ E * B ^ (N - 1 - (d 0 + d 1)) * B ^ d 0 :=
            mul_le_mul (mul_le_mul (hc d) h1 (iterated_house_nonneg _) (by linarith)) h2 (iterated_house_nonneg _)
              (mul_nonneg (by linarith) (pow_nonneg hB0 _))
        _ = E * B ^ (N - 1 - (d 0 + d 1) + d 0) := by rw [pow_add]; ring
        _ ≤ E * B ^ (2 * δ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith)
        _ = E * 1 * B ^ (2 * δ) := by ring
        _ ≤ E * δ * B ^ (2 * δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by linarith)) h4
    · refine (house_norm_mul_le_root_height_bounds_3 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (iterated_house_nonneg _)).trans ?_
      rw [mul_one]
      refine (house_norm_mul_le_root_height_bounds_3 _ _).trans ?_
      have moller_character_formula : (d 0 : ℝ) ≤ δ := by exact_mod_cast (show d 0 ≤ δ by omega)
      calc total_house (C (C (G₀.coeff d) * X)) * total_house (tail_sum_nnreal a κ (d 0)) ≤ E * (δ * B ^ (2 * δ)) := by
            refine mul_le_mul ((h_house_bound_12 _).trans (hc d)) ((htail _).trans ?_) (iterated_house_nonneg _) (by linarith)
            exact mul_le_mul moller_character_formula (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hB0 _) (by linarith)
        _ = E * δ * B ^ (2 * δ) := by ring
  have hsum : total_house (∑ d ∈ G₀.support, term G₀ N a κ d) ≤ B ^ (2 * δ + 1) := by
    refine (house_sum_finset_le _ _).trans ?_
    calc _ ≤ ∑ d ∈ G₀.support, E * δ * B ^ (2 * δ) := Finset.sum_le_sum log_height_bound_2
      _ = G₀.support.card * (E * δ * B ^ (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D * B ^ (2 * δ)) := mul_le_mul hS (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_dist_bound_4 (by linarith)) (pow_nonneg hB0 _)) (mul_nonneg (mul_nonneg (by linarith)
            (by linarith)) (pow_nonneg hB0 _)) (pow_nonneg (by linarith) _)
      _ = (E * D ^ 3) * B ^ (2 * δ) := by ring
      _ ≤ B * B ^ (2 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have h3 : D ^ 3 ≤ D ^ (δ + 2) := pow_le_pow_right₀ hD1 (by omega)
          have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ E)
          rw [hB]; nlinarith [h_one_le_pow_5]
      _ = B ^ (2 * δ + 1) := by ring
  rw [shear_map]
  refine (iterated_house_add_le _ _).trans ?_
  have h1 := hX1 N
  have h2 : 1 ≤ B ^ (2 * δ + 1) := one_le_pow₀ hB1
  calc _ ≤ B ^ (2 * δ + 1) + B ^ (2 * δ + 1) := by linarith
    _ = 2 * B ^ (2 * δ + 1) := by ring
    _ ≤ B * B ^ (2 * δ + 1) := mul_le_mul_of_nonneg_right etale_lifting_3 (pow_nonneg hB0 _)
    _ = B ^ (2 * δ + 2) := by ring

end bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
