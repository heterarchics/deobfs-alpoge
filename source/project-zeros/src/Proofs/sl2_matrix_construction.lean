module
public import Proofs.weighted_representation_filtration
public import Proofs.sl2_filtered_module
public import Proofs.coprime_pair_weighted_sum

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem mat2_mul_apply (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem mat2_inv_formula : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem scalar_diag_left_mul_2x2 (j : Fin 2) :
    ((diag_embed_units t)⁻¹ * g) 0 j = t * g 0 j ∧ ((diag_embed_units t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := mat2_inv_formula (diag_embed_units t)
  rw [mat2_mul_apply, mat2_mul_apply, h₀, h₁, h₂, h₃]
  simp [diag_embed_units]
theorem scalar_diag_right_mul_2x2 (i : Fin 2) :
    (g * (diag_embed_units t)⁻¹) i 0 = t * g i 0 ∧ (g * (diag_embed_units t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := mat2_inv_formula (diag_embed_units t)
  rw [mat2_mul_apply, mat2_mul_apply, h₀, h₁, h₂, h₃]
  simp [diag_embed_units, mul_comm]
end Entries

theorem product_sq_identity : arithmetic_polynomial n Finset.univ (fun v => (b v : OnePoint K)) = prod_linear_factors_filtration_weighted_representation b n * prod_linear_factors_filtration_weighted_representation b n := by
  rw [arithmetic_polynomial, prod_linear_factors_filtration_weighted_representation, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← two_mul]; rfl

theorem divisibility_from_condition {D : ℕ} {x y : K[X]} (h : admissible_pair_condition n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((sl2f_of_one_point (l v))⁻¹ 1 0) * x + C ((sl2f_of_one_point (l v))⁻¹ 1 1) * y := by
  obtain ⟨-, -, h⟩ := h
  have key : (X - C (b v)) ^ (2 * n v) ∣ linear_combination_at_point (l v) x y := by
    rcases h v (Finset.mem_univ v) with h | h
    · rw [h]; exact dvd_zero _
    · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
  obtain ⟨-, -, h₁₀, h₁₁⟩ := mat2_inv_formula (sl2f_of_one_point (l v))
  rw [h₁₀, h₁₁]
  generalize l v = s at key
  induction s using OnePoint.rec with
  | infty =>
    convert key.neg_right using 1
    rw [show sl2f_of_one_point (OnePoint.infty : OnePoint K) 1 0 = 1 from rfl,
      show sl2f_of_one_point (OnePoint.infty : OnePoint K) 0 0 = 0 from rfl]
    simp [linear_combination_at_point]
  | coe w =>
    convert key using 1
    rw [show sl2f_of_one_point (w : OnePoint K) 1 0 = w from rfl, show sl2f_of_one_point (w : OnePoint K) 0 0 = 1 from rfl]
    simp [linear_combination_at_point]
    ring

private theorem ratfunc_membership {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * binomial_poly_def q = binomial_poly_def p) : r ∈ computable_with_exp_bound (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (eval_ne_zero_of_ne_zero fun e => hq (by simp [e])) h]
  exact quotient_in_local_ring p hq

theorem sl2_construction (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, admissible_pair_condition n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = binomial_poly_def (x j) / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n)) (h₁ : ∀ j, g 1 j = binomial_poly_def (y j) / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n)) (v : Fin k) :
    matrix_entries_in_valuation_ring (b v : OnePoint K) ((c_of_sub_eval (sl2f_of_one_point (l v)) * diag_embed_units (unit_from_element_power (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := prod_pow_x_minus_c_factorization n hb v
  have zero_character_bounded_denominator : binomial_poly_def q ≠ 0 := eval_ne_zero_of_ne_zero fun e => hq (by simp [e])
  have hP' : binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) = witt_vector_equality_test (b v) ^ n v * binomial_poly_def q := by rw [hP, map_mul, map_pow, algebraic_map_linear_poly]
  have row : ∀ i j, ((c_of_sub_eval (sl2f_of_one_point (l v)))⁻¹ * g) i j =
      binomial_poly_def (C ((sl2f_of_one_point (l v))⁻¹ i 0) * x j + C ((sl2f_of_one_point (l v))⁻¹ i 1) * y j) /
        binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) := fun i j => by
    rw [mat2_mul_apply, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [matrix_entries_in_valuation_ring, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine ratfunc_membership (C ((sl2f_of_one_point (l v))⁻¹ 0 0) * x j + C ((sl2f_of_one_point (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (scalar_diag_left_mul_2x2 _ _ j).1, row, hP']
    simp only [unit_from_element_power, Units.val_mk0]
    field_simp [ne_zero_filtration_weighted_representation]
  · obtain ⟨r, hr⟩ := divisibility_from_condition (h j) v
    refine ratfunc_membership r hq ?_
    rw [mul_assoc, (scalar_diag_left_mul_2x2 _ _ j).2, row, hP', hr, map_mul, map_pow, algebraic_map_linear_poly]
    simp only [unit_from_element_power, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [ne_zero_filtration_weighted_representation]
    ring

theorem sl2_existence (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : admissible_pair_condition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : admissible_pair_condition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = arithmetic_polynomial n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, perm_preserves_agreement_sets b (fun v => sl2f_of_one_point (l v)) n G g ∧ g 0 0 = binomial_poly_def x / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) ∧ g 1 0 = binomial_poly_def y / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) := by
  have hP := eval_ne_zero_of_ne_zero (prod_linear_factors_ne_zero b n)
  have det_bound_divisibility : binomial_poly_def x * binomial_poly_def y' - binomial_poly_def x' * binomial_poly_def y = binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) * binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) := by
    rw [← map_mul binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n), ← product_sq_identity, ← hd]
    simp only [map_sub, map_mul]
    ring
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![binomial_poly_def x / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n), binomial_poly_def x' / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n);
      binomial_poly_def y / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n), binomial_poly_def y' / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, det_bound_divisibility,
          div_self (mul_ne_zero hP hP)]⟩
  have h₀ : ∀ j, g 0 j = binomial_poly_def (![x, x'] j) / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) := fun j => by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = binomial_poly_def (![y, y'] j) / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) := fun j => by fin_cases j <;> rfl
  have hs : ∀ j, admissible_pair_condition n Finset.univ (fun v => (b v : OnePoint K)) l
      (![∑ v, n v - G, ∑ v, n v + G] j)
      (![x, x'] j) (![y, y'] j) := fun j => by fin_cases j <;> assumption
  have hN := prod_pow_x_minus_c_nat_degree b n
  obtain ⟨hx, hy, -⟩ := h
  obtain ⟨hx', hy', -⟩ := h'
  refine ⟨g, ⟨fun v => ⟨_, sl2_construction hb g hs h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
    fun s hs i j => ?_,
    ⟨g * (diag_embed_units (unit_X_power K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> exact quotient_in_local_ring _ (prod_pow_x_minus_c_nonzero_eval n hs)
  · simp only [matrix_entries_in_valuation_ring, Fin.forall_fin_two, scalar_diag_right_mul_2x2, h₀, h₁, unit_X_power, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact X_pow_times_frac_infty_sufficient _ (prod_linear_factors_ne_zero b n) (by simp; omega)

theorem exists_coprime_reduction {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_, ?_⟩
  · rw [Ne, gcd_eq_zero_iff]; tauto
  rw [mul_comm (x / _), mul_comm (y / _), ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y),
    ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]

theorem factor_out_zeros_in_ball {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : binomial_poly_def f * g 1 0 = binomial_poly_def f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, is_regular_at_point (s : OnePoint K) ((g * (diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β)) i j) := by
  obtain ⟨a, c, hac⟩ := hf
  have a_le_c : binomial_poly_def a * binomial_poly_def f + binomial_poly_def c * binomial_poly_def f' = 1 := by simpa using congrArg binomial_poly_def hac
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = binomial_poly_def a * g 0 0 + binomial_poly_def c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = binomial_poly_def f * ℓ := by linear_combination (-g 0 0) * a_le_c - binomial_poly_def c * h - binomial_poly_def f * hℓ
  have e₁ : g 1 0 = binomial_poly_def f' * ℓ := by linear_combination (-g 1 0) * a_le_c + binomial_poly_def a * h - binomial_poly_def f' * hℓ
  have nonneg_l : ℓ ≠ 0 := fun h0 => by simp [e₀, e₁, h0] at det_bound_divisibility
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ nonneg_l
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (binomial_poly_def a * g 0 1 + binomial_poly_def c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (diag_embed_units (Units.mk0 ℓ nonneg_l) * upper_unipotent_probabilistic_independence_bounds β)) i j = binomial_poly_def (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, mat2_mul_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [diag_embed_units, upper_unipotent_probabilistic_independence_bounds]
    · linear_combination ℓ⁻¹ * e₀ + binomial_poly_def f * hinv
    · linear_combination (-(g 0 0) * (binomial_poly_def a * g 0 1 + binomial_poly_def c * g 1 1)) * hinv - binomial_poly_def c * det_bound_divisibility
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + binomial_poly_def f' * hinv
    · linear_combination (-(g 1 0) * (binomial_poly_def a * g 0 1 + binomial_poly_def c * g 1 1)) * hinv + binomial_poly_def a * det_bound_divisibility
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  refine ⟨Units.mk0 ℓ nonneg_l, β, ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by
    rw [det_fin_two_of]; linear_combination hs⟩, rfl, rfl, fun i j => ?_⟩
  rw [hM]
  refine ⟨mem_subalgebra_at_point_iff.1 (poly_in_local_ring s _), ?_⟩
  rw [RatFunc.eval_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
