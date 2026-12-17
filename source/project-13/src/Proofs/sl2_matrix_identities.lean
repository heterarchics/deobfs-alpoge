module

public import Proofs.weighted_representation_data
public import Proofs.graded_ring_sl2_structure
public import Proofs.coprime_polynomial_invariants

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem matrix_mul_2x2_entry (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem inverse_2x2_formula : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem scalar_diag_left_mul_2x2 (j : Fin 2) :
    ((diagonal_unit t)⁻¹ * g) 0 j = t * g 0 j ∧ ((diagonal_unit t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inverse_2x2_formula (diagonal_unit t)
  rw [matrix_mul_2x2_entry, matrix_mul_2x2_entry, h₀, h₁, h₂, h₃]
  simp [diagonal_unit]
theorem scalar_diag_right_mul_2x2 (i : Fin 2) :
    (g * (diagonal_unit t)⁻¹) i 0 = t * g i 0 ∧ (g * (diagonal_unit t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inverse_2x2_formula (diagonal_unit t)
  rw [matrix_mul_2x2_entry, matrix_mul_2x2_entry, h₀, h₁, h₂, h₃]
  simp [diagonal_unit, mul_comm]
end Entries

theorem product_equals_square : product_of_local_factors_probabilistic_independence_bounds n Finset.univ (fun v => (b v : OnePoint K)) = prod_linear_factors_filtration_weighted_representation b n * prod_linear_factors_filtration_weighted_representation b n := by
  rw [product_of_local_factors_probabilistic_independence_bounds, prod_linear_factors_filtration_weighted_representation, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem divisibility_by_linear_factor_power {D : ℕ} {x y : K[X]} (h : bounded_with_local_conditions n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((one_point_to_sl2 (l v))⁻¹ 1 0) * x + C ((one_point_to_sl2 (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ linear_combination_at_point (l v) x y := by
    rcases eq_or_ne (linear_combination_at_point (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(inverse_2x2_formula _).2.2.1, (inverse_2x2_formula _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [linear_combination_at_point] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [linear_combination_at_point, sub_eq_neg_add]

theorem special_linear_group_valuation_condition (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, bounded_with_local_conditions n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = binomial_poly_def (x j) / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n)) (h₁ : ∀ j, g 1 j = binomial_poly_def (y j) / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n)) (v : Fin k) :
    matrix_entries_in_valuation_ring (b v : OnePoint K) ((card_le_pow_self (one_point_to_sl2 (l v)) * diagonal_unit (unit_from_element_power (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := prod_linear_factors_factor_at_root n hb v
  have hu := pow_ne_zero (n v) (ne_zero_filtration_weighted_representation (b v))
  have hq₀ : binomial_poly_def q ≠ 0 := eval_ne_zero_of_ne_zero (by rintro rfl; simp at hq)
  have row (i j) : ((card_le_pow_self (one_point_to_sl2 (l v)))⁻¹ * g) i j =
      binomial_poly_def (C ((one_point_to_sl2 (l v))⁻¹ i 0) * x j + C ((one_point_to_sl2 (l v))⁻¹ i 1) * y j) / (teichm_ller_lift (b v) ^ n v * binomial_poly_def q) := by
    rw [← map_inv, matrix_mul_2x2_entry, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, eval_X_sub_C, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(scalar_diag_left_mul_2x2 _ _ j).1, row, unit_from_element_power, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact eval_div_eval_mem_subalgebra_at_point _ hq
  · obtain ⟨p, hp⟩ := divisibility_by_linear_factor_power (h j) v
    rw [(scalar_diag_left_mul_2x2 _ _ j).2, row, hp, unit_from_element_power, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, eval_X_sub_C]
    convert eval_div_eval_mem_subalgebra_at_point p hq using 1
    field_simp
    ring

theorem existence_of_sl2_matrix_from_coprime_pair (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : bounded_with_local_conditions n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : bounded_with_local_conditions n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = product_of_local_factors_probabilistic_independence_bounds n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, perm_preserves_agreement_sets b (fun v => one_point_to_sl2 (l v)) n G g ∧ g 0 0 = binomial_poly_def x / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) ∧ g 1 0 = binomial_poly_def y / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n) := by
  have hQ := eval_ne_zero_of_ne_zero (prod_linear_factors_ne_zero b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![binomial_poly_def x / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n), binomial_poly_def x' / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n); binomial_poly_def y / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n), binomial_poly_def y' / binomial_poly_def (prod_linear_factors_filtration_weighted_representation b n)], by
      have := congrArg binomial_poly_def hd
      rw [product_equals_square, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, special_linear_group_valuation_condition (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (diagonal_unit (unit_X_power K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact eval_div_eval_mem_subalgebra_at_point _ (prod_linear_factors_eval_nonzero n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := vanish_at_infty_of_degree_bound (G : ℤ) (p := p) (prod_linear_factors_ne_zero b n)
      (by rw [prod_linear_factors_nat_degree]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := vanish_at_infty_of_degree_bound (-G : ℤ) (p := p) (prod_linear_factors_ne_zero b n)
      (by rw [prod_linear_factors_nat_degree]; omega)
    have hX : ((unit_X_power K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [unit_X_power]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (scalar_diag_right_mul_2x2 g _ 0).1 ▸ up h.1
    · rw [(scalar_diag_right_mul_2x2 g _ 0).2, hX]; exact down h'.1
    · exact (scalar_diag_right_mul_2x2 g _ 1).1 ▸ up h.2.1
    · rw [(scalar_diag_right_mul_2x2 g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem exists_B_matching_F {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem evaluation_of_sl2_at_point {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : binomial_poly_def f * g 1 0 = binomial_poly_def f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, regular_at_point (s : OnePoint K) ((g * (diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := sl2_upper_triangular_decomposition_probabilistic_independence_bounds_2 (g⁻¹ * SpecialLinearGroup.map binomial_poly_def κ) <| by
    rw [matrix_mul_2x2_entry, (inverse_2x2_formula g).2.2.1, (inverse_2x2_formula g).2.2.2]
    change _ * binomial_poly_def f + _ * binomial_poly_def f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨eval_C_mem_subalgebra_at_point s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
