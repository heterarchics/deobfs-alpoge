module
public import Proofs.polynomial_order_bound_closure

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.Order
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped Nat

variable {K : Type} [Field K] [CharZero K]

theorem integral_element_clears_denominator_order_integral_closure {ι : Type} (w : ι → K) {x : K} (hx : x ∈ adjoin_range_bounded_integral_presentation w) :
    ∃ M : ℕ, 0 < M ∧ (M : K) * x ∈ Subring.closure (Set.range w) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Subring.subset_closure hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have h : (q.den : K) * algebraMap ℚ K q = (q.num : K) := by
      rw [eq_ratCast, Rat.cast_def]
      field_simp
    rw [h]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, h_eval_eq_zero⟩ := hx
    obtain ⟨M', hM', y_is_n_smul_x⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x + y) = (M' : K) * ((M : K) * x) + (M : K) * ((M' : K) * y) := by
      push_cast; ring
    rw [h]
    exact add_mem (mul_mem (natCast_mem _ _) h_eval_eq_zero) (mul_mem (natCast_mem _ _) y_is_n_smul_x)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM, h_eval_eq_zero⟩ := hx
    obtain ⟨M', hM', y_is_n_smul_x⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x * y) = ((M : K) * x) * ((M' : K) * y) := by push_cast; ring
    rw [h]
    exact mul_mem h_eval_eq_zero y_is_n_smul_x

theorem integral_closure_n_le_subring {ι : Type} (w : ι → K) (N : ℕ) {x : K} (hx : x ∈ ring_closure_with_inverse N w) : x ∈ adjoin_range_bounded_integral_presentation w := by
  have h : ring_closure_with_inverse N w ≤ (adjoin_range_bounded_integral_presentation w).toSubring := by
    rw [ring_closure_with_inverse, Subring.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h := (adjoin_range_bounded_integral_presentation w).algebraMap_mem ((N : ℚ)⁻¹)
      simpa using h
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact h hx

variable {G : ℕ → ℕ}

theorem hilbert_nullstellensatz_finitary (hK : module_generation G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : ι → E.K) (v : κ × μ → E.K) (hw : E.good_tuple_structure_truncated_gauge_approximation g w) (boolean_component_weight : E.good_tuple_structure_truncated_gauge_approximation g v) (hκ : Fintype.card κ ≤ g) :
    ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ, (∀ i j, main_estimates_and_descent (G g) (b i j)) ∧
      (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
      ∀ a : κ → E.K, (∀ j, a j ∈ adjoin_range_bounded_integral_presentation w) → (∀ s, ∑ j, a j * v (j, s) = 0) →
        ∃ c : Fin (G g) → E.K, (∀ i, c i ∈ adjoin_range_bounded_integral_presentation w) ∧ ∀ j, a j = ∑ i, c i * aeval w (b i j) := by
  classical
  obtain ⟨b, hb, h_solution_exists, cubic_diophantine_bound_for_helper_fn⟩ := hK E g ι κ μ w v hw boolean_component_weight hκ
  refine ⟨b, hb, h_solution_exists, fun a ha hs => ?_⟩
  choose M omega1_relation hM using fun j => integral_element_clears_denominator_order_integral_closure w (ha j)
  have hP0 : 0 < ∏ j, M j := Finset.prod_pos fun j _ => omega1_relation j
  have valuation_bound_submodule_2 : (G g)! * ∏ j, M j ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero _) hP0.ne'
  have hmem : ∀ j, a j ∈ ring_closure_with_inverse ((G g)! * ∏ j, M j) w := by
    intro j
    obtain ⟨q, hq⟩ : M j ∣ ∏ j, M j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h_m_sq_bound : (M j : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (omega1_relation j).ne'
    have hN : (((G g)! * ∏ j, M j : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr valuation_bound_submodule_2
    have h : a j = (((G g)! * q : ℕ) : E.K) * ((((G g)! * ∏ j, M j : ℕ) : E.K))⁻¹ * ((M j : E.K) * a j) := by
      rw [hq] at hN ⊢
      push_cast at hN ⊢
      have h1 : ((G g)! : E.K) ≠ 0 := left_ne_zero_of_mul hN
      have zero_character_bounded_denominator : (q : E.K) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
      field_simp
    rw [h]
    refine mul_mem (mul_mem (natCast_mem _ _) (Subring.subset_closure (Set.mem_insert _ _)))
      (Subring.closure_mono (Set.subset_insert _ _) (hM j))
  obtain ⟨c, hc⟩ := cubic_diophantine_bound_for_helper_fn _ valuation_bound_submodule_2 (dvd_mul_right _ _) (fun j => ⟨a j, hmem j⟩) hs
  exact ⟨fun i => c i, fun i => integral_closure_n_le_subring w _ (c i).2, hc⟩

end bounded_height_framework.bounded_integral_presentation.Order
