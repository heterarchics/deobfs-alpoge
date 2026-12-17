import Proofs.height_product_formulation
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem sup_shifted_le_sup_all {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem infinite_place_norm_nonneg (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem finite_place_max_nonneg_minkowski_bound_3 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finite_place_sup_norm v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem infinite_place_norm_monotone_cons (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infinite_place_sup_norm_height_and_lattice_definitions w x ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := sup_shifted_le_sup_all (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  simpa only [Fin.cons_succ] using h

theorem finite_place_norm_monotone_cons (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finite_place_sup_norm v x ≤ finite_place_sup_norm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := sup_shifted_le_sup_all (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finite_place_sup_norm
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem infinite_place_height_lower_bound (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  simpa only [Fin.cons_zero, map_one] using h

private theorem finite_place_height_lower_bound (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finite_place_sup_norm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finite_place_sup_norm
  simpa only [Fin.cons_zero, map_one] using h

theorem finite_place_norm_cons_one_has_finite_mul_support {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finite_place_sup_norm v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v boolean_component_weight => boolean_component_weight.2
  refine hfin.subset fun v boolean_component_weight => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply boolean_component_weight
  refine le_antisymm ?_ (finite_place_height_lower_bound v x)
  unfold finite_place_sup_norm
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem product_inequality_cons_one {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x ≤ ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => finite_place_sup_norm v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => finite_place_max_nonneg_minkowski_bound_3 v x) (finite_place_norm_cons_one_has_finite_mul_support x)
      fun v => finite_place_norm_monotone_cons v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => finite_place_height_lower_bound v x

theorem house_nonneg_height_and_lattice_definitions {n : ℕ} (x : Fin n → K) : 0 ≤ height_product_height_and_lattice_definitions x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_place_norm_nonneg w x) _)
    (finprod_nonneg fun v => finite_place_max_nonneg_minkowski_bound_3 v x)

private theorem sum_lower_bound_cons_one {n : ℕ} (x : Fin n → K) : 1 ≤ height_product_height_and_lattice_definitions (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infinite_place_height_lower_bound w x))
    (one_le_finprod fun v => finite_place_height_lower_bound v x)

theorem weight_monotone_under_cons_one {n : ℕ} (x : Fin n → K) : height_product_height_and_lattice_definitions x ≤ height_product_height_and_lattice_definitions (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_place_norm_nonneg w x) _)
      fun w _ => pow_le_pow_left₀ (infinite_place_norm_nonneg w x) (infinite_place_norm_monotone_cons w x) _)
    (product_inequality_cons_one x) (finprod_nonneg fun v => finite_place_max_nonneg_minkowski_bound_3 v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_place_norm_nonneg w _) _)

private theorem normalized_log_height_with_unity_nonneg {n : ℕ} (l : Fin n → K) : 0 ≤ height_with_unity_prepended l :=
  div_nonneg (Real.log_nonneg (sum_lower_bound_cons_one l)) (Nat.cast_nonneg _)

theorem mahler_measure_le_normalized_log_height {n : ℕ} (l : Fin n → K) : degree_weight_finsupp l ≤ height_with_unity_prepended l := by
  unfold height_with_unity_prepended degree_weight_finsupp
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (house_nonneg_height_and_lattice_definitions l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (sum_lower_bound_cons_one l)
  · exact Real.log_le_log h (weight_monotone_under_cons_one l)

theorem main_theorem_instance : some_nonnegativity_property := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => normalized_log_height_with_unity_nonneg (L r), ?_, ?_,
    fun r => (mahler_measure_le_normalized_log_height (L r)).trans (by
      unfold sup_height_over_rows
      exact le_ciSup (Finite.bddAbove_range fun r => height_with_unity_prepended (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
