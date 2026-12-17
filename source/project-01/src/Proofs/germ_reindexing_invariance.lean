module
public import Proofs.valuation_derivation_germs

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.valuation_derivation_germ_bounds
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open Fintype (card)

private theorem germ_rank2_implies_rank0 {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) : 𝒢.valuation_compatibility_state_machine_expansion a X L 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have log_height_upper_bound_height_bounds_and_monotonicity : size (L + threshold_power a 0) ≤ size (L + threshold_power a 2) :=
    recurrence_cost_and_monotonicity.size_monotone_inductive_step_arithmetic (Nat.add_le_add_left (recurrence_cost_and_monotonicity.function_monotone_in_k a (by norm_num)) L)
  exact ⟨hd.trans log_height_upper_bound_height_bounds_and_monotonicity, hn.trans (Nat.pow_le_pow_right (by omega) log_height_upper_bound_height_bounds_and_monotonicity)⟩

open MvPolynomial in
private theorem mv_polynomial_l1_norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (P + Q) ≤ height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs P + height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs Q := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ)), R.support ⊆ S →
      height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs R = ∑ m ∈ S, (R.coeff m).natAbs := fun R S hS =>
    Finset.sum_subset hS fun m _ hm => by rw [mem_support_iff, not_not] at hm; rw [hm, Int.natAbs_zero]
  rw [key _ _ (support_add (p := P) (q := Q)), key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

open MvPolynomial in
private theorem triple_variable_degree_bound {κ : Type} [Fintype κ] {X L : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ L) (hκ : card κ ≤ 2 ^ L) :
    height_bound_implications.algebraic_height_bounds_3.choice_admissibility X (size L) (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
      MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) := by
  classical
  have h4 : 4 ≤ size L := recurrence_cost_and_monotonicity.size_monotone_inductive_step_arithmetic hL
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp only [totalDegree_X]
    omega
  · have log_height_bound_2 : ∀ i : κ, height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
        MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ 1 := by
      intro i
      simp only [MvPolynomial.X, monomial_mul_monomial, mul_one]
      unfold height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs
      rw [support_monomial]
      split_ifs <;> simp [coeff_monomial]
    have hsum : ∀ s : Finset κ, height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
        exact (mv_polynomial_l1_norm_add_le _ _).trans (by have := log_height_bound_2 j; omega)
    have h_decomposition_2 : L ≤ size L := by
      unfold size
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
    calc height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs _ ≤ (Finset.univ : Finset κ).card := hsum _
      _ = card κ := Finset.card_univ
      _ ≤ 2 ^ L := hκ
      _ ≤ X ^ L := Nat.pow_le_pow_left hX L
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) h_decomposition_2

theorem wronskian_height_bound_single (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {a X L : ℕ} {κ : Type}
    [Fintype κ] (t g : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (hκ : 3 * card κ ≤ 2 ^ a)
    (ht : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (t i)) (hg : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (g i)) (hd : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (d (𝒢.T i))) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (log_deriv_pairing t g d) := by
  classical
  obtain ⟨hsa, h_a_le_l, hX, -⟩ := id hR
  have h_closed_bound := hr_applied F 𝒢 a X L
  have hc1 : 1 ≤ threshold_power a 2 := recurrence_cost_and_monotonicity.opaque_fn_positive a 2
  set L₁ := L + threshold_power a 2 with hL₁
  let y : κ ⊕ κ ⊕ κ → 𝒢.K := Sum.elim g (Sum.elim (fun i => d (t i)) fun i => (t i)⁻¹)
  have hy : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ (y l) := by
    rintro (i | i | i)
    · exact recurrence_cost_and_monotonicity.germ_monotone_in_L (by omega) le_rfl (by omega) (hg i)
    · exact h_closed_bound.2.2.2.2.2.1 (t i) d hR (ht i) hd
    ·
      exact recurrence_cost_and_monotonicity.germ_monotone_in_L (by omega) le_rfl (by omega) (h_closed_bound.2.2.2.2.1 (t i) (germ_rank2_implies_rank0 hR) (ht i)).2
  have hcard : card (κ ⊕ κ ⊕ κ) ≤ 2 ^ a := by simp only [Fintype.card_sum]; omega
  have h_abs_bound_3 : card κ ≤ 2 ^ L₁ := (by omega : card κ ≤ 2 ^ a).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP := (hr_applied F 𝒢 a X L₁).2.2.2.1 (κ ⊕ κ ⊕ κ) y _ hsa (by omega) hX hcard hy
    (triple_variable_degree_bound hX (by omega) h_abs_bound_3)
  have heq : MvPolynomial.aeval y (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) = log_deriv_pairing t g d := by
    simp [log_deriv_pairing, y, div_eq_mul_inv, mul_assoc]
  rw [heq] at hP
  have height_bound_3 : threshold_power a 2 + threshold_power a 1 ≤ threshold_power a 3 := recurrence_cost_and_monotonicity.sum_pow_le_max_succ a 2 1
  exact recurrence_cost_and_monotonicity.germ_monotone_in_L (by omega) le_rfl (by omega) hP

theorem submatrix_as_selection_matrix_product {m m' n : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℚ) (σ : m' → m) :
    M.submatrix σ id = (Matrix.of fun y i => if i = σ y then (1 : ℚ) else 0) * M := by
  ext y l
  simp [Matrix.mul_apply]

theorem reindexing_invariance_valuation_derivation_germ_bounds (bound_result_2 : submatrix_bound_and_trivial_cases) {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] (e : ι' ≃ ι)
    {x : ι → ℚ} {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : witt_vector_bound x V U G) :
    witt_vector_bound (x ∘ e) (V.submatrix id e) (U.submatrix id e) G := by
  classical
  have hx : (x ∘ e) ∘ e.symm = x := by funext l; simp
  refine bound_result_2.1 ι ι' κ κ β β (x ∘ e) e.symm V U (V.submatrix id e) (U.submatrix id e) 1 0 1 (Equiv.refl β) G G
    le_rfl ?_ ?_ (by simp) (by rw [hx]; exact h)
  · ext k l; simp
  · ext k l; simp

theorem germ_condition_reindexing_invariance {𝒢 : Germ ℚ} {a X L : ℕ} {J : ℝ} {ι ι' β : Type} [Fintype ι] [Fintype ι'] [Fintype β]
    [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (e : ι' ≃ ι) (h : 𝒢.germ_base_hypothesis a X L J f v u) : 𝒢.germ_base_hypothesis a X L J (f ∘ e) v u := by
  obtain ⟨⟨⟨hcard, hreg⟩, hsum⟩, hind, hB, hinv⟩ := h
  refine ⟨⟨⟨(Fintype.card_congr e).le.trans hcard, fun l => hreg (e l)⟩, ?_⟩, ?_, hB, hinv⟩
  · rw [show (∑ l : ι', Height.logHeight₁ (𝒢.z.val ((f ∘ e) l))) = ∑ l : ι, Height.logHeight₁ (𝒢.z.val (f l)) from
      Equiv.sum_comp e fun l => Height.logHeight₁ (𝒢.z.val (f l))]
    exact hsum
  · have existence_of_differentiable_determinant_function : LinearMap.ker (LinearMap.funLeft ℚ ℚ e) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℚ ℚ e e.surjective)
    exact hind.map' (LinearMap.funLeft ℚ ℚ e) existence_of_differentiable_determinant_function

end bounded_height_framework_2.V.height_bound_roth_theorem.valuation_derivation_germ_bounds
