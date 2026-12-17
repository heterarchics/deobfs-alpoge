import Proofs.empty_module_15
import Proofs.polynomial_height_bounds_3
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace hilbert_function_degree_bounds.B
open MvPolynomial bounded_polynomial_systems.algebraic_independence_bounding bounded_polynomial_systems.option_elimination_reduction Z Set
open Fintype (card)
variable {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g k : ℕ} {y : τ → L} {w : κ → L}
theorem Z.sum_elim_reindex (h : 3 * g + 5 ≤ k) : aux_bound_exp (3 * g) (k + 2) + k + 1 ≤ k ^ (8 * (3 * g + 2) ^ 3 + 1) := by
  have a : aux_bound_exp (3 * g) (k + 2) ≤ k ^ (8 * (3 * g + 2) ^ 3) :=
    (Nat.pow_le_pow_left (show _ ≤ k ^ 2 by nlinarith) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have b := Nat.le_self_pow (show 8 * (3 * g + 2) ^ 3 ≠ 0 by positivity) k
  rw [pow_succ]
  nlinarith
theorem good_tuple_structure_truncated_gauge_approximation.last_active_index (F : good_tuple_structure_truncated_gauge_approximation g y w) {σ : Type} [Fintype σ] (p : Option σ → MvPolynomial κ ℤ) (c : card (Option σ) ≤ g) (h : 3 * g + 5 ≤ k)
    (b : ∀ i, main_estimates_and_descent k (p i) ∧ constantCoeff (p i) = 0) (f : bounded_valuation_family fun i => aeval w (p i))
    (i : AlgebraicIndependent ℤ fun i => aeval w (p (some i))) :
    ∃ R : MvPolynomial κ ℤ, main_estimates_and_descent (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1))) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  obtain ⟨n, l⟩ := f.last_active_index i
  obtain ⟨P, o, s, e⟩ := F.floor_difference (u := fun i => aeval w (p i)) (fun i => ⟨p i, 1, (b i).1, box_power, by simp, by simp⟩) (by omega) c n
  obtain ⟨W, d, z, a⟩ := l P o e
  have t := sum_elim_reindex h
  generalize k ^ (8 * (3 * g + 2) ^ 3 + 1) = K at t ⊢
  replace s : main_estimates_and_descent K P := mv_poly_approximation_monotone s
  have exponent_bound_approximation_framework : main_estimates_and_descent (3 * (K + 1) ^ Nat.card (Option σ) + K) W := ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans (Nat.le_add_left _ _),
    (kron_id o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩
  refine ⟨aeval p W, mv_poly_approximation_monotone ((interleaved_element_construction _ κ _ k W 0).2.2.2.2.2.2.2.2.2.2.2.1 exponent_bound_approximation_framework p fun i => (b i).1) ?_, (aeval_commute_algHom (aeval w : _ →ₐ[ℤ] L).toRingHom p W).trans z,
    a p fun i => (b i).2⟩
  have := shifted_iterate_le_self 0 K
  have : k ≤ T 0 K := T_lower_bound_via_x 0
  have : Nat.card (Option σ) ≤ T 0 K := T_lower_bound_via_x 0 (by rw [Nat.card_eq_fintype_card]; omega)
  refine T_inequality_via_sum_indices 8 0 ?_
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul | apply Le.pow
theorem good_tuple_structure_truncated_gauge_approximation.combined_construction (F : good_tuple_structure_truncated_gauge_approximation g y w) (n : ℕ) : ∀ (k : ℕ) (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ ℤ), card σ = n → n ≤ g → 3 * g + 5 ≤ k →
    (∀ i, main_estimates_and_descent k (p i) ∧ constantCoeff (p i) = 0) → (bounded_valuation_family fun i => aeval w (p i)) →
    ∃ R : MvPolynomial κ ℤ, main_estimates_and_descent (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1) ^ n)) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  classical
  induction n with
  | zero => exact fun k σ _ p c _ _ _ f => (Fintype.card_eq_zero_iff.1 c).elim (f ⊤ fun _ => ValuationSubring.mem_top _).choose
  | succ n ih =>
    intro k σ _ p c l h b f
    obtain ⟨j, -⟩ := f ⊤ fun _ => ValuationSubring.mem_top _
    have cd : ∀ j : σ, card {i // i ≠ j} = n := fun j => by
      have := Fintype.card_congr (Equiv.optionSubtypeNe j)
      rw [Fintype.card_option] at this
      omega
    have t := sum_elim_reindex h
    by_cases i : AlgebraicIndependent ℤ fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j)
    · obtain ⟨j', i'⟩ := exists_alg_indep_ratio_implies_alg_indep (u := fun i => aeval w (p i)) j i
      obtain ⟨R, r, s⟩ := F.last_active_index (p ∘ Equiv.optionSubtypeNe j') (by rw [Fintype.card_option, cd]; exact l) h (fun _ => b _)
        (fun O q => let ⟨l, m⟩ := f O q; ⟨(Equiv.optionSubtypeNe j').symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using m⟩) i'
      exact ⟨R, mv_poly_approximation_monotone r (shifted_iterate_monotone le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow n.succ_ne_zero _))), s⟩
    · obtain ⟨μ, o, s, e⟩ := F.floor_difference (k := k) (u := fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j))
        (fun i => if z : aeval w (p j) = 0 then ⟨0, 1, index_three, box_power, by simp, by simp [z]⟩ else
        ⟨p i, p j, (b _).1, (b _).1, z, mul_div_cancel₀ _ z⟩) (by omega) (by rw [cd]; omega) i
      obtain ⟨v, m, z⟩ := frame_point_map o
      rw [pow_succ' _ n, pow_mul]
      refine ih _ _ (fun i : {i // i ≠ j} => p i - C (v i) * p j) (cd j) (by omega) (by omega) (fun i => ⟨mv_poly_approximation_monotone (height_of_sub (mv_poly_approximation_monotone (b i).1)
        (height_mul_approximation_height_integral (base_parameter_b (((m i).trans s.1).trans Nat.lt_two_pow_self.le)) (b j).1)) t, by simp [(b _).2]⟩) ?_
      simpa using f.proj j e z

theorem nonconstant_polynomial_vanishing_on_independent_tuple_polynomial_vanishing_height_bounds_3 : nonconstant_polynomial_vanishing_on_independent_tuple_polynomial_vanishing_height_bounds_2 := by
  intro L τ κ _ _ _ _ g y w F f
  have := F.2.1
  obtain ⟨R, b, r⟩ := F.combined_construction _ (3 * g + 5) κ X rfl (by omega) le_rfl (fun i => ⟨mv_poly_approximation_monotone (X_is_unit i), by simp⟩) (by simp only [aeval_X]; exact f)
  refine ⟨R, mv_poly_approximation_monotone b (T_monotone_in_both_args (tower_le_monotone (k := 10) (x := g) ?_)), r⟩
  have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  exact T_inequality_via_sum_indices 10 0 (.pow (.add (.mul .le_of_le_default x) .le_of_le_default) (.pow (.add (.mul .le_of_le_default (.pow (.add (.mul .le_of_le_default x) .le_of_le_default) .le_of_le_default)) .le_of_le_default) (.le_of_le_R (T_lower_bound_via_x 0))))

end hilbert_function_degree_bounds.B
