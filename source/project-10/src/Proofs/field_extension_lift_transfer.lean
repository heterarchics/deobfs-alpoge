module
public import Proofs.field_extension_transfer
public import Proofs.wronskian_derivation_exchange

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial

private theorem derivation_chain_rule_field_extension_transfer {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (x : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Pi.single_apply,
      Finset.mul_sum]
    simp [mul_ite, apply_ite (aeval x), add_mul, Finset.sum_add_distrib, mul_assoc]

private theorem lift_succ_le {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b => by
    have := hG.1.2 b
    have : b < (b + 2) ^ (b + 2) := by
      calc b < b + 2 := by omega
        _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    simp only [id]; omega
  have h1 : g + 1 ≤ G g := by
    have := hG.1.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1.1 h1
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num) g
    _ ≤ G' g := hG.2 g

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private theorem derivation_nonzero_implies_nonzero {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℚ K K) {u : Fin s → K} (hu : wronskian_determinant_diophantine_approximation_framework_2_2 D u ≠ 0) (i : Fin s) : u i ≠ 0 :=
  fun h0 => hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

theorem field_lift_preserves_discriminant : derivation_wronskian_growth := by
  intro G G' hG f_is_additive g X τ γ ι _ _ _ y c w hS η η' i₀ log_height_upper_bound_height_bounds_and_monotonicity hη eta_bound heq
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, τ, y, hS.indep⟩
  have hcard := hS.card_le
  have hc : E.good_tuple_structure_truncated_gauge_approximation (g + 1) c := ⟨by change Fintype.card τ ≤ g + 1; omega, by omega,
    fun j => monotone_in_degree_parameter_height_bound_implication_chain (by omega) (hS.size.1 j)⟩
  have hzf : E.good_tuple_structure_truncated_gauge_approximation (g + 1) z := ⟨by change Fintype.card τ ≤ g + 1; omega,
    by simp only [Fintype.card_option, Fintype.card_fin]; omega, fun o => by
      cases o with
      | none => exact monotone_in_degree_parameter_height_bound_implication_chain (by omega) (log_height_upper_bound_height_bounds_and_monotonicity i₀).2
      | some i => exact monotone_in_degree_parameter_height_bound_implication_chain (by omega) (log_height_upper_bound_height_bounds_and_monotonicity i).1⟩
  have not_indep_x : ¬ AlgebraicIndependent (gen c) z := by
    intro hind
    rw [← hS.base] at hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin]
      at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  obtain ⟨P, hPb, hP0, j, hj⟩ := f_is_additive.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc hzf not_indep_x
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, ring_hom_from_pq c z Q = aeval (Sum.elim c z) Q :=
    fun _ => rfl
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have h := derivation_chain_rule_field_extension_transfer (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at h
    have hc0 : ∀ k, X.D a (c k) = 0 := fun k =>
      X.vertical a _ (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, hc0, mul_zero, Finset.sum_const_zero, zero_add] at h
    exact h.symm
  obtain ⟨fiber_product_construction, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := integral_over_ideal.wronskian_dependent_entry_relation X.D η η' i₀ hη eta_bound heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (house_zero_eq_zero_house_function_and_theta_polynomials h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at fiber_product_construction
    exact hnone ((mul_eq_zero.mp fiber_product_construction).resolve_left
      (mul_ne_zero eta_bound (derivation_nonzero_implies_nonzero X.D eta_bound i₀)))
  refine ⟨P, poly_degree_monotone_algebraic_independence_bounding (lift_succ_le hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hP0
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hnone
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hsome
  · rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]; exact fiber_product_construction

end bounded_height_framework.V.algebraic_independence_bounding.Field
