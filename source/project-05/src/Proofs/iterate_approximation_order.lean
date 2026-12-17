module
public import Proofs.derivation_jacobian_determinant
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.relation_1_preserves_property
open bounded_height_framework.distance_completeness bounded_height_framework.V.algebraic_independence_bounding

private theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((le_self_pow (by omega) (by omega)).trans (hG.2 b))

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (monotone_growth_bound hG) h b

private theorem vanishing_order_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem derivation_expansion_dual_basis {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    {shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0)
    (D : Derivation ℚ K K) (x : K) : D x = ∑ j, shift_deriv j x * D (τ j) := by
  conv_lhs => rw [derivation_expansion_in_dual_basis_derivation_determinant_approximation_2 homogeneous_poly_deriv_at_zero D]
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem approximation_of_dual_basis_derivations {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {K : Type} [Field K]
    [CharZero K] {n g : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ g)
    {shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0)
    {y : Fin n → K} (hy : ∀ i, bounded_dependence_with_constant g τ (y i)) (d : Fin n → Derivation ℚ K K)
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l j : Fin n) :
    bounded_dependence_with_constant (G^[6] g) τ (d l (τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | quadratic_form_real_part_nonnegativity
  · exact l.elim0
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := Fin n, y := τ, indep := hτ }
  have wronskian_valuation_bounds_2 : ∀ b, b ≤ G b := monotone_growth_bound hG
  have hng : ∀ i, n ≤ G^[i] g := fun i => hn.trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le i) g)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → bounded_dependence_with_constant (G g) τ (m : K) := fun m hm =>
    (hL.1 E g _ _ (hy ⟨0, quadratic_form_real_part_nonnegativity⟩) (hy ⟨0, quadratic_form_real_part_nonnegativity⟩)).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  have h0 : bounded_dependence_with_constant (G g) τ (0 : K) := by simpa using hconst 0 (by norm_num)
  have h1 : bounded_dependence_with_constant (G g) τ (1 : K) := by simpa using hconst 1 (by norm_num)
  have h_p_divides : ∀ i k, bounded_dependence_with_constant (G (G g)) τ (shift_deriv k (y i)) := by
    intro i k
    have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G g) (fun a => shift_deriv k (E.y a)) := by
      refine ⟨?_, ?_, fun a => ?_⟩
      · change Fintype.card (Fin n) ≤ G g
        rw [Fintype.card_fin]; exact hng 1
      · rw [Fintype.card_fin]; exact hng 1
      · change bounded_dependence_with_constant (G g) τ (shift_deriv k (τ a))
        rw [homogeneous_poly_deriv_at_zero a k]
        split_ifs
        exacts [h1, h0]
    exact hL.2.2.2.2.2.2.2.1 E (G g) (shift_deriv k) (y i) weighted_monomial_function (vanishing_order_monotone (wronskian_valuation_bounds_2 g) (hy i))
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => shift_deriv k (y i)
  have hMN : M * Matrix.of (fun k l => d l (τ k)) = 1 := by
    ext i l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd i l', derivation_expansion_dual_basis homogeneous_poly_deriv_at_zero (d l') (y i)]
    rfl
  have complex_sign_to_zmod2 : d l (τ j) = (M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det := by
    have h := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) j) l
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  have det_bound_divisibility : bounded_dependence_with_constant (G (G (G g))) τ M.det :=
    (hL.2.1 E (G (G g)) (Fin n)).2 M (by rw [Fintype.card_fin]; exact hng 2) fun i k => h_p_divides i k
  have h_update_col : bounded_dependence_with_constant (G (G (G g))) τ (M.updateRow l (Pi.single j 1)).det := by
    refine (hL.2.1 E (G (G g)) (Fin n)).2 _ (by rw [Fintype.card_fin]; exact hng 2) fun i k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [vanishing_order_monotone (wronskian_valuation_bounds_2 _) h1, vanishing_order_monotone (wronskian_valuation_bounds_2 _) h0]
    · exact h_p_divides i k
  have hinv : bounded_dependence_with_constant (G (G (G (G g)))) τ (M.det)⁻¹ := (hL.1 E _ _ _ det_bound_divisibility det_bound_divisibility).2.2.2.1
  have H_product_rule :
      bounded_dependence_with_constant (G (G (G (G (G g))))) τ ((M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det) :=
    (hL.1 E _ _ _ hinv (vanishing_order_monotone (wronskian_valuation_bounds_2 _) h_update_col)).2.1
  rw [complex_sign_to_zmod2]
  exact vanishing_order_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 5 ≤ 6) g) H_product_rule

end bounded_height_framework.distance_completeness.relation_1_preserves_property
