module

public import Proofs.locus_pair_product_construction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem pairing_invariance_under_equiv (t : weighted_family B) (u : weighted_family A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (disjoint_sum_with_coupling s (t.reindex_T φ) (u.reindex_T ψ) fun β α => k (φ β) (ψ α)) = disjoint_sum_with_coupling s t u k :=
  invariant_under_pullback s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl

section mul
variable (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) (b' : κ' → weighted_family B) (a' : ι' → weighted_family B)
  (m' : Matrix κ' ι' ℚ)

private theorem product_exp_formula_fiber_product_tensor_decomposition [Nonempty A] [Nonempty B] : (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (disjoint_sum_with_coupling s (pair_product_construction b b') (pair_product_construction a a')
      fun β α => finset_sum_zf (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [matrix_pairing_eq_up_decomposition, matrix_pairing_eq_up_decomposition, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, mul_mul_mul_comm, exp_log_card_product_splits, ← tensor_product_ex_multiplicative,
    ← pairing_invariance_under_equiv _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _ * (disjoint_sum_with_coupling s (pair_product_construction b b') (pair_product_construction a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, prop_indicator_and_mul]
  exact mul_mul_mul_comm ..

theorem product_expectation_upper_bound [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G ≤
      (onepoint_action s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [product_exp_formula_fiber_product_tensor_decomposition, matrix_pairing_eq_up_decomposition, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up]
  exact mul_le_mul_of_nonneg_left ((preserved_under_loc (pair_product_is_local b b') (pair_product_is_local a a') _).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG)
    (Real.exp_pos _).le

private theorem pairing_kronecker_exp_bound {C : Type} [Fintype C] (t : weighted_family C) (k : C → (ι × ι') × A × B → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (disjoint_sum_with_coupling s t (component_eval_map fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (disjoint_sum_with_coupling s t (pair_product_construction a a') k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((preserved_under_loc (Loc.Le_refl t) (pair_product_loc_family_equiv a a') k).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans
    ((extension_entropy_bound_with_query F s t _ _ _ (pair_product_construction a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((preserved_under_loc (Loc.Le_refl t) (pair_product_self_local a a') k).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (Real.exp_pos _).le))
  rintro (l | l)
  exacts [sum_of_bounded_elements_is_bounded hR ha l, sum_of_bounded_elements_is_bounded hR ha' l]

theorem kronecker_expectation_upper_bound [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (onepoint_action s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [product_exp_formula_fiber_product_tensor_decomposition, matrix_pairing_eq_up_decomposition, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, mul_assoc, mul_add, add_comm, add_div, Real.exp_add, ← mul_assoc (flat_instance_indexed_norm_entropy_fiber.ex ..)]
  refine mul_le_mul_of_nonneg_left ((pairing_kronecker_exp_bound F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [ex_symmetry_negation, ex_symmetry_negation F G s (pair_product_construction b b')]
  exact pairing_kronecker_exp_bound F b b' _ _ hR hb hb' hG
end mul

theorem power_le_product_type_expectation {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → weighted_family A)
    (a : ι → weighted_family A) (m : Matrix κ ι ℚ) : (onepoint_action s b a m).ex F G ^ Fintype.card P ≤
      (onepoint_action s (fun g : P → κ => weighted_family.Sub_prod fun p => b (g p)) (fun f : P → ι => weighted_family.Sub_prod fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ¬∀ _ : P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..
  rw [← card_univ, ← prod_const, matrix_pairing_eq_up_decomposition, matrix_pairing_eq_up_decomposition, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, prod_mul_distrib,
    exp_card_product_factors s G (not_not.1 hA), ← ex_of_product_kernel_factors,
    ← pairing_invariance_under_equiv _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((preserved_under_loc (pi_product_is_local b) (pi_product_is_local a) _).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine congrArg (fun k => (disjoint_sum_with_coupling s (pi_product_construction b P) (pi_product_construction a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, prop_indicator_forall_prod]
  exact prod_mul_distrib

theorem ex_card_power_inequality {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : weighted_family A) (a : ι → weighted_family A) :
    (onepoint_action s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (onepoint_action s (fun _ : Unit => weighted_family.Sub_prod fun _ : P => t) (fun f : P → ι => weighted_family.Sub_prod fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (power_le_product_type_expectation F hG _ a _).trans_eq ?_
  rw [← exponent_submatrix_invariance F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (onepoint_action s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
