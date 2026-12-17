module

public import Proofs.locality_component_data

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem tensor_eval_equiv_invariance (t : weighted_family B) (u : weighted_family A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (opaque_ext_implies_bound s (t.preimage_2 φ) (u.preimage_2 ψ) fun β α => k (φ β) (ψ α)) = opaque_ext_implies_bound s t u k := by
  refine pair_reindex_invariant s t u φ ψ fun f => ?_
  exact Fintype.sum_equiv φ _ _ fun β => Fintype.sum_equiv ψ _ _ fun α => rfl

section mul
variable (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) (b' : κ' → weighted_family B) (a' : ι' → weighted_family B)
  (m' : Matrix κ' ι' ℚ)

private theorem tensor_ex_product_expansion [Nonempty A] [Nonempty B] :
    (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (opaque_ext_implies_bound s (pair_product_construction b b') (pair_product_construction a a')
      fun β α => Z_F_family (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [matrix_transform_evaluation, matrix_transform_evaluation, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, mul_mul_mul_comm, exp_card_product_factorization,
    ← ex_product_multiplicativity, ← tensor_eval_equiv_invariance _ _ (Equiv.prodProdProdComm κ κ' A B)
      (Equiv.prodProdProdComm ι ι' A B)]
  congr 1
  refine congrArg (fun k => (opaque_ext_implies_bound s (pair_product_construction b b') (pair_product_construction a a') k).ex F G) ?_
  ext β α
  rw [Prod.ext_iff, indicator_conjunction_multiplicative]
  exact mul_mul_mul_comm ..

theorem tensor_ex_kronecker_lower_bound [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G ≤
      (onepoint_action s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [tensor_ex_product_expansion, matrix_transform_evaluation, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant]
  exact mul_le_mul_of_nonneg_left
    ((pair_loc_respects_loc (pairwise_mul_is_loc b b') (pairwise_mul_is_loc a a') _).g_S_bound.ex_plus_one_le_2n_plus_51 F hG) (Real.exp_nonneg _)

private theorem tensor_ex_mul_upper_bound {C : Type} [Fintype C] (t : weighted_family C) (k : C → (ι × ι') × A × B → ℚ)
    (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (opaque_ext_implies_bound s t (fromBlocks_2 fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (opaque_ext_implies_bound s t (pair_product_construction a a') k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  have hq : ∀ l, ‖(pair_product_construction a a').d l‖ ≤ R := by
    rintro (l | l)
    · exact sum_norm_bound hR ha l
    · exact sum_norm_bound hR ha' l
  refine ((pair_loc_respects_loc (Loc.identity_2 t) (pairwise_mul_loc_composition a a') k).g_S_bound.ex_plus_one_le_2n_plus_51 F hG).trans
    ((entropy_perturbation_bound F s t _ _ _ (pair_product_construction a a').d (q₀ := .inl none) rfl k hR hq hG).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((pair_loc_respects_loc (Loc.identity_2 t) (constant_zero_loc a a') k).g_S_bound.ex_plus_one_le_2n_plus_51 F hG) (Real.exp_nonneg _)

theorem tensor_ex_kronecker_upper_bound [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R)
    (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R)
    (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (onepoint_action s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [tensor_ex_product_expansion, matrix_transform_evaluation, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, mul_assoc, mul_add, add_comm, add_div, Real.exp_add,
    ← mul_assoc (flat_instance_indexed_norm_entropy_fiber.ex ..)]
  refine mul_le_mul_of_nonneg_left ((tensor_ex_mul_upper_bound F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))) (Real.exp_nonneg _)
  rw [ex_pair_negation_symmetry, ex_pair_negation_symmetry F G s (pair_product_construction b b')]
  exact tensor_ex_mul_upper_bound F b b' _ _ hR hb hb' hG
end mul

theorem tensor_ex_power_le_product_tensor {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → weighted_family A)
    (a : ι → weighted_family A) (m : Matrix κ ι ℚ) : (onepoint_action s b a m).ex F G ^ Fintype.card P ≤
      (onepoint_action s (fun g : P → κ => weighted_family.iInf_mem_x fun p => b (g p))
        (fun f : P → ι => weighted_family.iInf_mem_x fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ∀ _ : P, Nonempty A
  · rw [← card_univ, ← prod_const, matrix_transform_evaluation, matrix_transform_evaluation, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, prod_mul_distrib,
      exp_log_card_product s G hA, ← ex_product_decomposition,
      ← tensor_eval_equiv_invariance _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
        (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
    refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_
      ((pair_loc_respects_loc (T_construction_is_loc b) (T_construction_is_loc a) _).g_S_bound.ex_plus_one_le_2n_plus_51 F hG))
      (prod_nonneg fun _ _ => Real.exp_nonneg _)
    refine congrArg (fun k => (opaque_ext_implies_bound s (pi_product_construction b P) (pi_product_construction a P) k).ex F G) ?_
    ext β α
    rw [funext_iff, indicator_universal_product]
    exact prod_mul_distrib
  obtain ⟨p, hp⟩ := not_forall.1 hA
  haveI := not_nonempty_iff.1 hp
  rw [flat_instance_indexed_norm_entropy_fiber.ex_vanishes_when_T_zero F G (funext fun _ => Fintype.sum_empty _),
    zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
  exact flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..

theorem tensor_ex_unit_power_bound {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : weighted_family A)
    (a : ι → weighted_family A) :
    (onepoint_action s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (onepoint_action s (fun _ : Unit => weighted_family.iInf_mem_x fun _ : P => t)
        (fun f : P → ι => weighted_family.iInf_mem_x fun p => a (f p)) fun _ _ => 1).ex F G := by
  calc _ ≤ _ := tensor_ex_power_le_product_tensor F hG _ a _
    _ = _ := by
      rw [← ex_submatrix_eq F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
      exact congrArg (fun m => (onepoint_action s _ _ m).ex F G) (by ext; exact prod_const_one)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
