module

public import Proofs.tensor_contraction_bounds
public import Proofs.valuation_integral_inequality

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition

variable {Q X A B : Type}

def rule_pair_list [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def ite_equiv [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => rule_pair_list 0 1 2 3
  | false => rule_pair_list 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem pair_equality_indicator_is_integral (a b c d : Fin 4) : Integral (rule_pair_list (Q := Q) a b c d) := fun x => by
  unfold rule_pair_list; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem integral_evaluation_with_signs [Nonempty Q] (F : valuation_class_entropy_decomposition_determinant_3 (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (approx_of_leq_R (rule_pair_list (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : equiv_relation_entropy_decomposition_determinant (rule_pair_list (Q := Q) a b c d)
      (proj_second_component (of_finset_x (A := Q) {a, b}) (of_finset_x (A := Q) {c, d})) :=
    ⟨integer_factorizable.sub' (fun _ x => (x, x)) fun x => by grind [rule_pair_list, proj_second_component, of_finset_x],
      integer_factorizable.sub' (fun v z => cond (r v) z.1 z.2) fun z => by grind [rule_pair_list, proj_second_component, of_finset_x]⟩
  rw [F.congr hE, F.mul _ _ _ (basis_element_nonzero_entropy_decomposition_determinant _) (basis_element_nonzero_entropy_decomposition_determinant _), F.pair_evaluation, F.pair_evaluation,
    add_mul]
  rfl

theorem nonprincipal_character_orthogonality [Nonempty Q] {O : growth_class_entropy_decomposition_determinant_3} (h : ¬ is_ptolemaic_quadruple O) :
    sign_type_approximation_property O (rule_pair_list (Q := Q) 0 2 1 3) (singletons_iInf (ite_equiv (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : ite_equiv (Q := Q) true ≠ 0 := fun h => by simpa [ite_equiv, rule_pair_list] using congrFun h fun _ => q
  refine sign_type_approximation_property.val_inequality_implies_integral (Integral.singletons_iInf fun i => by cases i <;> exact pair_equality_indicator_is_integral (Q := Q) _ _ _ _)
    ((integer_factorizable.le_of_component_le (ite_equiv (Q := Q)) true).lift_zmod_equidistribution_approximation.equiv_nonzero_T hs) fun F hF => ?_
  have hle := not_lt.1 fun hlt => h ⟨F, hF, hlt⟩
  have nonvanishing_log_representation : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [integral_evaluation_with_signs F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 nonvanishing_log_representation).trans
      ((integral_evaluation_with_signs F ![true, true, false, false] (by decide)).symm.trans_le
        (F.individual_le_combined_valuation ite_equiv id true))
  · exact (mul_le_mul_of_nonneg_right h1 nonvanishing_log_representation).trans
      ((integral_evaluation_with_signs F ![true, false, false, true] (by decide)).symm.trans_le
        (F.individual_le_combined_valuation ite_equiv id false))

end

theorem fiber_decomposition_of_integral {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    factor_sum_product A (nat_poly_bound_growth_bound_predicates l (singletons_iInf T)) =
      ∑ ω : Fin l → ι, factor_sum_product (fun v x y => A v x fun k => ⟨ω k, y k⟩) (indexed_mul fun k => T (ω k)) := by
  have h_submodule_pow_le : nat_poly_bound_growth_bound_predicates l (singletons_iInf T) =
      ∑ ω : Fin l → ι, indexed_mul (X := fun _ v => Σ i, W i v) fun k => dependent_single_component T (ω k) := by
    funext z
    simp only [nat_poly_bound_growth_bound_predicates, indexed_mul, sigma_weighted_sum_decomposition, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [h_submodule_pow_le, contraction_finset_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [embedding_invariance_entropy_decomposition_determinant A (fun v (y : ∀ k, W (ω k) v) k => (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy => funext fun k => by simpa using congrFun hy k) fun z hz v => ?_]
  · simp only [indexed_mul, component_sum_eval_at_constant]; rfl
  · rw [indexed_mul, Finset.prod_ne_zero_iff] at hz
    choose y hy using fun k => nonzero_component_sum_in_range (hz k (Finset.mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  rule_pair_list 0 1 2 3 (fun v => (z v).1) * rule_pair_list 0 3 1 2 fun v => (z v).2

theorem product_type_integral_split [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    tensor_scaling (X := fun _ => X) T ring x = dual_base_change (fun v x i k => T v x (i, k)) x := by
  rw [tensor_scaling, support_expansion_entropy_decomposition_determinant _ _ x
    (fun p : A × A × B × B => ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h => ?_) fun y _ hy => ?_]
  · simp [ring, rule_pair_list, dual_base_change, Fintype.sum_prod_type, Fin.prod_univ_four, mul_assoc]
  · simp_all [funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, rule_pair_list, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem indicator_product_over_finite_type {K : Type} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, rule_pair_list a b c d (fun v => z v k) = rule_pair_list (Q := K → Q) a b c d z := by
  simp [rule_pair_list, Finset.prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
theorem boolean_split_pi_equiv (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    indexed_mul (X := fun _ _ => Q) (fun k => ite_equiv (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  rw [indexed_mul, ← Fintype.prod_subtype_mul_prod_subtype (fun k => ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← indicator_product_over_finite_type]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · simp only [k.2, ite_equiv]
  · simp only [Bool.eq_false_iff.2 k.2, ite_equiv]

theorem boolean_split_sign_type_factorization (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, representable_by_tensor (L * l) f ∧ ∀ x,
      tensor_scaling (X := fun _ => X) T (indexed_mul (X := fun _ _ => Q) fun k => ite_equiv (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ : Fin l => Q)
  refine ⟨dual_base_change fun v x i k => T v x (e.symm (i, k)),
    represents_sign_pattern _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k => ω k = true)]
  · rw [← product_type_integral_split (fun v x w => T v x (e.symm w)) x]
    simp only [tensor_scaling, factor_sum_product]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun y => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, boolean_split_pi_equiv] <;> rfl

theorem approximation_bound_from_indicator (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : approximation_condition_entropy_decomposition_determinant θ acc J (nat_poly_bound_growth_bound_predicates l (rule_pair_list (Q := Q) 0 2 1 3)) (nat_poly_bound_growth_bound_predicates l (singletons_iInf (ite_equiv (Q := Q))))) :
    approximable_by_representable (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) =>
    boolean_split_sign_type_factorization (X := Fin l → Q) hQ p.2 fun v x y => A p.1 v x fun k => ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p => hh p.1, Z, by simp, hf, fun x => ?_⟩
  have hS : ((nat_poly_bound_growth_bound_predicates l (rule_pair_list (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (row_update_pair x : ℝ) := by
    rw [nat_poly_bound_growth_bound_predicates, indicator_product_over_finite_type]
    simp only [rule_pair_list, row_update_pair]; split_ifs <;> simp_all
  have hT : ∀ j, tensor_scaling (A j) (nat_poly_bound_growth_bound_predicates l (singletons_iInf (ite_equiv (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j => by
    rw [tensor_scaling, fiber_decomposition_of_integral, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ω _ => hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, Finset.sum_div] using hA x

end entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition
