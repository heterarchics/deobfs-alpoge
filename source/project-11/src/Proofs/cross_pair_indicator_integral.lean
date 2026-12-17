module

public import Proofs.tensor_contraction_bounds
public import Proofs.integral_sum_val_inequality

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition

variable {Q X A B : Type}

def fiber_sum_over_index [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def ite_equiv [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => fiber_sum_over_index 0 1 2 3
  | false => fiber_sum_over_index 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem cross_pair_indicator_integral (a b c d : Fin 4) : Integral (fiber_sum_over_index (Q := Q) a b c d) := fun x => by
  unfold fiber_sum_over_index
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem cross_pair_integral_formula [Nonempty Q] (F : valuation_class_entropy_decomposition_determinant_2 (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (fiber_sum_over_index (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : equiv_relation_entropy_decomposition_determinant (fiber_sum_over_index (Q := Q) a b c d) (add_params (constant_on_finset_indicator (A := Q) {a, b}) (constant_on_finset_indicator (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), constant_on_finset_indicator {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [constant_on_finset_indicator, h]
    refine ⟨integer_representable.sub' (fun _ x => (x, x)) fun x => ?_, integer_representable.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [fiber_sum_over_index, add_params, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (basis_element_nonzero_entropy_decomposition_determinant _) (basis_element_nonzero_entropy_decomposition_determinant _), F.edge_indicator_pair_eq_ite, F.edge_indicator_pair_eq_ite, add_mul]
  rfl

theorem cross_pair_not_crossing [Nonempty Q] {O : growth_class_entropy_decomposition_determinant_2} (h : ¬ has_four_point_property O) :
    subexponential_approximation O (fiber_sum_over_index (Q := Q) 0 2 1 3) (singletons_iInf (ite_equiv (Q := Q))) := by
  have kernel_nonzero : ite_equiv (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [ite_equiv, fiber_sum_over_index]⟩
  refine subexponential_approximation.subspace_approximation_bound (Integral.singletons_iInf fun i => by cases i <;> exact cross_pair_indicator_integral _ _ _ _)
    ((integer_representable.le_of_component_le _ true).project_x.ne_zero_of_equiv kernel_nonzero) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have nonvanishing_log_representation := Real.log_natCast_nonneg (Fintype.card Q)
  rw [cross_pair_integral_formula F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.val_le_val_product_component _ id true)
    rw [ite_equiv, cross_pair_integral_formula F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.val_le_val_product_component _ id false)
    rw [ite_equiv, cross_pair_integral_formula F ![true, false, false, true] (by decide)]
    gcongr

end

theorem fiberwise_sum_decomposition {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    tensor_contraction A (power_2 l (singletons_iInf T)) =
      ∑ ω : Fin l → ι, tensor_contraction (fun v x y => A v x fun k => ⟨ω k, y k⟩) (indexed_mul fun k => T (ω k)) := by
  have h : power_2 l (singletons_iInf T) = ∑ ω : Fin l → ι, indexed_mul fun k => dependent_single_component T (ω k) := funext fun z => by
    simp only [power_2, indexed_mul, dependent_sum_decomposition_entropy_decomposition_determinant, Finset.sum_apply, Fintype.prod_sum]
  rw [h, contraction_finset_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [contraction_embedding (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [indexed_mul, dependent_component_consistent]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => dependent_choice_first_component_in_range (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  fiber_sum_over_index 0 1 2 3 (fun v => (z v).1) * fiber_sum_over_index 0 3 1 2 fun v => (z v).2

theorem ring_indicator_factorization [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : sign_type_apply (X := fun _ => X) T ring x = dual_base_change (fun v x i k => T v x (i, k)) x := by
  rw [sign_type_apply, contraction_sparse_support _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [dual_base_change, Fintype.sum_prod_type, Fin.prod_univ_four, ring, fiber_sum_over_index]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, fiber_sum_over_index, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem cross_pair_ring_equiv (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    indexed_mul (X := fun _ _ => Q) (fun k => ite_equiv (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      fiber_sum_over_index a b c d y = ∏ k, fiber_sum_over_index a b c d fun v => y v k := fun a b c d y => by
    simp only [fiber_sum_over_index, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [indexed_mul, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem cross_pair_sign_type_existence (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, representable_by_tensor (L * l) f ∧ ∀ x,
      sign_type_apply (X := fun _ => X) T (indexed_mul (X := fun _ _ => Q) fun k => ite_equiv (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨dual_base_change fun v x i k => T v x (e.symm (i, k)), tensor_contract_is_representable _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← ring_indicator_factorization fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [cross_pair_ring_equiv, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem card_bound_from_covering (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : approximation_property_entropy_decomposition_determinant_2 θ acc J (power_2 l (fiber_sum_over_index (Q := Q) 0 2 1 3)) (power_2 l (singletons_iInf (ite_equiv (Q := Q))))) :
    approximable_by_representable (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf complex_sign_to_zmod2 using fun (j : Fin J) (ω : Fin l → Bool) =>
    cross_pair_sign_type_existence hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : power_2 l (fiber_sum_over_index (Q := Q) 0 2 1 3) x = row_update_pair x := by
    simp only [power_2, fiber_sum_over_index, row_update_pair, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, sign_type_apply (T j) (power_2 l (singletons_iInf (ite_equiv (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [sign_type_apply, fiberwise_sum_decomposition, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => complex_sign_to_zmod2 j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition
