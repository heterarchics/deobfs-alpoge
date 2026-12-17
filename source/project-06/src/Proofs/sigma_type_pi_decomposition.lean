module

public import Proofs.weighted_sum_functions
public import Proofs.loc_decomposable_kernels

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def piSum_of_families (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, sum_type_family X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem inl_2 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : piSum_of_families a b (.inl v) = a v := rfl
@[simp] theorem inr_2 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : piSum_of_families a b (.inr v) = b v := rfl

def pi_sum_fin_equiv (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, sum_type_family X X' p where
  toFun a := piSum_of_families a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_over_piSigma_decomposition {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, sum_type_family X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (piSum_of_families a b) := by
  rw [← (pi_sum_fin_equiv X X').sum_comp, Fintype.sum_prod_type]; rfl

def rel_prod_x (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, sum_type_family X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def wittPair_on_direct_sum (S : good_tuple_structure_truncated_gauge_approximation B Z W V X) (T : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X') : good_tuple_structure_truncated_gauge_approximation B (Z × Z') (W × W') (V ⊕ V') (sum_type_family X X') :=
  fun z w => rel_prod_x (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem tensor_nonzero_iff_exists_nonzero {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem tensor_product_nonzero_weight_system_pairing_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : rel_prod_x S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨piSum_of_families a b, mul_ne_zero ha hb⟩

theorem tensor_product_nonzero_tensors {S : good_tuple_structure_truncated_gauge_approximation B Z W V X} {T : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) : wittPair_on_direct_sum S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := tensor_nonzero_iff_exists_nonzero.1 hS
  obtain ⟨z', w', b, hb⟩ := tensor_nonzero_iff_exists_nonzero.1 hT
  exact tensor_nonzero_iff_exists_nonzero.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), piSum_of_families a b, mul_ne_zero ha hb⟩

theorem tensor_map_nonzero_iff {T : (∀ v, X v) → ℚ} : good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B T ≠ 0 ↔ T ≠ 0 := by
  rw [tensor_nonzero_iff_exists_nonzero, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem tensor_map_zero : good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def tensor_reindex (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) :
    good_tuple_structure_truncated_gauge_approximation B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem tensor_reindex_relation (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) :
    (tensor_reindex f κ c T).field_lifting_and_implicit_function T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem iff_degree_and_Loc {S : good_tuple_structure_truncated_gauge_approximation B Z'' W' V X} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} : S.field_lifting_and_implicit_function T ↔ ∃ f κ c, S = tensor_reindex f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ tensor_reindex_relation f κ c T⟩

omit [Fintype Z''] in
theorem tensor_reindex_composition (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f' κ' c' (tensor_reindex f κ c T) = tensor_reindex (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext h_inductive w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [tensor_reindex, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem tensor_reindex_equiv_simplify (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (z w x) :
    tensor_reindex (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [tensor_reindex, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem tensor_reindex_additive (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : good_tuple_structure_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f κ c (S + T) = tensor_reindex f κ c S + tensor_reindex f κ c T := by
  funext z w x
  simp only [tensor_reindex, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem tensor_reindex_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    tensor_reindex f κ c (0 : good_tuple_structure_truncated_gauge_approximation B Z W V X) = 0 := by
  funext z w x; simp [tensor_reindex]

theorem tensor_reindex_unit (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f κ c T = good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (T.weighted_sum_eval_weighted_sum_operations (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [tensor_reindex, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const, good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def tensor_variable_change (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) : good_tuple_structure_truncated_gauge_approximation B Z W V'' X'' := fun z w => kernel_apply_x K (T z w)

omit [Fintype Z''] in
theorem tensor_reindex_commutes_variable_change (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f κ c (tensor_variable_change K T) = tensor_variable_change K (tensor_reindex f κ c T) := by
  funext z w x
  simp only [tensor_reindex, tensor_variable_change, kernel_apply_x, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def structure_dominance_transitive_closure (S : good_tuple_structure_truncated_gauge_approximation B Z'' W' V'' X'') (y' : V'' → P) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = tensor_variable_change K (tensor_reindex f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem partition_function_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : tensor_variable_change K (0 : good_tuple_structure_truncated_gauge_approximation B Z W V X) = 0 :=
  funext fun _ => funext fun _ => kernel_apply_zero K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem partition_function_additive (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : good_tuple_structure_truncated_gauge_approximation B Z W V X) :
    tensor_variable_change K (S + T) = tensor_variable_change K S + tensor_variable_change K T :=
  funext fun _ => funext fun _ => kernel_apply_add K _ _

omit [Fintype Z''] in
theorem partition_function_reindex {U : good_tuple_structure_truncated_gauge_approximation B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) : wittPair_on_direct_sum U (tensor_reindex f κ c T) = tensor_reindex (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (wittPair_on_direct_sum U T) := by
  classical
  funext z w x
  simp only [wittPair_on_direct_sum, rel_prod_x, tensor_reindex, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem partition_function_composition (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    rel_prod_x U (kernel_apply_x K T) = kernel_apply_x (fun (a : ∀ p, sum_type_family X' X'' p) (b : ∀ p, sum_type_family X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (rel_prod_x U T) := by
  funext a
  simp only [rel_prod_x, kernel_apply_x, sum_over_piSigma_decomposition, inl_2, inr_2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace structure_dominance_transitive_closure
variable {S : good_tuple_structure_truncated_gauge_approximation B Z'' W'' V'' X''} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {U : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem zero_2 : structure_dominance_transitive_closure (0 : good_tuple_structure_truncated_gauge_approximation B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem ne_zero_of_equiv (h : structure_dominance_transitive_closure S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, tensor_reindex_zero, partition_function_zero])

theorem trans (h : structure_dominance_transitive_closure S y'' T y) (h' : structure_dominance_transitive_closure T y U y') : structure_dominance_transitive_closure S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.ne_zero_of_equiv h0
  obtain ⟨-, -, x₀, -⟩ := tensor_nonzero_iff_exists_nonzero.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [tensor_reindex_commutes_variable_change, tensor_reindex_composition]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => loc_apply_composition ..⟩

theorem equivalence_of_reindexed_product (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      kernel_apply_x K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : structure_dominance_transitive_closure S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, tensor_variable_change, kernel_apply_x, tensor_reindex_equiv_simplify, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pullback_finite (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : Val_valid_encoding_pair y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : structure_dominance_transitive_closure S y'' T y := by
  classical
  refine equivalence_of_reindexed_product (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, kernel_apply_x]

theorem equivalence_partition_function {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : structure_dominance_transitive_closure (tensor_variable_change K T) y'' T y :=
  equivalence_of_reindexed_product (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [tensor_variable_change]

theorem step_convergence {S : good_tuple_structure_truncated_gauge_approximation B Z'' W'' V X} (h : S.field_lifting_and_implicit_function T) : structure_dominance_transitive_closure S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := iff_degree_and_Loc.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [tensor_variable_change, kernel_apply_x]

theorem integral_subrelation_of_dominates {Y : V → Type} {S : good_tuple_structure_truncated_gauge_approximation B Z W V Y} (h : S.approximation_data_structure_inner_product_convergence T) : structure_dominance_transitive_closure S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = tensor_variable_change (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ equivalence_partition_function (Loc.main_construction_lemma y L)

theorem equivalence_of_scalar {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence S T) :
    structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B S) y (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B T) y :=
  let ⟨L, h⟩ := h; integral_subrelation_of_dominates ⟨L, fun _ _ => h⟩

theorem weighted_sum_eval_weighted_sum_operations (u : B → Z → W) (θ : B → Z → ℚ) : structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (T.weighted_sum_eval_weighted_sum_operations u θ)) y T y :=
  step_convergence (iff_degree_and_Loc.2 ⟨_, _, _, (tensor_reindex_unit (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem equivalence_add_decompose {T' : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h : structure_dominance_transitive_closure S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ structure_dominance_transitive_closure R y'' T y ∧ structure_dominance_transitive_closure R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, zero_2, zero_2⟩
  · exact ⟨_, _, by rw [tensor_reindex_additive, partition_function_additive], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem split_algebra_map_by_predicate {ι : Type} (s : Finset ι) {T : ι → good_tuple_structure_truncated_gauge_approximation B Z W V X} (h : structure_dominance_transitive_closure S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → good_tuple_structure_truncated_gauge_approximation B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, structure_dominance_transitive_closure (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => zero_2⟩
  refine ⟨fun i => tensor_variable_change K (tensor_reindex f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [tensor_reindex_zero, partition_function_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, tensor_reindex_additive, partition_function_additive, ih]

theorem relation_sum_map_compat (h : structure_dominance_transitive_closure S y'' T y) : structure_dominance_transitive_closure (wittPair_on_direct_sum U S) (Sum.elim y' y'') (wittPair_on_direct_sum U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [wittPair_on_direct_sum, rel_prod_x])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), Val_valid_encoding_pair (Sum.elim y' w) y'
      fun (a : ∀ p, sum_type_family X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), Val_valid_encoding_pair (Sum.elim y' w) w
      fun (a : ∀ p, sum_type_family X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).loc_subst_weight_system_pairing_2 (l y) (l y'')).mul
    (hK.loc_subst_weight_system_pairing_2 (r y) (r y'')), Eq.trans ?_ (congrArg _ (partition_function_reindex f κ c T))⟩
  funext z w
  exact partition_function_composition ..

theorem relation_swap_sum_injections : structure_dominance_transitive_closure (wittPair_on_direct_sum T U) (Sum.elim y y') (wittPair_on_direct_sum U T) (Sum.elim y' y) :=
  pullback_finite (.prodComm ..) Prod.swap (g := fun a => piSum_of_families (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem relation_sum_map_right_compat [Fintype W'] (h : structure_dominance_transitive_closure S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : structure_dominance_transitive_closure (wittPair_on_direct_sum S U) (Sum.elim y'' y') (wittPair_on_direct_sum T U) (Sum.elim y y') :=
  relation_swap_sum_injections.trans (h.relation_sum_map_compat.trans relation_swap_sum_injections)

end structure_dominance_transitive_closure

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
