module

public import Proofs.valuation_map_decomposition
public import Auxiliary.cone_dichotomy_properties

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing

structure equivariant_module (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [fin_equiv_zmod_modular_update_probability_3 : Fintype Z]
  [h_rel_uniform : Fintype W]
  [fintype_v : Fintype V]
  [decidable_eq_val : DecidableEq V]
  [mul_fintype : ∀ v, Fintype (X v)]
  T : good_tuple_structure_truncated_gauge_approximation B Z W V X
  y : V → P

attribute [instance] equivariant_module.fin_equiv_zmod_modular_update_probability_3 equivariant_module.h_rel_uniform equivariant_module.fintype_v equivariant_module.decidable_eq_val equivariant_module.mul_fintype

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem eval_additive_weight_system_pairing {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X')
    (S T : good_tuple_structure_truncated_gauge_approximation B Z W V X) : wittPair_on_direct_sum U (S + T) = wittPair_on_direct_sum U S + wittPair_on_direct_sum U T := by
  funext z w x; simp only [wittPair_on_direct_sum, rel_prod_x, Pi.add_apply, mul_add]

theorem scaled_forms_relation [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : structure_dominance_transitive_closure (trivial_map_with_valuation B c) y (trivial_map_with_valuation B c') y :=
  structure_dominance_transitive_closure.equivalence_of_reindexed_product (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (kernel_well_defined_on_fiber.implies_loc (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [trivial_map_with_valuation, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const, kernel_apply_x, h]

namespace equivariant_module

instance : Mul (equivariant_module P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, sum_type_family S.X T.X, wittPair_on_direct_sum S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (equivariant_module P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, trivial_map_with_valuation B 1, Empty.elim⟩⟩

abbrev replace_form (S : equivariant_module P B) (T : good_tuple_structure_truncated_gauge_approximation B S.Z S.W S.V S.X) : equivariant_module P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : equivariant_module P B) : Prop := structure_dominance_transitive_closure S.T S.y T.T T.y

def size (S : equivariant_module P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : equivariant_module P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := structure_dominance_transitive_closure.trans h h'
theorem Le.le_mul_left_mono (h : S.Le T) (U : equivariant_module P B) : (U * S).Le (U * T) := structure_dominance_transitive_closure.relation_sum_map_compat h
theorem le_mul_comm (S T : equivariant_module P B) : (S * T).Le (T * S) := structure_dominance_transitive_closure.relation_swap_sum_injections
theorem Le.le_mul_right_mono (h : S.Le T) (U : equivariant_module P B) : (S * U).Le (T * U) := structure_dominance_transitive_closure.relation_sum_map_right_compat h

theorem le_mul_assoc_fwd (S T U : equivariant_module P B) : (S * T * U).Le (S * (T * U)) :=
  structure_dominance_transitive_closure.pullback_finite (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => piSum_of_families (fun v => a (.inl (.inl v))) (piSum_of_families (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem le_mul_assoc_bwd (S T U : equivariant_module P B) : (S * (T * U)).Le (S * T * U) :=
  (le_mul_comm ..).trans <| ((le_mul_comm T U).le_mul_right_mono S).trans <| (le_mul_assoc_fwd U T S).trans <|
    (le_mul_comm ..).trans ((le_mul_comm T S).le_mul_right_mono U)

theorem le_mul_swap (S T U : equivariant_module P B) : (S * (T * U)).Le (T * (S * U)) :=
  (le_mul_assoc_bwd ..).trans (((le_mul_comm S T).le_mul_right_mono U).trans (le_mul_assoc_fwd ..))

theorem mul_one_le_self (S : equivariant_module P B) : (S * 1).Le S :=
  structure_dominance_transitive_closure.pullback_finite (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem self_le_mul_one (S : equivariant_module P B) : S.Le (S * 1) :=
  structure_dominance_transitive_closure.pullback_finite (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => piSum_of_families a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem one_mul_le_self_quadratic_form_ordering (S : equivariant_module P B) : (1 * S).Le S := (le_mul_comm ..).trans (mul_one_le_self S)
theorem self_le_one_mul (S : equivariant_module P B) : S.Le (1 * S) := (self_le_mul_one S).trans (le_mul_comm ..)

theorem diagonal_entry_le_one [Nonempty P] (S : equivariant_module P B) (i c) : (S.replace_form (indicator_map i c)).Le 1 :=
  (indicator_map_relates_to_trivial i c S.y Empty.elim).trans (scaled_forms_relation c one_ne_zero _)

theorem m_at_least_one [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := tensor_nonzero_iff_exists_nonzero.1 h
  (scaled_forms_relation 1 h _).trans (trivial_map_relates_to_any_map S.T S.y Empty.elim z w x)

end equivariant_module

structure subadditive_monotone_function_weight_system_pairing_2 (f : equivariant_module P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : equivariant_module P B) (T T' : good_tuple_structure_truncated_gauge_approximation B S.Z S.W S.V S.X), f (S.replace_form (T + T')) ≤ f (S.replace_form T) + f (S.replace_form T')

theorem subadditive_monotone_function_weight_system_pairing_2.congr {f : equivariant_module P B → ℝ} (h : subadditive_monotone_function_weight_system_pairing_2 f) {S T : equivariant_module P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem subadditive_monotone_function_weight_system_pairing_2.subadditive_monotone_bound_weight_system_pairing_2 [Nonempty P] {f : equivariant_module P B → ℝ} (h : subadditive_monotone_function_weight_system_pairing_2 f) (S : equivariant_module P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.replace_form (∑ i ∈ t, indicator_map i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.replace_form 0) 1 structure_dominance_transitive_closure.zero_2
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.diagonal_entry_le_one i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← map_decomposition_into_indicators] at this

theorem size_plus_one_cone_is_closed [Nonempty P] : cone_color_count.Cone (fun S : equivariant_module P B => (S.size + 1 : ℝ)) {f | subadditive_monotone_function_weight_system_pairing_2 f} where
  closed := by
    have : {f : equivariant_module P B → ℝ | subadditive_monotone_function_weight_system_pairing_2 f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : equivariant_module.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : equivariant_module P B, ⋂ T, ⋂ T', {f | f (S.replace_form (T + T')) ≤ f (S.replace_form T) + f (S.replace_form T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.le_mul_left_mono U), fun S T T' => by
    have := hf.3 (U * S) (wittPair_on_direct_sum U.T T) (wittPair_on_direct_sum U.T T')
    rwa [← eval_additive_weight_system_pairing] at this⟩
  comm f hf S T U := subadditive_monotone_function_weight_system_pairing_2.congr hf (equivariant_module.le_mul_swap ..) (equivariant_module.le_mul_swap ..)
  one f hf S := subadditive_monotone_function_weight_system_pairing_2.congr hf S.mul_one_le_self S.self_le_mul_one
  build_step_result f hf U := ⟨hf.1 U, subadditive_monotone_function_weight_system_pairing_2.subadditive_monotone_bound_weight_system_pairing_2 hf U⟩

theorem multiplicative_function_log_representation [Nonempty P] {G : ℝ} (hG : 0 < G) {g : equivariant_module P B → ℝ} (h : subadditive_monotone_function_weight_system_pairing_2 g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : entropy_function_axioms P B G, ∀ S : equivariant_module P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : equivariant_module P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (equivariant_module.m_at_least_one hS))
  have mapped_sub : ∀ S T : equivariant_module P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (structure_dominance_transitive_closure.ne_zero_of_equiv H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => mapped_sub ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (structure_dominance_transitive_closure.integral_subrelation_of_dominates H) hS,
    fun y H hS => mapped_sub ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (structure_dominance_transitive_closure.step_convergence H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (mul_ne_zero_2 hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (tensor_product_val_eqn_a S T y) (tensor_product_val_eqn_b S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (mapped_sub ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (tensor_push_val_eqn_a f T y) ((tensor_push_val_eqn_b f T y).ne_zero_of_equiv hT))
      (mapped_sub ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (tensor_push_val_eqn_b f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : equivariant_module.Le ⟨_, _, _, _, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B T, y⟩ 1 :=
      structure_dominance_transitive_closure.equivalence_of_reindexed_product (T := trivial_map_with_valuation B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (kernel_well_defined_on_fiber.implies_loc (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [trivial_map_with_valuation, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const, kernel_apply_x]
    rw [h.congr this (equivariant_module.m_at_least_one hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : good_tuple_structure_truncated_gauge_approximation B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
