module

public import Proofs.tower_morphism_valuation
public import Auxiliary.cone_multiplicative_extension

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
  T : approximation_data_field_sieve_construction B Z W V X
  y : V → P

attribute [instance] equivariant_module.fin_equiv_zmod_modular_update_probability_3 equivariant_module.h_rel_uniform equivariant_module.fintype_v equivariant_module.decidable_eq_val equivariant_module.mul_fintype

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem relation_preserved_under_scaling_weight_system_pairing [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) :
    structure_dominance_transitive_closure (trivial_map_with_valuation B c) y (trivial_map_with_valuation B c') y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine structure_dominance_transitive_closure.loc_equiv_product_factorization (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := p) fun _ _ _ _ _ _ => rfl) fun _ _ _ => ?_
  simp [trivial_map_with_valuation, approximation_data_field_sieve_construction.weighted_sum_const, kernel_apply_x, h]

namespace equivariant_module

instance : Mul (equivariant_module P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, sum_type_family S.X T.X, product_of_structures S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (equivariant_module P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, trivial_map_with_valuation B 1, Empty.elim⟩⟩

abbrev replace_form (S : equivariant_module P B) (T : approximation_data_field_sieve_construction B S.Z S.W S.V S.X) : equivariant_module P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : equivariant_module P B) : Prop := structure_dominance_transitive_closure S.T S.y T.T T.y

def size (S : equivariant_module P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : equivariant_module P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := structure_dominance_transitive_closure.trans h h'
theorem Le.le_mul_left_mono (h : S.Le T) (U : equivariant_module P B) : (U * S).Le (U * T) := structure_dominance_transitive_closure.loc_sum_type_inclusion h
theorem le_mul_comm (S T : equivariant_module P B) : (S * T).Le (T * S) := structure_dominance_transitive_closure.loc_sum_type_symmetry
theorem Le.le_mul_right_mono (h : S.Le T) (U : equivariant_module P B) : (S * U).Le (T * U) := structure_dominance_transitive_closure.loc_sum_type_fintype_inclusion h

theorem mul_assoc_le_right (S T U : equivariant_module P B) : (S * T * U).Le (S * (T * U)) :=
  structure_dominance_transitive_closure.map_down (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => fin_sum_concat (fun v => a (.inl (.inl v)))
      (fin_sum_concat (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem mul_assoc_le_left (S T U : equivariant_module P B) : (S * (T * U)).Le (S * T * U) :=
  (le_mul_comm S _).trans <| (mul_assoc_le_right T U S).trans <| (le_mul_comm T _).trans <|
    (mul_assoc_le_right U S T).trans (le_mul_comm U _)

theorem mul_comm_le (S T U : equivariant_module P B) : (S * (T * U)).Le (T * (S * U)) :=
  (mul_assoc_le_left S T U).trans <| ((le_mul_comm S T).le_mul_right_mono U).trans (mul_assoc_le_right T S U)

theorem mul_one_le (S : equivariant_module P B) : (S * 1).Le S :=
  structure_dominance_transitive_closure.map_down (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem le_mul_one (S : equivariant_module P B) : S.Le (S * 1) :=
  structure_dominance_transitive_closure.map_down (Equiv.prodPUnit _).symm (·, ()) (g := fun a => fin_sum_concat a fun _ => ())
    (fun v _ _ H => by rcases v with v | v; exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem one_mul_le (S : equivariant_module P B) : (1 * S).Le S := (le_mul_comm 1 S).trans (mul_one_le S)
theorem le_one_mul (S : equivariant_module P B) : S.Le (1 * S) := (le_mul_one S).trans (le_mul_comm S 1)

theorem diagonal_entry_le_one [Nonempty P] (S : equivariant_module P B) (i c) : (S.replace_form (indicator_map i c)).Le 1 :=
  (morphism_from_data_tuple i c S.y Empty.elim).trans (relation_preserved_under_scaling_weight_system_pairing c one_ne_zero _)

theorem one_le_of_nonzero_T [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 h
  exact (relation_preserved_under_scaling_weight_system_pairing 1 hx _).trans (morphism_from_empty_indexed _ _ _ z w x)

end equivariant_module

structure subadditive_monotone_function_weight_system_pairing_3 (f : equivariant_module P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : equivariant_module P B) (T T' : approximation_data_field_sieve_construction B S.Z S.W S.V S.X),
    f (S.replace_form (T + T')) ≤ f (S.replace_form T) + f (S.replace_form T')

theorem subadditive_monotone_function_weight_system_pairing_3.congr {f : equivariant_module P B → ℝ} (h : subadditive_monotone_function_weight_system_pairing_3 f) {S T : equivariant_module P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem subadditive_monotone_function_weight_system_pairing_3.subadditive_monotone_bound_weight_system_pairing_3 [Nonempty P] {f : equivariant_module P B → ℝ} (h : subadditive_monotone_function_weight_system_pairing_3 f) (S : equivariant_module P B) :
    f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.replace_form (∑ i ∈ s, indicator_map i (S.T i.1 i.2.1 i.2.2))) ≤ (s.card + 1) * f 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.mono (S.replace_form 0) 1 structure_dominance_transitive_closure.zero_2
    | insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have := h.add S (indicator_map a (S.T a.1 a.2.1 a.2.2)) (∑ i ∈ s, indicator_map i (S.T i.1 i.2.1 i.2.2))
      have := h.mono _ _ (equivariant_module.diagonal_entry_le_one S a (S.T a.1 a.2.1 a.2.2))
      push_cast
      linarith
  have := key univ
  rw [← map_decomposition_into_indicators S.T, card_univ] at this
  exact this

theorem cone_subadditive_monotone [Nonempty P] :
    cone_color_count.Cone (fun S : equivariant_module P B => (S.size + 1 : ℝ)) {f | subadditive_monotone_function_weight_system_pairing_3 f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : subadditive_monotone_function_weight_system_pairing_3 g) => hg.nonneg S) hf,
      fun S T h => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : subadditive_monotone_function_weight_system_pairing_3 g) => hg.mono S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : subadditive_monotone_function_weight_system_pairing_3 g) => hg.add S T T') hf⟩
  add f (hf : subadditive_monotone_function_weight_system_pairing_3 f) g (hg : subadditive_monotone_function_weight_system_pairing_3 g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : subadditive_monotone_function_weight_system_pairing_3 f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : subadditive_monotone_function_weight_system_pairing_3 f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.le_mul_left_mono S),
    fun U T T' => by
      have e : product_of_structures S.T (T + T') = product_of_structures S.T T + product_of_structures S.T T' := by
        funext z w x; simp only [product_of_structures, equiv_prod, Pi.add_apply, mul_add]
      have := hf.add (S * U) (product_of_structures S.T T) (product_of_structures S.T T')
      rw [← e] at this
      exact this⟩
  comm f (hf : subadditive_monotone_function_weight_system_pairing_3 f) S T U := hf.congr (equivariant_module.mul_comm_le S T U) (equivariant_module.mul_comm_le T S U)
  one f (hf : subadditive_monotone_function_weight_system_pairing_3 f) S := hf.congr (equivariant_module.mul_one_le S) (equivariant_module.le_mul_one S)
  norm_cone_card_bound f (hf : subadditive_monotone_function_weight_system_pairing_3 f) U := ⟨hf.nonneg U, hf.subadditive_monotone_bound_weight_system_pairing_3 U⟩

theorem log_multiplicative_existence [Nonempty P] {G : ℝ} (hG : 0 < G) {g : equivariant_module P B → ℝ} (h : subadditive_monotone_function_weight_system_pairing_3 g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : entropy_function_axioms P B G, ∀ S : equivariant_module P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have mem_implies_ge_one : ∀ S : equivariant_module P B, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.mono _ _ (equivariant_module.one_le_of_nonzero_T hS)
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : equivariant_module P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S : equivariant_module P B, S.T ≠ 0 → v S = G * Real.log (g S) := fun S hS =>
    (boolean_component_weight S).trans (if_neg hS)
  have g_S_bound : ∀ S T : equivariant_module P B, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (structure_dominance_transitive_closure.equiv_nonzero_T hST hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_pos.trans_le (mem_implies_ge_one S hS)) (h.mono _ _ hST)) hG.le
  have pointwise_eq_of_family_eq : ∀ S T : equivariant_module P B, S.Le T → T.Le S → T.T ≠ 0 → v S = v T := fun S T h2 h3 hT =>
    le_antisymm (g_S_bound S T h2 (structure_dominance_transitive_closure.equiv_nonzero_T h3 hT)) (g_S_bound T S h3 hT)
  have vec_mul_matrix_col_expansion : ∀ S U R : equivariant_module P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (structure_dominance_transitive_closure.equiv_nonzero_T h3 (product_structure_nonzero hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (zero_lt_one.trans_le (mem_implies_ge_one S hS)).ne' (zero_lt_one.trans_le (mem_implies_ge_one U hU)).ne',
      mul_add]
  have ex : ∀ S : equivariant_module P B, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (mem_implies_ge_one S hS))]
  refine ⟨{ val := fun T y => v ⟨_, _, _, _, T, y⟩
            zero := fun _ => (boolean_component_weight _).trans (if_pos rfl)
            res := fun _ hST hS => g_S_bound _ _ (structure_dominance_transitive_closure.existence_from_fintype_bound hST) hS
            step := fun _ hST hS => g_S_bound _ _ (structure_dominance_transitive_closure.of_step_eq hST) hS
            mul := fun y hS hT => vec_mul_matrix_col_expansion _ _ _ (tensor_eval_swap _ _ y) (tensor_eval_swap_rev _ _ y) hS hT
            push := fun f T y hT => by apply pointwise_eq_of_family_eq; exacts [push_eval_forward f T y, push_eval_reverse f T y, hT]
            main_conclusion_from_eleven_hypotheses_integral_section_main := ?one, add := ?add }, vS⟩
  case one =>
    intro V X _ _ _ T y hy
    beta_reduce
    by_cases h0 : approximation_data_field_sieve_construction.weighted_sum_const B T = 0
    · exact (boolean_component_weight _).trans (if_pos h0)
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨v₀⟩ => ⟨y v₀, (hy · v₀)⟩
    have hle := (h.mono ⟨_, _, _, _, approximation_data_field_sieve_construction.weighted_sum_const B T, y⟩ 1 (structure_dominance_transitive_closure.loc_equiv_product_factorization (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = (∏ _ : B, (1 : ℚ)) * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp [Fintype.sum_unique])).trans_eq h1
    rw [vS _ h0, le_antisymm hle (mem_implies_ge_one _ h0), Real.log_one, mul_zero]
  case add =>
    intro Z W V X _ _ _ _ _ S T y hS hT hST
    beta_reduce
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
