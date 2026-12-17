module
public import Proofs.branching_circuit_complexity

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

structure injective_bool_fin_structure (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma nonempty_configuration_type {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (injective_bool_fin_structure T η) :=
  ⟨{ H := fun t => decide (T / 2 ≤ t.1)
     φ := fun t => ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 => by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

abbrev linear_independence_degree_bound_pair_type (T η : ℕ) := bool_vec T × bool_vec η
abbrev almost_complex_lattice_automorphic (T η : ℕ) := bool_vec T × F × bool_vec η
def sign_to_pair {η : ℕ} (n : F × bool_vec η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma encoding_injective_on_range {η : ℕ} : Function.Injective (sign_to_pair (η := η)) := fun _ _ h =>
  Prod.ext (congrFun h none) (funext fun t => congrFun h (some t))
lemma triple_sum_identity_multilinear_valuation_construction {T : ℕ} (a b : bool_vec T) : a + b + b = a :=
  funext fun t => CharTwo.add_cancel_right (a t) (b t)

namespace injective_bool_fin_structure
variable {T η : ℕ} {coproduct_type : Type} (G : injective_bool_fin_structure T η)

def shift_label (s : Bool) (d : bool_vec η) : bool_vec T := fun t => if G.H t = s then d (G.φ t) else 0
def color_indicator (s : Bool) (g : bool_vec T) : bool_vec η := cyclic_permutation (G.H · = s) G.φ g
def combined_selection (s : Bool) (m : linear_independence_degree_bound_pair_type T η → bool_vec η) (i : linear_independence_degree_bound_pair_type T η) : bool_vec η := m i + G.color_indicator s i.1
def mid (m : linear_independence_degree_bound_pair_type T η → bool_vec η) (i : linear_independence_degree_bound_pair_type T η) : bool_vec T := i.1 + G.shift_label false (G.combined_selection false m i)
def conditional_mid (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) (i : linear_independence_degree_bound_pair_type T η) : bool_vec T := cond s (G.mid (m false) i) i.1
def full_step (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) (i : linear_independence_degree_bound_pair_type T η) : bool_vec T := G.conditional_mid m s i + G.shift_label s (G.combined_selection s (m s) i)
def build_triple (c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) (i : linear_independence_degree_bound_pair_type T η) : almost_complex_lattice_automorphic T η :=
  (G.conditional_mid m s i, non_pivot_value c i, G.combined_selection s (m s) i)
def color_weight_function (c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) : almost_complex_lattice_automorphic T η → Option (Bool × Fin η) → F :=
  cyclic_permutation (group_action_on_matroid c) (G.build_triple c m s) fun i =>
    option_eval_multilinear_valuation_construction (conditional_vector_select (cond s (G.combined_selection false (m false) i) i.2) (lead c (G.combined_selection true (m true)) i))
def extend_function_with_shift {V : Type} (s : Bool) (u : almost_complex_lattice_automorphic T η → V) (g : bool_vec T) (n : F × bool_vec η) : V := u (g + G.shift_label s n.2, n)

variable {G} {c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F} {m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η}

lemma eval_at_phi {s : Bool} {t : Fin T} (h : G.H t = s) (g : bool_vec T) : G.color_indicator s g (G.φ t) = g t :=
  extend_apply_on_image (fun _ _ hi hj e => G.inj _ _ (hi.trans hj.symm) e) h
lemma congruent_on_equivalent_predicates {s : Bool} {g g' : bool_vec T} (h : ∀ t, G.H t = s → g t = g' t) : G.color_indicator s g = G.color_indicator s g' := by
  funext d; unfold color_indicator cyclic_permutation; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma mid_decomposition_formula (m : linear_independence_degree_bound_pair_type T η → bool_vec η) (i : linear_independence_degree_bound_pair_type T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, shift_label, combined_selection, Pi.add_apply]
  split_ifs with h
  · rw [eval_at_phi h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma true_evaluation (i : linear_independence_degree_bound_pair_type T η) (t : Fin T) : G.full_step m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.shift_label true (G.combined_selection true (m true) i) t = _
  rw [mid_decomposition_formula]
  cases hH : G.H t
  · simp [shift_label, hH]
  · simp only [shift_label, hH, combined_selection, Pi.add_apply, eval_at_phi hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma composition_identity_conditional_midpoint_protocol {V : Type} (s : Bool) (u : almost_complex_lattice_automorphic T η → V) (i : linear_independence_degree_bound_pair_type T η) :
    G.extend_function_with_shift s u (G.full_step m s i) (non_pivot_value c i, G.combined_selection s (m s) i) = u (G.build_triple c m s i) := by
  simp only [extend_function_with_shift, full_step, build_triple, triple_sum_identity_multilinear_valuation_construction]
lemma step_pair_decomposition (s : Bool) (i : linear_independence_degree_bound_pair_type T η) (g : bool_vec T) (n : F × bool_vec η) : G.build_triple c m s i = (g + G.shift_label s n.2, n) ↔
    G.full_step m s i = g ∧ (non_pivot_value c i, G.combined_selection s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (non_pivot_value c i, G.combined_selection s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.conditional_mid m s i = g + G.shift_label s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [full_step, h1, triple_sum_identity_multilinear_valuation_construction]
  · rintro ⟨rfl, rfl⟩
    simp only [build_triple, full_step, triple_sum_identity_multilinear_valuation_construction]

lemma mid_preserves_independence_conditional_midpoint_protocol_3 {m : linear_independence_degree_bound_pair_type T η → bool_vec η} (h : permutation_encoding_structure c Prod.fst m) : permutation_encoding_structure c (G.mid m) (G.combined_selection false m) := by
  intro i j a b e1 e2 eval_rename_sum_inr_eq_aeval_map
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [eval_rename_sum_inr_eq_aeval_map] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold combined_selection at eval_rename_sum_inr_eq_aeval_map; rw [h1] at eval_rename_sum_inr_eq_aeval_map; exact add_right_cancel eval_rename_sum_inr_eq_aeval_map

structure valid_encoding_structure_conditional_midpoint_protocol (G : injective_bool_fin_structure T η) (c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) : Prop where
  swap_pair : ∀ s i, group_action_on_matroid c i → m s (pair_index_multilinear_valuation_construction c i) = m s i
  names : ∀ s, permutation_encoding_structure c (G.conditional_mid m s) (m s)

lemma valid_encoding_structure_conditional_midpoint_protocol.step_injective (h : G.valid_encoding_structure_conditional_midpoint_protocol c m) (s : Bool) (i j : linear_independence_degree_bound_pair_type T η) (a : group_action_on_matroid c i) (b : group_action_on_matroid c j)
    (e : G.build_triple c m s i = G.build_triple c m s j) : i = j := by
  simp only [build_triple, Prod.mk.injEq] at e
  obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ := e
  have hp : G.color_indicator s i.1 = G.color_indicator s j.1 := congruent_on_equivalent_predicates fun t ht => by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [conditional_mid, mid_decomposition_formula, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold combined_selection at eval_rename_sum_inr_eq_aeval_map; rw [hp] at eval_rename_sum_inr_eq_aeval_map; exact add_right_cancel eval_rename_sum_inr_eq_aeval_map

lemma step_function_characterization_conditional_midpoint_protocol {V : Type} [Zero V] (h : mf_truncation c) (ok : G.valid_encoding_structure_conditional_midpoint_protocol c m) (v : linear_independence_degree_bound_pair_type T η → V) (u : Bool → almost_complex_lattice_automorphic T η → V) :
    ((∀ s p, G.color_weight_function c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, pair_collision_property (fun n => Sum.elim (fun n : F × bool_vec η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.color_weight_function c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim sign_to_pair fun n => sign_to_pair (0, fun t => G.color_weight_function c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, pair_collision_property (fun n => Sum.elim (fun n => G.extend_function_with_shift false (G.color_weight_function c m false) g n none)
          (fun n => G.color_weight_function c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim sign_to_pair fun n => sign_to_pair (n.1, fun t => G.color_weight_function c m true (g, n) (some (false, t))))
        (Sum.elim (G.extend_function_with_shift false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, pair_collision_property (fun n : (F × bool_vec η) ⊕ F × bool_vec η =>
          Sum.elim (fun _ => 0) (fun n => G.extend_function_with_shift true (G.color_weight_function c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim sign_to_pair fun n => sign_to_pair (0, fun t => G.extend_function_with_shift true (G.color_weight_function c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.extend_function_with_shift true (u true) g))) ↔
    (∀ s, u s = cyclic_permutation (group_action_on_matroid c) (G.build_triple c m s) v) ∧ ∀ i, group_action_on_matroid c i → v i = v (pair_index_multilinear_valuation_construction c i) := by
  have fl : ∀ s p, G.color_weight_function c m s p none = 1 ↔ ∃ i, group_action_on_matroid c i ∧ G.build_triple c m s i = p := fun s p => by
    unfold injective_bool_fin_structure.color_weight_function; exact extend_scalar_apply (v := fun i => option_eval_multilinear_valuation_construction (conditional_vector_select (cond s (G.combined_selection false (m false) i) i.2)
      (lead c (G.combined_selection true (m true)) i))) (fun i => rfl) p
  have mk_problem_instance : ∀ s i, group_action_on_matroid c i → G.color_weight_function c m s (G.build_triple c m s i) =
      option_eval_multilinear_valuation_construction (conditional_vector_select (cond s (G.combined_selection false (m false) i) i.2) (lead c (G.combined_selection true (m true)) i)) := fun s i a => by
    unfold injective_bool_fin_structure.color_weight_function; exact extend_apply_on_image (fun i j a b e => ok.step_injective s i j a b e) a
  have fr : ∀ s g n, G.extend_function_with_shift s (G.color_weight_function c m s) g n none = 1 ↔
      ∃ i, group_action_on_matroid c i ∧ G.full_step m s i = g ∧ (non_pivot_value c i, G.combined_selection s (m s) i) = n := fun s g n => by
    show G.color_weight_function c m s (g + G.shift_label s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [step_pair_decomposition]
  have fs : ∀ s g n, G.color_weight_function c m s (g, n) none = 1 ↔
      ∃ i, group_action_on_matroid c i ∧ G.conditional_mid m s i = g ∧ (non_pivot_value c i, G.combined_selection s (m s) i) = n := fun s g n => by
    rw [fl]; simp only [build_triple, Prod.mk.injEq]
  have det : ∀ s i j, group_action_on_matroid c i → group_action_on_matroid c j → G.full_step m s i = G.full_step m s j → non_pivot_value c i = non_pivot_value c j →
      G.combined_selection s (m s) i = G.combined_selection s (m s) j → i = j := fun s i j a b e1 e2 eval_rename_sum_inr_eq_aeval_map => ok.step_injective s i j a b <| by
    have hj : G.build_triple c m s j = (G.full_step m s j + G.shift_label s (G.combined_selection s (m s) j), (non_pivot_value c j, G.combined_selection s (m s) j)) :=
      (step_pair_decomposition s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (step_pair_decomposition s i _ (non_pivot_value c j, G.combined_selection s (m s) j)).2 ⟨e1, by rw [e2, eval_rename_sum_inr_eq_aeval_map]⟩
  have mvs : ∀ s, u s = cyclic_permutation (group_action_on_matroid c) (G.build_triple c m s) v ↔ (∀ i, group_action_on_matroid c i → u s (G.build_triple c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, group_action_on_matroid c i ∧ G.build_triple c m s i = p) → u s p = 0 := fun s =>
    extend_characterization (fun i j a b e => ok.step_injective s i j a b e)
  have poly_f : ∀ i, G.extend_function_with_shift false (u false) (G.full_step m false i) (non_pivot_value c i, G.combined_selection false (m false) i) =
      u false (G.build_triple c m false i) := fun i => composition_identity_conditional_midpoint_protocol false (u false) i
  have r1 : ∀ i, G.extend_function_with_shift true (u true) (G.full_step m true i) (non_pivot_value c i, G.combined_selection true (m true) i) =
      u true (G.build_triple c m true i) := fun i => composition_identity_conditional_midpoint_protocol true (u true) i
  have hB := sum_construction_cocore_extend_iff (ac := group_action_on_matroid c) Prod.fst (fun i : linear_independence_degree_bound_pair_type T η => ((0 : F), i.2))
    (fun i => (non_pivot_value c i, G.combined_selection false (m false) i))
    (fa := fun g n => if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n => G.color_weight_function c m false (g, n) none)
    (ta := fun _ => sign_to_pair) (tb := fun g n => sign_to_pair (0, fun t => G.color_weight_function c m false (g, n) (some (false, t))))
    (va := fun g n => v (g, n.2)) (vb := fun g n => u false (g, n))
    (fun g n => by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e => ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e => absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n => fs false g n)
    (fun i a => by
      show sign_to_pair (0, fun t => G.color_weight_function c m false (G.build_triple c m false i) (some (false, t))) = sign_to_pair (0, i.2)
      rw [mk_problem_instance false i a]; rfl)
    (fun i j _ _ e1 e2 => Prod.ext e1 (Prod.ext_iff.1 (encoding_injective_on_range e2)).2)
  have hC := sum_construction_cocore_extend_iff (ac := group_action_on_matroid c) (fun i => G.full_step m false i) (fun i => (non_pivot_value c i, G.combined_selection false (m false) i))
    (fun i => (non_pivot_value c i, G.combined_selection true (m true) i))
    (fa := fun g n => G.extend_function_with_shift false (G.color_weight_function c m false) g n none) (fb := fun g n => G.color_weight_function c m true (g, n) none)
    (ta := fun _ => sign_to_pair) (tb := fun g n => sign_to_pair (n.1, fun t => G.color_weight_function c m true (g, n) (some (false, t))))
    (va := fun g => G.extend_function_with_shift false (u false) g) (vb := fun g n => u true (g, n))
    (fun g n => fr false g n) (fun g n => fs true g n)
    (fun i a => by
      show sign_to_pair (non_pivot_value c i, fun t => G.color_weight_function c m true (G.build_triple c m true i) (some (false, t))) = _
      rw [mk_problem_instance true i a]; rfl)
    (fun i j a b e1 e2 => by
      have e := encoding_injective_on_range e2
      exact mid_preserves_independence_conditional_midpoint_protocol_3 (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := fiber_product_independence_equiv h (fun i => G.full_step m true i) (fun i => G.combined_selection true (m true) i)
    (fun i => sign_to_pair (0, G.combined_selection true (m true) i))
    (fb := fun g n => G.extend_function_with_shift true (G.color_weight_function c m true) g n none) (ta := fun _ => sign_to_pair)
    (tb := fun g n => sign_to_pair (0, fun t => G.extend_function_with_shift true (G.color_weight_function c m true) g n (some (true, t))))
    (va := fun _ _ => (0 : V)) (vb := fun g => G.extend_function_with_shift true (u true) g)
    (fun g n => fr true g n)
    (fun i a => funext fun t => by rw [true_evaluation, true_evaluation, ok.swap_pair _ i a])
    (fun i a => by
      show sign_to_pair (0, fun t => G.extend_function_with_shift true (G.color_weight_function c m true) (G.full_step m true i) (non_pivot_value c i, G.combined_selection true (m true) i)
        (some (true, t))) = _
      rw [composition_identity_conditional_midpoint_protocol, mk_problem_instance true i a]
      simp only [lead, option_eval_multilinear_valuation_construction, conditional_vector_select, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 eval_rename_sum_inr_eq_aeval_map => det true i j a b e1 e2 (congrArg Prod.snd (encoding_injective_on_range eval_rename_sum_inr_eq_aeval_map)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have pair_zero_eq_encode_decode_state : ∀ i, group_action_on_matroid c i → u false (G.build_triple c m false i) = v i := fun i a => (hb i a).symm
    have f1 : ∀ i, group_action_on_matroid c i → u true (G.build_triple c m true i) = v i := fun i a =>
      (hc i a).symm.trans ((poly_f i).trans (pair_zero_eq_encode_decode_state i a))
    refine ⟨fun s => (mvs s).2 ⟨?_, fun p hp => hA s p fun e => hp ((fl s p).1 e)⟩, fun i a => ?_⟩
    · cases s
      · exact pair_zero_eq_encode_decode_state
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (pair_preserves_pivot h a)))))
  · rintro ⟨hu, boolean_component_weight⟩
    have E : ∀ s i, group_action_on_matroid c i → u s (G.build_triple c m s i) = v i := fun s => ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp => ((mvs s).1 (hu s)).2 p fun e => hp ((fl s p).2 e), fun i a => (E false i a).symm,
      fun i a => (poly_f i).trans ((E false i a).trans (E true i a).symm), fun i a => ?_⟩
    exact (r1 i).trans ((E true i a).trans ((boolean_component_weight i a).trans ((E true _ (pair_preserves_pivot h a)).symm.trans (r1 _).symm)))

end injective_bool_fin_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
