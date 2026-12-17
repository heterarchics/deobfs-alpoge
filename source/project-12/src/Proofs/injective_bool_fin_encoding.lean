module

public import Proofs.branching_selector_complexity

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
attribute [local instance] Val.valuation_trivial

structure main_structure_unitary_approximation_setup (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma nonempty_injective_structure {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (main_structure_unitary_approximation_setup T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev linear_independence_degree_bound_pair_type (T η : ℕ) := bool_vec T × bool_vec η
abbrev almost_complex_lattice_automorphic (T η : ℕ) := bool_vec T × F × bool_vec η
def sign_to_pair {η : ℕ} (n : F × bool_vec η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma encode_nat_injective {η : ℕ} : Function.Injective (sign_to_pair (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma bool_vec_add_self_eq_zero {T : ℕ} (a b : bool_vec T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace main_structure_unitary_approximation_setup
variable {T η : ℕ} {coproduct_type : Type} (G : main_structure_unitary_approximation_setup T η)

def shift_label (s : Bool) (d : bool_vec η) : bool_vec T := fun t => if G.H t = s then d (G.φ t) else 0
def color_indicator (s : Bool) (g : bool_vec T) : bool_vec η := map_scalar_mult (G.H · = s) G.φ g
def combined_selection (s : Bool) (m : linear_independence_degree_bound_pair_type T η → bool_vec η) (i : linear_independence_degree_bound_pair_type T η) : bool_vec η := m i + G.color_indicator s i.1
def mid (m : linear_independence_degree_bound_pair_type T η → bool_vec η) (i : linear_independence_degree_bound_pair_type T η) : bool_vec T := i.1 + G.shift_label false (G.combined_selection false m i)
def conditional_mid (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) (i : linear_independence_degree_bound_pair_type T η) : bool_vec T := cond s (G.mid (m false) i) i.1
def full_step (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) (i : linear_independence_degree_bound_pair_type T η) : bool_vec T := G.conditional_mid m s i + G.shift_label s (G.combined_selection s (m s) i)
def build_triple (c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) (i : linear_independence_degree_bound_pair_type T η) : almost_complex_lattice_automorphic T η :=
  (G.conditional_mid m s i, non_pivot_value c i, G.combined_selection s (m s) i)
def color_weight_function (c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) : almost_complex_lattice_automorphic T η → Option (Bool × Fin η) → F :=
  map_scalar_mult (group_action_on_matroid c) (G.build_triple c m s) fun i =>
    option_eval_multilinear_valuation_construction (conditional_vector_select (cond s (G.combined_selection false (m false) i) i.2) (lead c (G.combined_selection true (m true)) i))
def extend_function_with_shift {V : Type} (s : Bool) (u : almost_complex_lattice_automorphic T η → V) (g : bool_vec T) (n : F × bool_vec η) : V := u (g + G.shift_label s n.2, n)

variable {G} {c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F} {m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η}

lemma update_at_index_recovers_value {s : Bool} {t : Fin T} (h : G.H t = s) (g : bool_vec T) : G.color_indicator s g (G.φ t) = g t :=
  extend_apply_at_image (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma update_congruence {s : Bool} {g g' : bool_vec T} (h : ∀ t, G.H t = s → g t = g' t) : G.color_indicator s g = G.color_indicator s g' := by
  funext r
  unfold color_indicator map_scalar_mult
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma mid_expansion (m : linear_independence_degree_bound_pair_type T η → bool_vec η) (i : linear_independence_degree_bound_pair_type T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, shift_label, combined_selection, Pi.add_apply]
  split_ifs with h
  · rw [update_at_index_recovers_value h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma update_true_expansion (i : linear_independence_degree_bound_pair_type T η) (t : Fin T) : G.full_step m true i t = m (G.H t) i (G.φ t) := by
  simp only [full_step, conditional_mid, Bool.cond_true, Pi.add_apply, mid_expansion, shift_label, combined_selection]
  cases h : G.H t
  · simp
  · simp [update_at_index_recovers_value h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma extend_update_commutes {V : Type} (s : Bool) (u : almost_complex_lattice_automorphic T η → V) (i : linear_independence_degree_bound_pair_type T η) :
    G.extend_function_with_shift s u (G.full_step m s i) (non_pivot_value c i, G.combined_selection s (m s) i) = u (G.build_triple c m s i) := by
  rw [extend_function_with_shift, full_step, bool_vec_add_self_eq_zero, build_triple]
lemma reindex_pair_decomposition (s : Bool) (i : linear_independence_degree_bound_pair_type T η) (g : bool_vec T) (n : F × bool_vec η) : G.build_triple c m s i = (g + G.shift_label s n.2, n) ↔
    G.full_step m s i = g ∧ (non_pivot_value c i, G.combined_selection s (m s) i) = n := by
  rw [build_triple, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [full_step, e, bool_vec_add_self_eq_zero], by rintro rfl; rw [full_step, bool_vec_add_self_eq_zero]⟩

lemma mid_preserves_independence_conditional_midpoint_protocol_2 {m : linear_independence_degree_bound_pair_type T η → bool_vec η} (h : valid_encoding_structure_masking_complexity_framework c Prod.fst m) : valid_encoding_structure_masking_complexity_framework c (G.mid m) (G.combined_selection false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [combined_selection, combined_selection, e, add_left_inj] at d
  exact h i j a b e r d

structure valid_encoding_structure_conditional_midpoint_protocol (G : main_structure_unitary_approximation_setup T η) (c : linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) (m : Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) : Prop where
  swap_pair : ∀ s i, group_action_on_matroid c i → m s (submodule_from_submodule c i) = m s i
  names : ∀ s, valid_encoding_structure_masking_complexity_framework c (G.conditional_mid m s) (m s)

lemma valid_encoding_structure_conditional_midpoint_protocol.triple_injective (h : G.valid_encoding_structure_conditional_midpoint_protocol c m) (s : Bool) (i j : linear_independence_degree_bound_pair_type T η) (a : group_action_on_matroid c i) (b : group_action_on_matroid c j)
    (e : G.build_triple c m s i = G.build_triple c m s j) : i = j := by
  simp only [build_triple, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.color_indicator s i.1 = G.color_indicator s j.1 := update_congruence fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [conditional_mid, mid_expansion, ht] using this
  simpa only [combined_selection, this, add_left_inj] using e.2.2

lemma protocol_correctness_iff {V : Type} [Zero V] (h : mf_truncation c) (ok : G.valid_encoding_structure_conditional_midpoint_protocol c m) (v : linear_independence_degree_bound_pair_type T η → V) (u : Bool → almost_complex_lattice_automorphic T η → V) :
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
    (∀ s, u s = map_scalar_mult (group_action_on_matroid c) (G.build_triple c m s) v) ∧ ∀ i, group_action_on_matroid c i → v i = v (submodule_from_submodule c i) := by
  have fl : ∀ s p, G.color_weight_function c m s p none = 1 ↔ ∃ i, group_action_on_matroid c i ∧ G.build_triple c m s i = p :=
    fun s => extend_const_one_eq_one_iff (r := none) fun _ => rfl
  have fr : ∀ s g n, G.extend_function_with_shift s (G.color_weight_function c m s) g n none = 1 ↔
      ∃ i, group_action_on_matroid c i ∧ G.full_step m s i = g ∧ (non_pivot_value c i, G.combined_selection s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [reindex_pair_decomposition])
  have fs : ∀ s g n, G.color_weight_function c m s (g, n) none = 1 ↔ ∃ i, group_action_on_matroid c i ∧ G.conditional_mid m s i = g ∧ (non_pivot_value c i, G.combined_selection s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [build_triple, Prod.mk.injEq])
  have mk_valuation_data_entropy_decomposition_determinant : ∀ s i, group_action_on_matroid c i → G.color_weight_function c m s (G.build_triple c m s i) = _ := fun s i a => extend_apply_at_image (ok.triple_injective s) a
  have nm : ∀ s i j, group_action_on_matroid c i → group_action_on_matroid c j → G.full_step m s i = G.full_step m s j →
      (non_pivot_value c i, G.combined_selection s (m s) i) = (non_pivot_value c j, G.combined_selection s (m s) j) → i = j := fun s i j a b e e' =>
    ok.triple_injective s i j a b (((reindex_pair_decomposition s i _ _).2 ⟨e, e'⟩).trans ((reindex_pair_decomposition s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [group_action_sum_equivalence h (G.full_step m true) (G.combined_selection true (m true)) (fun i => sign_to_pair (0, G.combined_selection true (m true) i)) (fr true),
    sum_type_fiberwise_condition_equiv (ac := group_action_on_matroid c) (G.full_step m false) (fun i => (non_pivot_value c i, G.combined_selection false (m false) i))
      (fun i => (non_pivot_value c i, G.combined_selection true (m true) i)) (fr false) (fs true),
    sum_type_fiberwise_condition_equiv (ac := group_action_on_matroid c) Prod.fst (fun i => (0, i.2)) (fun i => (non_pivot_value c i, G.combined_selection false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, extend_update_commutes, extend_iff_characterization (ok.triple_injective _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, ratio_bilinear_derivation_difference⟩
      have k : ∀ i, group_action_on_matroid c i → u true (G.build_triple c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((ratio_bilinear_derivation_difference i a).trans (k _ (pair_preserves_pivot h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (pair_preserves_pivot h a)).symm)⟩
  · exact fun i a => congrArg (fun w => sign_to_pair (0, w)) (funext fun t => congrFun (mk_valuation_data_entropy_decomposition_determinant false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (encode_nat_injective e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => sign_to_pair (non_pivot_value c i, w)) (funext fun t => congrFun (mk_valuation_data_entropy_decomposition_determinant true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (encode_nat_injective e')
  · exact fun i a => funext fun t => by rw [update_true_expansion, update_true_expansion, ok.swap_pair _ i a]
  · intro i a
    rw [extend_update_commutes, mk_valuation_data_entropy_decomposition_determinant true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (encode_nat_injective d)).2)

end main_structure_unitary_approximation_setup

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
