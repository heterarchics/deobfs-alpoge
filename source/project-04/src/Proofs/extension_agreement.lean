module

public import Proofs.bounded_decomposition_2
public import Proofs.sign_involution_complexity
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {I I' coproduct_type Kv : Type} {n : ℕ}

def compatible_complex_real_algebra_structure (X : I → coproduct_type ⊕ Option Kv → F) : Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)

def auxiliary_data_transcendence_bounded_freeness [LT I] (T : coproduct_type → Prop) (X : I → coproduct_type ⊕ Option Kv → F) : Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def last_active_index (X : Fin (n + 1) → coproduct_type ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → coproduct_type ⊕ Option Kv → F)

lemma last_active_index_zero : last_active_index X 0 = 0 := rfl
lemma last_active_index_succ (p : Fin n) :
    last_active_index X p.succ = if X p.succ (.inr none) = 1 then p.succ else last_active_index X p.castSucc := rfl

lemma last_active_index_bounds (q : Fin (n + 1)) :
    last_active_index X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ last_active_index X q ∧ X (last_active_index X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [last_active_index_zero]
  | succ q ih =>
    rw [last_active_index_succ]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩

def witt_congruence_pair : Prop := ∀ p : Fin n, compatible_complex_real_algebra_structure fun c : Bool => X (cond c p.succ (last_active_index X p.castSucc))

lemma iff_le_lipschitz_evaluation_approximation_bounds (c : auxiliary_data_transcendence_bounded_freeness (fun _ => True) X) : witt_congruence_pair X ↔ compatible_complex_real_algebra_structure X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l : p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (last_active_index_bounds X _).2 p (Fin.le_castSucc_iff.2 l) a
  have parametric_hypotheses_imply_cardinality_bound := (last_active_index_bounds X _).1.trans_lt q.castSucc_lt_succ
  have g : ∀ j, X p (.inl j) = X (last_active_index X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e parametric_hypotheses_imply_cardinality_bound a f2 b (fun j _ => t j) j trivial
  exact (ih _ parametric_hypotheses_imply_cardinality_bound f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)

lemma compose_with_last_active_iff (U : Fin (n + 1) → coproduct_type ⊕ Option Kv → F) : (∀ p, U p = X (last_active_index X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, last_active_index_zero, last_active_index_succ], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [last_active_index_succ]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end

variable [Fintype coproduct_type] [Fintype Kv]

lemma counting_eq_degree_bound {ι : Type} (u : Bool → coproduct_type ⊕ Option Kv → ι) :
    expressible_by_small_circuit_val (10 ^ 6 * (card coproduct_type + card Kv + 2)) fun x => ite_one_zero (compatible_complex_real_algebra_structure fun c i => x (u c i)) :=
  measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (support_restriction_preserves_condition _ _ _ _ (.block_to_move (u true (.inr none))) (support_restriction_preserves_condition _ _ _ _ (.block_to_move (u false (.inr none)))
    (measurable_precompose (complexity_bound_for_indicator (σ := 1) (by simp)) fun y : Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [compatible_complex_real_algebra_structure, valid_construction, *]

lemma bounded_pairwise_extensionality : expressible_by_small_circuit_val (10 ^ 7 * ((n + 1) * (card coproduct_type + card Kv + 1)))
    fun x : Fin (n + 1) × (coproduct_type ⊕ Option Kv) → F => ite_one_zero (witt_congruence_pair x.curry) := by
  let V := Fin (n + 1) × (coproduct_type ⊕ Option Kv)
  have x : ∀ p i, depends_on_single_coord fun z : V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .block_to_move _
  have u : ∀ p i, depends_on_single_coord fun z : V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .block_to_move _
  have start := agreement_indicator_degree_bound (u 0) (x 0)
  have step := measurable_forall fun p : Fin n => measurable_forall fun i => measurable_and
    (measurable_ternary_op (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (measurable_ternary_op (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := measurable_forall fun p : Fin n =>
    counting_eq_degree_bound (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and start step) test) (fun x y => x (last_active_index x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e : (u = fun y => x (last_active_index x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (last_active_index x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (compose_with_last_active_iff ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl

lemma bounded_extensionality_main [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (coproduct_type ⊕ Option Kv) → F) → main_structure_valuation_derivation_bounds_2,
    expressible_by_small_circuit_val (10 ^ 7 * (card I * (card coproduct_type + card Kv + 1))) Φ ∧ (∀ x, is_sign_type_value (Φ x)) ∧
    ∀ x, auxiliary_data_transcendence_bounded_freeness (fun _ => True) x.curry → Φ x = ite_one_zero (compatible_complex_real_algebra_structure x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, degree_monotone_circuit_complexity_encoding (measurable_precompose (bounded_pairwise_extensionality (n := n)) (Prod.map o id)) (by rw [e]), fun _ => is_sign_type_value.ite_one_zero _,
    fun x c => prop_to_field_indicator_iff ?_⟩
  refine (iff_le_lipschitz_evaluation_approximation_bounds _ fun p q u l1 q_times_H1_times_exp_le_H1_pi => c _ _ _ (o.strictMono l1) (o.strictMono q_times_H1_times_exp_le_H1_pi)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
