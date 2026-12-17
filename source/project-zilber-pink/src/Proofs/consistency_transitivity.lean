module

public import Proofs.vp_decomposition_properties
public import Proofs.circuit_complexity_encoding_8
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {I I' hensel_lift_structure Kv : Type} {n : ℕ}

def compatible_complex_real_algebra_structure (X : I → hensel_lift_structure ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

def weight_split_data [LT I] (T : hensel_lift_structure → Prop) (X : I → hensel_lift_structure ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def last_active_index (X : Fin (n + 1) → hensel_lift_structure ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → hensel_lift_structure ⊕ Option Kv → F)

lemma last_active_index_zero : last_active_index X 0 = 0 := rfl
lemma last_active_index_succ (p : Fin n) :
    last_active_index X p.succ = if X p.succ (.inr none) = 1 then p.succ else last_active_index X p.castSucc := rfl

lemma last_active_index_properties (q : Fin (n + 1)) :
    last_active_index X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ last_active_index X q ∧ X (last_active_index X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [last_active_index_zero, Fin.le_zero_iff]
  | succ q ih =>
    rw [last_active_index_succ]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ => ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h =>
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e => hq (e ▸ h))) h⟩

def witt_congruence_pair : Prop := ∀ p : Fin n, compatible_complex_real_algebra_structure fun c : Bool => X (cond c p.succ (last_active_index X p.castSucc))

lemma approx_iff_gen_le (c : weight_split_data (fun _ => True) X) : witt_congruence_pair X ↔ compatible_complex_real_algebra_structure X := by
  refine ⟨fun h => ?_, fun h p a b => h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k => (le_total p q).elim (key q p · hp hq ht k)
      fun e => (key p q e hq hp (fun t => (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨intertwining_structured_decomposition_partition_3, hl⟩ := (last_active_index_properties X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (last_active_index_properties X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (last_active_index X q.castSucc) (.inl t) :=
      intertwining_structured_decomposition_partition_3.eq_or_lt.elim (· ▸ rfl) fun e => c p _ _ e hlq hp hl hq (fun t _ => ht t) t trivial
    exact (ih _ hlq p intertwining_structured_decomposition_partition_3 hp hl hk k).trans
      (h q false true hl hq (fun t => (hk t).symm.trans (ht t)) k)

lemma recursive_construction_characterization (U : Fin (n + 1) → hensel_lift_structure ⊕ Option Kv → F) :
    (∀ p, U p = X (last_active_index X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h => by simp +contextual [h, last_active_index_succ, last_active_index_zero], fun ⟨h0, hs⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [last_active_index_succ]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype hensel_lift_structure] [Fintype Kv]

lemma consistency_decidable {ι : Type} (u : Bool → hensel_lift_structure ⊕ Option Kv → ι) :
    expressible_by_small_circuit_val (10 ^ 6 * (card hensel_lift_structure + card Kv + 2)) fun x => lift_equiv (compatible_complex_real_algebra_structure fun c i => x (u c i)) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (support_restriction_preserves_condition _ _ _ _ (depends_on_single_coord.projection_2 (u true (.inr none))) <|
    support_restriction_preserves_condition _ _ _ _ (depends_on_single_coord.projection_2 (u false (.inr none))) <|
    reindex_preserves_measure (complexity_bound_sigma (σ := 1) (by simp)) fun p => u p.1 p.2) fun x => ?_) (by simp; omega)
  split_ifs <;> simp_all [compatible_complex_real_algebra_structure, invariant_function_structure]

lemma triple_transitivity_decidable : expressible_by_small_circuit_val (10 ^ 7 * ((n + 1) * (card hensel_lift_structure + card Kv + 1)))
    fun x : Fin (n + 1) × (hensel_lift_structure ⊕ Option Kv) → F => lift_equiv (witt_congruence_pair x.curry) := by
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (B := Fin (n + 1) × (hensel_lift_structure ⊕ Option Kv))
    (conjunction_measure_additive (conjunction_measure_additive (equality_indicator_bound (f := fun y i => y (.inr (0, i))) (g := fun y i => y (.inl (0, i)))
      (fun _ => depends_on_single_coord.projection_2 _) fun _ => depends_on_single_coord.projection_2 _) (universal_quantifier_measure_bound fun p : Fin n => universal_quantifier_measure_bound fun i =>
        conjunction_measure_additive (measurable_ternary_op (depends_on_single_coord.projection_2 (.inl (p.succ, .inr none))) (depends_on_single_coord.projection_2 (.inr (p.succ, i)))
          (depends_on_single_coord.projection_2 (.inl (p.succ, i))) fun a b c => a = 1 → b = c)
        (measurable_ternary_op (depends_on_single_coord.projection_2 (.inl (p.succ, .inr none))) (depends_on_single_coord.projection_2 (.inr (p.succ, i)))
          (depends_on_single_coord.projection_2 (.inr (p.castSucc, i))) fun a b c => a ≠ 1 → b = c)))
      (universal_quantifier_measure_bound fun p : Fin n => consistency_decidable fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi => x (last_active_index x.curry pi.1, pi.2)) fun x b => ?_) ?_
  · have e := recursive_construction_characterization x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi => congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p => by simpa [compatible_complex_real_algebra_structure] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p => rfl, fun p => by simpa [compatible_complex_real_algebra_structure] using h p⟩
  · simp
    nlinarith

lemma existence_of_decider [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (hensel_lift_structure ⊕ Option Kv) → F) → p_adic_condition,
    expressible_by_small_circuit_val (10 ^ 7 * (card I * (card hensel_lift_structure + card Kv + 1))) Φ ∧ (∀ x, is_sign_type_value (Φ x)) ∧
    ∀ x, weight_split_data (fun _ => True) x.curry → Φ x = lift_equiv (compatible_complex_real_algebra_structure x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, reindex_preserves_measure triple_transitivity_decidable (Prod.map o id), fun _ => is_sign_type_value.lift_equiv _,
    fun x hx => prop_to_field_indicator_iff ?_⟩
  exact (approx_iff_gen_le (fun p k => x (o p, k)) fun p q u h h' =>
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q => by simpa using H (o.symm p) (o.symm q), fun H p q => H (o p) (o q)⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
