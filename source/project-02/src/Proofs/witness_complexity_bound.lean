module

public import Proofs.circuit_complexity_encoding_9

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.valuation_trivial

def finset_support_sum {l : ℕ} (L : Finset (Fin l)) (s : bool_vec l) : bool_vec l := ∑ i ∈ L, Pi.single i (s i)

lemma finset_support_sum_univ {l : ℕ} (s : bool_vec l) : finset_support_sum univ s = s := univ_sum_single s

lemma witness_bound_with_offset {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → bool_vec l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → bool_vec l} {u : (ι → F) → bool_vec l × Q → F} {v : (ι → F) → K → F},
      (∀ i, depends_on_single_coord (s · i)) → (∀ p, depends_on_single_coord (u · p)) → (∀ k, depends_on_single_coord (v · k)) →
      expressible_by_small_circuit (129 * #L * card (bool_vec l × Q) + card K) fun x =>
        is_unit_of_is_unit_submodule (∀ k, v x k = u x ((r k).1 + finset_support_sum L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu frame_derivative_formula
    refine (measurable_forall fun k => measurable_ternary_op (frame_derivative_formula k) (hu (r k)) (frame_derivative_formula k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [finset_support_sum]
  | insert i L hi ih =>
    intro ι s u v hs hu frame_derivative_formula
    have approximating_set : expressible_by_small_circuit (card (bool_vec l × Q) * 128) fun x : ι ⊕ bool_vec l × Q → F => is_unit_of_is_unit_submodule (∀ p : bool_vec l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine measurable_congr_circuit_complexity_encoding (measurable_forall fun p : bool_vec l × Q => encode_quadruple_predicate (.block_to_move (.inr p)) ((hs i).reindex_chain .inl) ((hu p).reindex_chain .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).reindex_chain .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases field_element_is_zero_or_one (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have epsilon_index := ih (ι := ι ⊕ bool_vec l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).reindex_chain .inl) (fun _ => .block_to_move _)
      fun k => (frame_derivative_formula k).reindex_chain .inl
    refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and approximating_set epsilon_index) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, finset_support_sum, sum_insert hi, add_comm (Pi.single i (s x i) : bool_vec l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma witness_bound_without_offset {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → bool_vec l × Q) {s : (ι → F) → bool_vec l}
    {u : (ι → F) → bool_vec l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, depends_on_single_coord (s · i)) (hu : ∀ p, depends_on_single_coord (u · p))
    (frame_derivative_formula : ∀ k, depends_on_single_coord (v · k)) :
    expressible_by_small_circuit (129 * l * card (bool_vec l × Q) + card K) fun x => is_unit_of_is_unit_submodule (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [finset_support_sum_univ, card_univ, Fintype.card_fin] using witness_bound_with_offset r univ hs hu frame_derivative_formula

lemma witness_bound_with_map_tau {l T : ℕ} (τ : bool_vec l → bool_vec T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → bool_vec l × Q) :
    expressible_by_small_shifted_circuit (card (bool_vec l × Q) + ((129 * l * card (bool_vec l × Q) + card (bool_vec l × Q)) +
      (129 * l * card (bool_vec l × Q) + card K))) fun z : bool_vec T → Fin l ⊕ bool_vec l × Q ⊕ K → F =>
      is_unit_of_is_unit_submodule (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have witness_bound_inst := witness_bound_without_offset (ι := bool_vec T × ((Fin l ⊕ bool_vec l × Q ⊕ K) ⊕ bool_vec l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .block_to_move _) (fun _ => .block_to_move _) fun _ => .block_to_move _
  have h_witness_bound := witness_bound_without_offset (ι := bool_vec T × ((Fin l ⊕ bool_vec l × Q ⊕ K) ⊕ bool_vec l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .block_to_move _) (fun _ => .block_to_move _) fun _ => .block_to_move _
  refine complexity_monotone_extension (sum_over_auxiliary_low_complexity (product_shift_low_complexity (measurable_and witness_bound_inst h_witness_bound))) le_rfl fun z => ?_
  simp only [prod_ite_eq_ite_all, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.sum_ite_eq_left (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem witness_bound_additive_equiv {T' l T : ℕ} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Q : Type) [Fintype Q] (S : bool_vec l → Prop) :
    expressible_by_small_shifted_circuit_single (1000 * (l + 1) * 2 ^ l * card Q) T fun x : bool_vec T → bool_vec l × Q ⊕ Q × {j // S j} → F =>
      is_unit_of_is_unit_submodule (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (bool_vec l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    complexity_monotone_extension (witness_bound_with_map_tau (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => prop_to_field_indicator_iff ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (bool_vec l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (bool_vec l × Q))]
  have two : ∀ a b : bool_vec l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have exists_equiv_pair_condition : ∀ a b : bool_vec l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, exists_equiv_pair_condition, Subtype.forall]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
