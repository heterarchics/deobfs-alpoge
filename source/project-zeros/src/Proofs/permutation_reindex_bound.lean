module

public import Proofs.vp_decomposition_properties
public import Proofs.circuit_complexity_encoding_8
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

variable {I J J' coproduct_type Kv kv_type : Type}

def approximation_data_admissible_function_sieve [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def equiv_index (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def box_expand (e : J → J') (f : kv_type → Kv) (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ coproduct_type) ⊕ kv_type)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma reindex_on_image {e : J → J'} (he : e.Injective) (f : kv_type → Kv) (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F)
    (j k) :
    box_expand e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [box_expand, o, dite_true, he o.choose_spec]

lemma extend_preserves_weight {e : J → J'} (he : e.Injective) {f : kv_type → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) :
    well_typed_assignment y = well_typed_assignment (box_expand e f y) := by
  rw [product_factorization_circuit_complexity_encoding (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (box_expand e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [well_typed_assignment, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [reindex_on_image he] using h, rfl⟩
    · simp [box_expand, o] at h
  · intro _ i _
    refine ⟨fun b => reindex_on_image he f y i _, fun k => reindex_on_image he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [reindex_on_image he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma coloring_bound_for_fin [Nonempty Kv] (span_decomposition_modular : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (boolean_component_weight : card Kv ≤ v) :
    vp_decomposition (N * (5 * (h + τ) + 3)) (N * τ) (gray_code_binary_enumeration (n := n + 1) span_decomposition_modular)
      (well_typed_assignment (J := Fin (2 * N)) (coproduct_type := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := existence_of_decomposition_with_extra_bound (τ := τ) span_decomposition_modular (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using boolean_component_weight)
  refine vp_decomposition.target (vp_decomposition.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (box_expand e1 (Function.invFun e2))
    (fun _ => depends_on_single_coord.if_else_measurable (fun _ => .block_to_move _) fun _ => .const 0)
    (extend_preserves_weight e1.injective (Function.invFun_surjective e2.injective))

lemma permutation_existence_with_bound [Nonempty I] [Nonempty Kv] (span_decomposition_modular : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (boolean_component_weight : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, approximation_data_admissible_function_sieve (fun p => fin_function_fin_equiv_combinatorics fun b => x (p, span_decomposition_modular b)) (σ x)) ∧
      bounded_decomposition_with_constraint (N * (5 * (h + τ) + 3)) (N * τ) (equiv_index σ)
        (well_typed_assignment (J := Fin (2 * N)) (coproduct_type := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => fin_function_fin_equiv_combinatorics fun b => x (o q, span_decomposition_modular b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => fin_function_fin_equiv_combinatorics fun b => x (o q, span_decomposition_modular b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold bounded_decomposition_with_constraint
    refine ((coloring_bound_for_fin (n := n) span_decomposition_modular (by omega) hN boolean_component_weight).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .block_to_move _).congr fun x => prop_to_field_indicator_iff ?_
    simp [funext_iff, equiv_index, o.surjective.forall]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
