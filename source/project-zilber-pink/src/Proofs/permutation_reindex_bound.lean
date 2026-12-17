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

variable {I J J' hensel_lift_structure Kv kv_type : Type}

def good_tuple_structure_polynomial_representation_and_determinant_solvers [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def perm_2 (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def pad_prefix (e : J → J') (f : kv_type → Kv) (y : J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ hensel_lift_structure) ⊕ kv_type)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma reindex_on_image {e : J → J'} (he : e.Injective) (f : kv_type → Kv) (y : J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F)
    (j k) :
    pad_prefix e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [pad_prefix, o, dite_true, he o.choose_spec]

lemma extend_preserves_weight {e : J → J'} (he : e.Injective) {f : kv_type → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F) :
    e7_structure y = e7_structure (pad_prefix e f y) := by
  rw [product_factorization_circuit_complexity_encoding (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (pad_prefix e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [e7_structure, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [reindex_on_image he] using h, rfl⟩
    · simp [pad_prefix, o] at h
  · intro _ i _
    refine ⟨fun b => reindex_on_image he f y i _, fun k => reindex_on_image he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [reindex_on_image he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma coloring_bound_for_fin [Nonempty Kv] (period_domain_implies_product_expansion : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (boolean_component_weight : card Kv ≤ v) :
    vp_decomposition (N * (5 * (h + τ) + 3)) (N * τ) (gray_code_binary_enumeration (n := n + 1) period_domain_implies_product_expansion)
      (e7_structure (J := Fin (2 * N)) (hensel_lift_structure := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := existence_of_decomposition_with_extra_bound (τ := τ) period_domain_implies_product_expansion (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using boolean_component_weight)
  refine vp_decomposition.target (vp_decomposition.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (pad_prefix e1 (Function.invFun e2))
    (fun _ => depends_on_single_coord.if_else_measurable (fun _ => .projection_2 _) fun _ => .const 0)
    (extend_preserves_weight e1.injective (Function.invFun_surjective e2.injective))

lemma permutation_existence_with_bound [Nonempty I] [Nonempty Kv] (period_domain_implies_product_expansion : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (boolean_component_weight : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, good_tuple_structure_polynomial_representation_and_determinant_solvers (fun p => approx_norm fun b => x (p, period_domain_implies_product_expansion b)) (σ x)) ∧
      bounded_decomposition_with_constraint (N * (5 * (h + τ) + 3)) (N * τ) (perm_2 σ)
        (e7_structure (J := Fin (2 * N)) (hensel_lift_structure := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => approx_norm fun b => x (o q, period_domain_implies_product_expansion b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => approx_norm fun b => x (o q, period_domain_implies_product_expansion b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold bounded_decomposition_with_constraint
    refine ((coloring_bound_for_fin (n := n) period_domain_implies_product_expansion (by omega) hN boolean_component_weight).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .projection_2 _).congr fun x => prop_to_field_indicator_iff ?_
    simp [funext_iff, perm_2, o.surjective.forall]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
