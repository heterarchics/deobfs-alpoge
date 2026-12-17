module

public import Proofs.bounded_decomposition_2
public import Proofs.sign_involution_complexity
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil_list

variable {I J J' coproduct_type Kv kv_type : Type}

def valuation_compatible_data [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def bounded_equiv (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def pad_prefix (e : J → J') (f : kv_type → Kv) (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) (p : J' × ((Bool ⊕ coproduct_type) ⊕ kv_type)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma index_pullback_preserves_single_coord_dependence [Nonempty J] (e : J → J') (f : kv_type → Kv) (p : J' × ((Bool ⊕ coproduct_type) ⊕ kv_type)) : depends_on_single_coord (pad_prefix e f · p) :=
  depends_on_single_coord.depends_on_single_coord_if (fun _ => .G_base_variable _) fun _ => .const _

lemma index_pullback_injective {e : J → J'} (he : e.Injective) (f : kv_type → Kv) (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) (j k) :
    pad_prefix e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [pad_prefix, dite_eq_left o, he o.choose_spec]

lemma extend_preserves_support_function {e : J → J'} (he : e.Injective) {f : kv_type → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) :
    homogeneous_prime_annihilator y = homogeneous_prime_annihilator (pad_prefix e f y) := by
  have h1 : homogeneous_prime_annihilator y = homogeneous_prime_annihilator fun p : J × ((Bool ⊕ coproduct_type) ⊕ kv_type) => y (p.1, p.2.map id f) := by
    simp only [homogeneous_prime_annihilator, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, product_decomposition_via_embedding (K := Unit) (fun _ (p : J × ((Bool ⊕ coproduct_type) ⊕ kv_type)) => y (p.1, p.2.map id f)) (pad_prefix e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (index_pullback_injective he ..).symm.trans hj, rfl⟩
    · simp [pad_prefix, o] at hj
  · intro _ i _
    simp only [index_pullback_injective he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma finite_embedding_bounded_decomposition [Nonempty Kv] (span_decomposition_modular : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (ratio_le_sum_cross : card Kv ≤ v) :
    bounded_decomposition (N * (5 * (h + τ) + 3)) (N * τ) (gray_code_binary_enumeration (n := n + 1) span_decomposition_modular) (homogeneous_prime_annihilator (J := Fin (2 * N)) (coproduct_type := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := decompose_sorted_symmetry_with_nonvanishing span_decomposition_modular (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using ratio_le_sum_cross)
  refine bounded_decomposition.target ⟨_, inferInstance, L, r, ?_, degree_monotone_circuit_complexity_encoding h2 ?_, h3, h1, h4⟩ _ (index_pullback_preserves_single_coord_dependence e _)
    (extend_preserves_support_function e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma permutation_existence_with_bounded_decomposition [Nonempty I] [Nonempty Kv] (span_decomposition_modular : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (ratio_le_sum_cross : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, valuation_compatible_data (fun p => fin_function_fin_equiv_combinatorics fun b => x (p, span_decomposition_modular b)) (σ x)) ∧
      bounded_decomposition_with_constraint (N * (5 * (h + τ) + 3)) (N * τ) (bounded_equiv σ) (homogeneous_prime_annihilator (J := Fin (2 * N)) (coproduct_type := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => fin_function_fin_equiv_combinatorics fun b => x (o q, span_decomposition_modular b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => fin_function_fin_equiv_combinatorics fun b => x (o q, span_decomposition_modular b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((finite_embedding_bounded_decomposition span_decomposition_modular (e.symm.trans_le hI) hN ratio_le_sum_cross).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .G_base_variable _).congr fun x => prop_to_field_indicator_iff ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [bounded_equiv]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.permutation_extension
