module
public import Proofs.pushforward_sum_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def iterated_matrix_product : {B : ℕ} → (Fin B → S → S → valuation_and_derivative_properties) → (S → valuation_and_derivative_properties) → S → valuation_and_derivative_properties
  | 0, _, v => v
  | _ + 1, padic_shift_definability_instances, v => fun s => ∑ s', padic_shift_definability_instances 0 s s' * iterated_matrix_product (fun c => padic_shift_definability_instances c.succ) v s'

lemma iterated_matrix_product_unfold {B : ℕ} (padic_shift_definability_instances : Fin (B + 1) → S → S → valuation_and_derivative_properties) (v : S → valuation_and_derivative_properties) (s : S) :
    iterated_matrix_product padic_shift_definability_instances v s = ∑ s', padic_shift_definability_instances 0 s s' * iterated_matrix_product (fun c => padic_shift_definability_instances c.succ) v s' := rfl

lemma transfer_operator_reindexing {B : ℕ} (u : S → valuation_and_derivative_properties) (padic_shift_definability_instances : Fin (B + 1) → S → S → valuation_and_derivative_properties) (v : S → valuation_and_derivative_properties) :
    ∑ s, u s * iterated_matrix_product padic_shift_definability_instances v s = ∑ s', (∑ s, u s * padic_shift_definability_instances 0 s s') * iterated_matrix_product (fun c => padic_shift_definability_instances c.succ) v s' := by
  simp only [iterated_matrix_product_unfold, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma fin_cons_sum_decompose {n : ℕ} (G : (Fin (n + 1) → S) → valuation_and_derivative_properties) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma path_sum_equals_transfer_operator {B : ℕ} (u : S → valuation_and_derivative_properties) (padic_shift_definability_instances : Fin B → S → S → valuation_and_derivative_properties) (v : S → valuation_and_derivative_properties) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, padic_shift_definability_instances c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * iterated_matrix_product padic_shift_definability_instances v s := by
  induction B generalizing u with
  | zero => rw [fin_cons_sum_decompose]; simp [iterated_matrix_product]
  | succ B ih =>
    rw [transfer_operator_reindexing, ← ih, fin_cons_sum_decompose, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
      ← Fin.succ_castSucc]
    ring

lemma iterated_product_interval_preservation {B : ℕ} {padic_shift_definability_instances : Fin B → S → S → valuation_and_derivative_properties} {v : S → valuation_and_derivative_properties} (h : ∀ c s s', support_in_range lo hi (padic_shift_definability_instances c s s'))
    (boolean_component_weight : ∀ s, support_in_range lo hi (v s)) (s : S) : support_in_range lo hi (iterated_matrix_product padic_shift_definability_instances v s) := by
  induction B generalizing s with
  | zero => exact boolean_component_weight s
  | succ B ih => exact support_in_range.marginalize fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma transfer_operator_coefficient_bound {B g m : ℕ} {padic_shift_definability_instances : Fin B → S → S → valuation_and_derivative_properties} {v : S → valuation_and_derivative_properties} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', norm_from_origin D (padic_shift_definability_instances c s s') ≤ 2 ^ m) (boolean_component_weight : ∀ s, norm_from_origin D (v s) ≤ 2 ^ m) (s : S) :
    norm_from_origin D (iterated_matrix_product padic_shift_definability_instances v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [iterated_matrix_product] using boolean_component_weight s
  | succ B ih =>
    calc norm_from_origin D (iterated_matrix_product padic_shift_definability_instances v s)
        ≤ ∑ s', norm_from_origin D (padic_shift_definability_instances 0 s s' * iterated_matrix_product (fun c => padic_shift_definability_instances c.succ) v s') := norm_finset_sum_le_circuit_complexity_encoding _ _
      _ ≤ 2 ^ (g + (m + (B * (g + m) + m))) :=
        cardinality_weighted_sum_bound hS fun s' => mul_valuation_add (h 0 s s') (ih (fun c => h c.succ) s')
      _ = 2 ^ ((B + 1) * (g + m) + m) := by congr 1; ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding
