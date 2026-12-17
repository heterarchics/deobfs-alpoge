module

public import Proofs.pushforward_norm_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def iterated_matrix_product : {B : ℕ} → (Fin B → S → S → main_structure_valuation_derivation_bounds_2) → (S → main_structure_valuation_derivation_bounds_2) → S → main_structure_valuation_derivation_bounds_2
  | 0, _, v => v
  | _ + 1, bounded_degree_condition_witness_weighted_valuation, v => fun s => ∑ s', bounded_degree_condition_witness_weighted_valuation 0 s s' * iterated_matrix_product (fun c => bounded_degree_condition_witness_weighted_valuation c.succ) v s'

lemma iterated_matrix_product_unfold {B : ℕ} (bounded_degree_condition_witness_weighted_valuation : Fin (B + 1) → S → S → main_structure_valuation_derivation_bounds_2) (v : S → main_structure_valuation_derivation_bounds_2) (s : S) :
    iterated_matrix_product bounded_degree_condition_witness_weighted_valuation v s = ∑ s', bounded_degree_condition_witness_weighted_valuation 0 s s' * iterated_matrix_product (fun c => bounded_degree_condition_witness_weighted_valuation c.succ) v s' := rfl

lemma iterated_matrix_product_distrib {B : ℕ} (u : S → main_structure_valuation_derivation_bounds_2) (bounded_degree_condition_witness_weighted_valuation : Fin (B + 1) → S → S → main_structure_valuation_derivation_bounds_2) (v : S → main_structure_valuation_derivation_bounds_2) :
    ∑ s, u s * iterated_matrix_product bounded_degree_condition_witness_weighted_valuation v s = ∑ s', (∑ s, u s * bounded_degree_condition_witness_weighted_valuation 0 s s') * iterated_matrix_product (fun c => bounded_degree_condition_witness_weighted_valuation c.succ) v s' := by
  simp only [iterated_matrix_product_unfold bounded_degree_condition_witness_weighted_valuation, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma fin_cons_sum_decompose {n : ℕ} (G : (Fin (n + 1) → S) → main_structure_valuation_derivation_bounds_2) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma path_sum_equals_iterated_product {B : ℕ} (u : S → main_structure_valuation_derivation_bounds_2) (bounded_degree_condition_witness_weighted_valuation : Fin B → S → S → main_structure_valuation_derivation_bounds_2) (v : S → main_structure_valuation_derivation_bounds_2) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, bounded_degree_condition_witness_weighted_valuation c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * iterated_matrix_product bounded_degree_condition_witness_weighted_valuation v s := by
  induction B generalizing u with
  | zero => rw [fin_cons_sum_decompose]; simp [iterated_matrix_product]
  | succ B ih =>
    rw [iterated_matrix_product_distrib, ← ih, fin_cons_sum_decompose, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

lemma iterated_product_interval_preservation {B : ℕ} {bounded_degree_condition_witness_weighted_valuation : Fin B → S → S → main_structure_valuation_derivation_bounds_2} {v : S → main_structure_valuation_derivation_bounds_2} (h : ∀ c s s', support_in_range lo hi (bounded_degree_condition_witness_weighted_valuation c s s'))
    (fatou_component : ∀ s, support_in_range lo hi (v s)) (s : S) : support_in_range lo hi (iterated_matrix_product bounded_degree_condition_witness_weighted_valuation v s) := by
  induction B generalizing s with
  | zero => exact fatou_component s
  | succ B ih => exact support_in_range.growth_bound_finset_sum fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma iterated_product_bit_bound {B g m : ℕ} {bounded_degree_condition_witness_weighted_valuation : Fin B → S → S → main_structure_valuation_derivation_bounds_2} {v : S → main_structure_valuation_derivation_bounds_2} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', norm_from_origin D (bounded_degree_condition_witness_weighted_valuation c s s') ≤ 2 ^ m) (fatou_component : ∀ s, norm_from_origin D (v s) ≤ 2 ^ m) (s : S) :
    norm_from_origin D (iterated_matrix_product bounded_degree_condition_witness_weighted_valuation v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [iterated_matrix_product] using fatou_component s
  | succ B ih =>
    refine (weight_finset_sum_le_public _ _).trans ((card_weighted_sum_bound hS fun s' =>
      height_mul_le_pow (h 0 s s') (ih (fun c => h c.succ) s')).trans (le_of_eq ?_))
    congr 1
    ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding
