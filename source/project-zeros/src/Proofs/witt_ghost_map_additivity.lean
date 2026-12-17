module

public import Proofs.implication_prop_def
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow single_finsupp_probabilistic_independence_bounds)

namespace implication_prop_def

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem ghost_map_append (u v : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : witt_vector_word_sum (u ++ v) = witt_vector_word_sum u + witt_vector_word_sum v := by
  simp [witt_vector_word_sum, List.map_append, List.sum_append]

theorem witt_ghost_map_additive_on_flatmap {ι : Type} (L : List ι) (f : ι → List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    witt_vector_word_sum (L.flatMap f) = (L.map fun i => witt_vector_word_sum (f i)).sum := by
  induction L with
  | nil => simp [witt_vector_word_sum]
  | cons a L ih => simp [List.flatMap_cons, ghost_map_append, ih]

theorem witt_map_single_p_power (l c : ℕ) (hc : c < m + 1) :
    finsupp_zmod_to_witt_vector_map (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : finsupp_zmod_p_pow p m) = Finsupp.single l ((p : witt_vector_over_Zp p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold finsupp_zmod_to_witt_vector_map
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def witt_digit_list (l : ℕ) (t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (n : ℕ) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem witt_sum_of_digit_list (l : ℕ) (t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (n : ℕ) (hn : n ≤ m + 1) :
    witt_vector_word_sum (witt_digit_list (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [witt_digit_list, witt_vector_word_sum]
  | succ n ih =>
    have hlast := witt_map_single_p_power (p := p) (m := m) l n (by omega)
    rw [witt_digit_list, List.range_succ, List.map_append, ghost_map_append, ← witt_digit_list, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [witt_vector_word_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end implication_prop_def

open implication_prop_def in
theorem opaque_main_implication : implication_prop_def := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => witt_digit_list l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, witt_digit_list, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have h_last_bound_3 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [h_last_bound_3]
  · intro l
    rw [witt_ghost_map_additive_on_flatmap, Finset.sum_map_toList w.support fun i => witt_vector_word_sum (witt_digit_list (m := m) i (t i) (m + 1))]
    simp only [witt_sum_of_digit_list _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
