module

public import Proofs.weight_encoding_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
namespace size_bound_class
variable {T : ℕ}

def mem_and_inv_mem_implies_reduction_nonzero (T i : ℕ) : bool_vec T := fun j => if j.1 = i then 1 else 0

lemma stdBasis_self_add_zero (i : ℕ) : mem_and_inv_mem_implies_reduction_nonzero T i + mem_and_inv_mem_implies_reduction_nonzero T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def partial_sum_count (c : bool_vec T → ℕ) : ℕ → bool_vec T → ℕ
  | 0, g => c g
  | i + 1, g => partial_sum_count c i g + partial_sum_count c i (g + mem_and_inv_mem_implies_reduction_nonzero T i)

variable {c : bool_vec T → ℕ} {m : ℕ}

lemma partial_sum_count_bound (h : ∀ g, c g ≤ m) : ∀ i g, partial_sum_count c i g ≤ 2 ^ i * m
  | 0, g => by simpa [partial_sum_count] using h g
  | i + 1, g => by
    have h1 := partial_sum_count_bound h i g
    have h2 := partial_sum_count_bound h i (g + mem_and_inv_mem_implies_reduction_nonzero T i)
    rw [partial_sum_count, pow_succ, mul_right_comm]; omega

lemma partial_sum_count_total : ∀ i, ∑ g, partial_sum_count c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [partial_sum_count]
  | i + 1 => by
    have : ∑ g, partial_sum_count c i (g + mem_and_inv_mem_implies_reduction_nonzero T i) = ∑ g, partial_sum_count c i g :=
      Equiv.sum_comp (Equiv.addRight (mem_and_inv_mem_implies_reduction_nonzero T i)) (partial_sum_count c i)
    simp only [partial_sum_count, sum_add_distrib, this, partial_sum_count_total i]; ring

lemma partial_sum_count_shift_invariant : ∀ i j, j < i → ∀ g, partial_sum_count c i (g + mem_and_inv_mem_implies_reduction_nonzero T j) = partial_sum_count c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [partial_sum_count, partial_sum_count, add_assoc, stdBasis_self_add_zero, add_zero, add_comm]
    · rw [partial_sum_count, partial_sum_count, add_right_comm, partial_sum_count_shift_invariant i j l, partial_sum_count_shift_invariant i j l]

lemma periodic_function_constant (h : ∀ j < T, ∀ g, c (g + mem_and_inv_mem_implies_reduction_nonzero T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : bool_vec T) = mem_and_inv_mem_implies_reduction_nonzero T a := funext fun j => by simp [mem_and_inv_mem_implies_reduction_nonzero, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma sum_expansion_of_operator (g) : partial_sum_count c T g = ∑ g, c g := by
  have k := periodic_function_constant (partial_sum_count_shift_invariant (c := c) T)
  have := partial_sum_count_total (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma recursive_characterization_of_operator (r : bool_vec T → Fin (T + 1) → ℕ) : (∀ g i, r g i = partial_sum_count c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + mem_and_inv_mem_implies_reduction_nonzero T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma probabilistic_bound_with_sigma_constraint {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ T) : expressible_by_small_shifted_circuit (100 * (card J + (T + 1) ^ 2)) fun x : bool_vec T → ι → F =>
      is_unit_of_is_unit_submodule (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, depends_on_single_coord fun x : bool_vec T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => depends_on_single_coord.G_base_variable _
  have : Nonempty (bool_vec T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine complexity_monotone_extension (sum_over_auxiliary_low_complexity (product_shift_low_complexity (measurable_and (measurable_and (fiber_card (fun j => (ha j).multi_poly_index_map fun i => (0, .inl i)) (v 0 0))
    (measurable_forall fun i : Fin T => linear_combination_witness _ (v 0 i.castSucc) (v (mem_and_inv_mem_implies_reduction_nonzero T i) i.castSucc) (v 0 i.succ) (depends_on_single_coord.const 0)))
    (h_sum_indicator_eq.lexicographic_order_comparison _ (v 0 (.last T)) (fun k => depends_on_single_coord.const (inv_fun_decode (2 * T + 1) σ k)) (depends_on_single_coord.const 1) (depends_on_single_coord.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, partial_sum_count (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := partial_sum_count_bound (fun g => (wt_le_pow _).trans left_kernel_of_one_minus_eps) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_ite_eq_ite_all, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, encode_decode_roundtrip_combinatorics hσ,
    ← le_iff_lt_or_eq]
  refine (h_sum_indicator_eq.sum_ite_eq_left (fun g p => inv_fun_decode _ (partial_sum_count (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← recursive_characterization_of_operator (c := fun g => wt (a (x g))) fun g i => fin_function_fin_equiv_combinatorics fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (encode_injective_circuit_complexity_encoding_2 (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact encode_decode_roundtrip_combinatorics (hlt i g)
  · rintro rfl
    simp only [encode_decode_roundtrip_combinatorics (hlt _ _)]
    simp only [Fin.val_last, sum_expansion_of_operator, forall_const]

lemma probabilistic_bound_universal_sigma {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) (σ : ℕ) (left_kernel_of_one_minus_eps : card J ≤ 2 ^ T) :
    expressible_by_small_shifted_circuit (100 * (card J + (T + 1) ^ 2)) fun x : bool_vec T → ι → F => is_unit_of_is_unit_submodule (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact probabilistic_bound_with_sigma_constraint ha h left_kernel_of_one_minus_eps
  refine complexity_monotone_extension (frobenius_power_apply.loc constant_one_is_low_complexity) le_rfl fun x => ?_
  rw [prod_const_one, indicator_of_true]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (wt_le_pow _).trans left_kernel_of_one_minus_eps
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end size_bound_class
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
