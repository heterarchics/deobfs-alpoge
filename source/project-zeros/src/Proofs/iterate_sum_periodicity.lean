module
public import Proofs.weight_encoding_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
namespace bounded_complexity_framework
variable {T : ℕ}

def stdBasis_x (T i : ℕ) : bool_vec T := fun j => if j.1 = i then 1 else 0

lemma involution_adds_zero (i : ℕ) : stdBasis_x T i + stdBasis_x T i = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero _

def partial_sum_count (c : bool_vec T → ℕ) : ℕ → bool_vec T → ℕ
  | 0, g => c g
  | i + 1, g => partial_sum_count c i g + partial_sum_count c i (g + stdBasis_x T i)

variable {c : bool_vec T → ℕ} {m : ℕ}

lemma iterate_bound_by_pow (h : ∀ g, c g ≤ m) : ∀ i g, partial_sum_count c i g ≤ 2 ^ i * m
  | 0, g => by simpa [partial_sum_count] using h g
  | i + 1, g => by
    rw [partial_sum_count, pow_succ, mul_right_comm, mul_two]
    exact add_le_add (iterate_bound_by_pow h i g) (iterate_bound_by_pow h i _)

lemma iterate_sum_formula : ∀ i, ∑ g, partial_sum_count c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [partial_sum_count]
  | i + 1 => by
    simp only [partial_sum_count, sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (stdBasis_x T i)) (fun x => partial_sum_count c i (x + stdBasis_x T i)) (partial_sum_count c i)
      fun _ => rfl, iterate_sum_formula i]
    ring

lemma iterate_periodic_shift : ∀ i j, j < i → ∀ g, partial_sum_count c i (g + stdBasis_x T j) = partial_sum_count c i g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h, g => by
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [partial_sum_count, partial_sum_count, add_assoc, involution_adds_zero, add_zero, add_comm]
    · rw [partial_sum_count, partial_sum_count, iterate_periodic_shift i j h, add_right_comm, iterate_periodic_shift i j h]

lemma c_constant_under_periodicity (h : ∀ j < T, ∀ g, c (g + stdBasis_x T j) = c g) (g) : c g = c 0 := by
  have hu (i : Fin T) : Pi.single i 1 = stdBasis_x T i := by
    funext j
    simp [stdBasis_x, Pi.single_apply, Fin.ext_iff, eq_comm]
  have := @additive_shift_invariant Val.sub_base_case T (fun g => of_submodule (c g = c 0)) (fun g i => by
    simp only [hu, h i i.2]) g
  simpa [of_submodule] using this

lemma iterate_T_equals_sum (g) : partial_sum_count c T g = ∑ g, c g := by
  have hc := c_constant_under_periodicity (c := partial_sum_count c T) (fun j hj g => iterate_periodic_shift T j hj g)
  have := iterate_sum_formula (c := c) T
  simp only [hc, sum_const, card_univ, smul_eq_mul] at this
  rw [hc]
  simpa [bool_vec] using this

lemma iterate_recursive_characterization (r : bool_vec T → Fin (T + 1) → ℕ) : (∀ g i, r g i = partial_sum_count c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + stdBasis_x T i) i.castSucc := by
  refine ⟨fun h g => ⟨by simp [h, partial_sum_count], fun i => by simp [h, partial_sum_count]⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => simpa [partial_sum_count] using (h g).1
  | succ i ih => rw [(h g).2 i, ih, ih]; simp [partial_sum_count]

variable [Val] {ι J : Type} [Fintype J]

lemma weight_bound_with_sigma {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ T) : expressible_by_small_shifted_circuit (100 * (card J + (T + 1) ^ 2)) fun x : bool_vec T → ι → F =>
      of_submodule (∑ g, wt (a (x g)) ≤ σ) := by
  set w := 2 * T + 1 with hw
  let B := Fin (T + 1) × Fin w
  let R (y : bool_vec T × (ι ⊕ B) → F) (h : bool_vec T) (i : Fin (T + 1)) : Fin w → F := fun k => y (h, .inr (i, k))
  have : Nonempty (bool_vec T × (ι ⊕ B)) := ⟨(0, .inr (0, 0))⟩
  have hR (h i) : ∀ k, depends_on_single_coord fun y : bool_vec T × (ι ⊕ B) → F => R y h i k := fun k => ⟨(h, .inr (i, k)), id, fun _ => rfl⟩
  have hK (v : F) : depends_on_single_coord fun _ : bool_vec T × (ι ⊕ B) → F => v := ⟨(0, .inr (0, 0)), fun _ => v, fun _ => rfl⟩
  have ha' (j) : depends_on_single_coord fun y : bool_vec T × (ι ⊕ B) → F => a (fun i => y (0, .inl i)) j := by
    obtain ⟨i, φ, e⟩ := ha j
    exact ⟨(0, .inl i), φ, fun y => e _⟩
  have h1 := fiber_card (a := fun y : bool_vec T × (ι ⊕ B) → F => a (fun i => y (0, .inl i))) ha' (hR 0 0)
  have h2 := universal_quantifier_measure_bound (p := fun (i : Fin T) (y : bool_vec T × (ι ⊕ B) → F) =>
      fin_function_fin_equiv_combinatorics (R y 0 i.succ) = fin_function_fin_equiv_combinatorics (R y 0 i.castSucc) + fin_function_fin_equiv_combinatorics (R y (stdBasis_x T i) i.castSucc) + (0 : F).val)
    fun i => field_element_equality_decoding w (hR 0 i.castSucc) (hR (stdBasis_x T i) i.castSucc) (hR 0 i.succ) (hK 0)
  have h3 := h_sum_indicator_eq.vector_comparison_complexity w (a := fun y => R y 0 (Fin.last T)) (b := fun _ => inv_fun_decode w σ)
    (hR 0 (Fin.last T)) (fun i => hK (inv_fun_decode w σ i)) (hK 1) (hK 1)
  have hS := approx_sum_type_extend (B := B) (approx_product_shift (T := T) (conjunction_measure_additive h1 (conjunction_measure_additive h2 h3)))
  refine approx_monotone_increasing hS ?_ fun x => ?_
  · simp only [B, Fintype.card_prod, Fintype.card_fin, w]
    nlinarith
  · simp only [indicator_prod_eq_forall, R, Sum.elim_inr, Sum.elim_inl, add_zero, ZMod.val_zero, true_iff, and_true,
      binary_inverse_left hσ]
    set c : bool_vec T → ℕ := fun g => wt (a (x g)) with hc
    have hf (i : Fin (T + 1)) (g) : partial_sum_count c i g < 2 ^ w := by
      refine (iterate_bound_by_pow (m := card J) (fun g => wt_le_card_weight_encoding_bounds _) i g).trans_lt ?_
      calc 2 ^ (i : ℕ) * card J ≤ 2 ^ T * 2 ^ T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 i.2)) left_kernel_of_one_minus_eps
        _ < 2 ^ w := by rw [← pow_add, hw]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    symm
    refine h_sum_indicator_eq.indicator_delta_left (fun g (p : B) => inv_fun_decode w (partial_sum_count c p.1 g) p.2) fun b => ⟨fun H => ?_, ?_⟩
    · have hr := (iterate_recursive_characterization (c := c) fun g i => fin_function_fin_equiv_combinatorics fun k => b g (i, k)).2
        fun g => ⟨(H g).1, fun i => (H g).2.1 i⟩
      refine ⟨funext fun g => funext fun p => congrFun (encode_injective_circuit_complexity_encoding_4 (hr g p.1)) p.2, ?_⟩
      have := (H 0).2.2
      rw [hr, Fin.val_last, iterate_T_equals_sum] at this
      exact le_iff_lt_or_eq.2 this
    · rintro ⟨rfl, hs⟩ g
      have hr (g) (i : Fin (T + 1)) : fin_function_fin_equiv_combinatorics (inv_fun_decode w (partial_sum_count c i g)) = partial_sum_count c i g := binary_inverse_left (hf i g)
      have e := (iterate_recursive_characterization _).1 hr g
      have hl : fin_function_fin_equiv_combinatorics (inv_fun_decode w (partial_sum_count c T g)) ≤ σ := (hr g (Fin.last T)).trans_le (by rw [Fin.val_last, iterate_T_equals_sum]; exact hs)
      exact ⟨e.1, e.2, Nat.lt_or_eq_of_le hl⟩

lemma sum_of_ratios_bound {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) (σ : ℕ) (left_kernel_of_one_minus_eps : card J ≤ 2 ^ T) :
    expressible_by_small_shifted_circuit (100 * (card J + (T + 1) ^ 2)) fun x : bool_vec T → ι → F => of_submodule (∑ g, wt (a (x g)) ≤ σ) := by
  by_cases hσ : σ < 2 ^ (2 * T + 1)
  · exact weight_bound_with_sigma ha hσ left_kernel_of_one_minus_eps
  refine approx_monotone_increasing (approx_product_shift (T := T) (constant_one_complexity (ι := bool_vec T × ι) (s := 100 * (card J + (T + 1) ^ 2))))
    le_rfl fun x => ?_
  rw [prod_const_one, positive_eq_one]
  calc ∑ g, wt (a (x g)) ≤ ∑ _g : bool_vec T, card J := sum_le_sum fun g _ => wt_le_card_weight_encoding_bounds _
    _ = 2 ^ T * card J := by simp [bool_vec]
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ left_kernel_of_one_minus_eps
    _ ≤ σ := by rw [← pow_add]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans (not_lt.1 hσ)

end bounded_complexity_framework
end
end entropy_decomposition_determinant.circuit_complexity_encoding
