module
public import Proofs.coloring_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace multiround_protocol_coloring

def local_cost {T : ℕ} {Q : Type} [Fintype Q] (S : bool_vec T × Q → F) (g : bool_vec T) : ℕ := wt fun q => S (g, q)

lemma sum_equals_weight {T : ℕ} {Q : Type} [Fintype Q] (S : bool_vec T × Q → F) : ∑ g, local_cost S g = wt S := by
  simp only [local_cost, wt, Finset.card_filter]
  exact (Fintype.sum_prod_type (f := fun p : bool_vec T × Q => if S p = 1 then (1 : ℕ) else 0)).symm

lemma ceiling_of_t_to_seventh (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : bool_vec T₁ → bool_vec T) (ι₂ : bool_vec T₂ → bool_vec T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : bool_vec T → ℕ) (g : bool_vec T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  have hT : T / 2 + (T - T / 2) = T := by omega
  let σ : Fin (T / 2) ⊕ Fin (T - T / 2) ≃ Fin T := finSumFinEquiv.trans (finCongr hT)
  let Φ : bool_vec (T - T / 2) × bool_vec (T / 2) ≃ bool_vec T := (Equiv.prodComm _ _).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (σ.arrowCongr (Equiv.refl _)))
  refine ⟨T / 2, T - T / 2, fun d i => Sum.elim d (0 : Fin (T - T / 2) → ZMod 2) (σ.symm i),
    fun e i => Sum.elim (0 : Fin (T / 2) → ZMod 2) e (σ.symm i),
    by omega, by omega, hT, fun n g => ?_⟩
  calc _ 
      = ∑ p, n (g - Φ p) := by
        rw [Fintype.sum_prod_type]
        refine Fintype.sum_congr _ _ fun e => Fintype.sum_congr _ _ fun d => congrArg n ?_
        ext i
        rcases h : σ.symm i with j | j <;> simp [Φ, h]
    _ = ∑ x, n (g - x) := Φ.sum_comp fun x => n (g - x)
    _ = ∑ g, n g := (Equiv.subLeft g).sum_comp n

variable [Val]

theorem iterate_next : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : bool_vec t → bool_vec T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (bool_vec T × Q → F) → Prop) (ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      multiround_protocol_group (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * local_cost (exists_structure_with_range_property S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, local_cost S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, hc, exists_integer_valued_element_sharing_kernel⟩ := lift_to_QD
  refine ⟨c, hc, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have hD : card (bool_vec t) = 2 ^ t := by simp [cone_color_count.bool_vec]
  obtain ⟨P, _, ν, col, hP, row_op_closed, hcol⟩ := exists_integer_valued_element_sharing_kernel Q Kv (bool_vec t) j a k hQ hk (by rw [hD]; exact ht)
  have hC := row_op_closed.shift (T := T) fun p => ι (col p)
  refine ⟨P, inferInstance, fun _ => ∀ _ : bool_vec T, True, shift ν fun p => ι (col p), hP, fun S g => trivial, hC,
    fun S g => ?_⟩
  have hw := shift_weight_bound col ι (hC.1 S fun _ => trivial) g
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [Finset.mul_sum]
  calc _ ≤ ∑ d : bool_vec t, c * (j + 1) * (2 * local_cost S (g - ι d) + a) :=
        Finset.sum_le_sum fun d _ => by rw [← hD]; exact hcol _ d
    _ = c * (j + 1) * (2 * ∑ d, local_cost S (g - ι d) + 2 ^ t * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hD,
          smul_eq_mul]

omit [Val] in
lemma recursive_bound_n2 {T T₁ T₂ b a a' w : ℕ} {ι₁ : bool_vec T₁ → bool_vec T} {ι₂ : bool_vec T₂ → bool_vec T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : bool_vec T → ℕ} (g : bool_vec T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have hcard : Fintype.card (bool_vec T₂) = 2 ^ T₂ := by simp [cone_color_count.bool_vec]
  have hP : (2 : ℕ) ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have hsum : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (2 * w + 2 ^ T * a) := by
    rw [Finset.mul_sum]
    calc ∑ e, 2 ^ T₁ * n₁ (g - ι₂ e) ≤ ∑ e, b * (2 * ∑ d, n₀ (g - ι₂ e - ι₁ d) + 2 ^ T₁ * a) :=
          Finset.sum_le_sum fun e _ => h₁ _
      _ = b * (2 * w + 2 ^ T * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
          hcard, smul_eq_mul, hP]
        ring
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ T)
  calc 2 ^ T * n₂ g ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := by
        rw [hP, mul_assoc]; exact Nat.mul_le_mul_left _ h₂
    _ = 2 * b * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + b * b * a * 2 ^ T := by rw [hP]; ring
    _ ≤ 2 * b * (b * (2 * w + 2 ^ T * a)) + b * b * a * 2 ^ T := Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _
    _ ≤ 2 * b * (b * (2 * (2 * a' * 2 ^ T) + 2 ^ T * a')) + b * b * a' * 2 ^ T := by gcongr
    _ = 2 ^ T * (11 * b ^ 2 * a') := by ring

end multiround_protocol_coloring
end
end entropy_decomposition_determinant.circuit_complexity_encoding
