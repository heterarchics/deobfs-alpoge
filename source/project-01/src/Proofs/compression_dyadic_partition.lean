module

public import Proofs.balanced_coloring_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace multiround_protocol_coloring

def local_cost {T : ℕ} {Q : Type} [Fintype Q] (S : bool_vec T × Q → F) (g : bool_vec T) : ℕ := wt fun q => S (g, q)

lemma slice_weight_sum_total {T : ℕ} {Q : Type} [Fintype Q] (S : bool_vec T × Q → F) : ∑ g, local_cost S g = wt S := by
  simp only [local_cost, wt, card_filter, Fintype.sum_prod_type]

lemma exists_dyadic_partition (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : bool_vec T₁ → bool_vec T) (ι₂ : bool_vec T₂ → bool_vec T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : bool_vec T → ℕ) (g : bool_vec T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ : ∃ T₁ T₂, T₁ ≤ T / 2 + 1 ∧ T₂ ≤ T / 2 + 1 ∧ T = T₁ + T₂ :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  refine ⟨T₁, T₂, (Fin.append · 0), Fin.append 0, h₁, h₂, rfl, fun n g => ?_⟩
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Fin.appendEquiv T₁ T₂).trans (Equiv.subLeft g)) _ _ fun p =>
    congrArg n (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [Fin.appendEquiv]

variable [Val]

theorem iterate_next : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : bool_vec t → bool_vec T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (bool_vec T × Q → F) → Prop) (ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      multiround_protocol_group (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * local_cost (indicator_weighted_sum_circuit_complexity_encoding S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, local_cost S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, c0, hc⟩ := lift_to_QD
  refine ⟨c, c0, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have bound_card_product_function_space : card (bool_vec t) = 2 ^ t := by simp
  obtain ⟨P, _, ν, col, hP, mv, homogeneous_independent_count_bound⟩ := hc Q Kv (bool_vec t) j a k hQ hk (bound_card_product_function_space ▸ ht)
  have cm := mv.shift fun p => ι (col p)
  refine ⟨P, inferInstance, _, _, hP, fun _ _ => trivial, cm, fun S g => ?_⟩
  refine (Nat.mul_le_mul_left _ (withtop_arith_shift_add col ι (cm.1 S fun _ => trivial) g)).trans ?_
  rw [mul_sum, ← bound_card_product_function_space]
  refine (sum_le_sum fun d _ => homogeneous_independent_count_bound (fun q => S (g - ι d, q)) d).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  rfl

omit [Val] in
lemma recursive_bound_step_multiround_protocol_coloring {T T₁ T₂ b a a' w : ℕ} {ι₁ : bool_vec T₁ → bool_vec T} {ι₂ : bool_vec T₂ → bool_vec T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : bool_vec T → ℕ} (g : bool_vec T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have e : 2 ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have h : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (5 * a' * 2 ^ T) := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => h₁ (g - ι₂ e)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, smul_eq_mul]
    have : card (bool_vec T₂) * (2 ^ T₁ * a) ≤ a' * 2 ^ T := by
      rw [e, show card (bool_vec T₂) = 2 ^ T₂ by simp]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ ha)
    exact Nat.mul_le_mul_left _ (by linarith)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2 ^ T * n₂ g = 2 ^ T₁ * (2 ^ T₂ * n₂ g) := by rw [e, mul_assoc]
    _ ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := Nat.mul_le_mul_left _ h₂
    _ = b * (2 * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + 2 ^ T * (b * a)) := by rw [e]; ring
    _ ≤ b * (2 * (b * (5 * a' * 2 ^ T)) + 2 ^ T * (b * a')) := by gcongr
    _ = _ := by ring

end multiround_protocol_coloring
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
