module
public import Proofs.fiber_count_smoothing

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def main_arithmetic_geometry_results (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → approx_norm (fun t => c o (some t)) < B

lemma main_arithmetic_geometry_results.compose_choice {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : main_arithmetic_geometry_results B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : injective_on_some Ψ) : main_arithmetic_geometry_results B (compose_choice Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := preimage_exists_for_nonzero_evaluation ho
  rw [evaluation_at_matching_input hΨ c e] at ho ⊢
  exact h o' ho

lemma card_invariance_under_equiv (σ : J ≃ J) (p : J → Prop) : small_nats_distinct_mod_p_private (fun s => p (σ s)) = small_nats_distinct_mod_p_private p := by
  unfold small_nats_distinct_mod_p_private
  exact Finset.card_equiv σ (by simp)

lemma sum_of_slices_equals_total_card {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, small_nats_distinct_mod_p_private (fun a => p (g, a)) = small_nats_distinct_mod_p_private p := by
  simp only [small_nats_distinct_mod_p_private, Finset.card_filter, Fintype.sum_prod_type]

def encode_pair_to_function {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := multiplicative_action_instance (inv_fun_decode b s.1)

lemma pigeonhole_lower_bound_on_fiber {π : ℕ} {γ : Fin b → F} (h : approx_norm γ < B) :
    π ≤ small_nats_distinct_mod_p_private fun s : Fin B × Fin π => encode_pair_to_function b s = multiplicative_action_instance γ := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin π)))
    (t := {s : Fin B × Fin π | encode_pair_to_function b s = multiplicative_action_instance γ}) (fun p => ((⟨approx_norm γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrArg multiplicative_action_instance (encode_injective_circuit_complexity_encoding_4 rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [small_nats_distinct_mod_p_private] using this

lemma left_invertible_matrix_injective {γ γ' : Fin b → F} (h : multiplicative_action_instance γ = multiplicative_action_instance γ') : γ = γ' := by
  funext t
  simpa [multiplicative_action_instance] using congrFun h (some t)

section
variable {good_function_structure_probabilistic_independence_bounds : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def quantize_step (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → bool_vec T) (c : bool_vec T × J → Option (Fin b) → F) :
    bool_vec T × J → Option (bool_vec T × (J ⊕ J')) :=
  eq_on_X_from_aeq d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma shifted_transform_nonzero {k : bool_vec T → J → Option (Fin b) → F} {c : bool_vec T × J → Option (Fin b) → F}
    {φ : bool_vec T → J → Option (J ⊕ J')} (h : ∀ g, row_op_closed_property (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → bool_vec T)
    (o : bool_vec T × J) (e : c o none = 1) : eq_on_X_from_aeq d φ o ≠ none := by
  simpa [eq_on_X_from_aeq] using (h o.1).total o.2 e

lemma shifted_map_properties (h1 : ∀ k c, bounded_key_counting_property B q k c → good_function_structure_probabilistic_independence_bounds k c) (h2 : ∀ k c, good_function_structure_probabilistic_independence_bounds k c → row_op_closed_property k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, monotone_consistency e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → bool_vec T)
    {c : bool_vec T × J → Option (Fin b) → F} (hc : main_arithmetic_geometry_results B c) :
    (∀ g, good_function_structure_probabilistic_independence_bounds (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ injective_on_some (quantize_step φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → quantize_step φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * small_nats_distinct_mod_p_private (fun s => compose_choice (quantize_step φ σ (shift e m ι) c) c (g, s) = multiplicative_action_instance γ) ≤
      ∑ j ∈ range m, small_nats_distinct_mod_p_private (fun a => c (g - ι j, a) = multiplicative_action_instance γ) + m * m := by
  have hg : ∀ g, good_function_structure_probabilistic_independence_bounds (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by dsimp only; rw [card_invariance_under_equiv (σ fun a => c (g, a)) (fun a => c (g, a) = multiplicative_action_instance γ)]; omega⟩
  have alg_hom_result := fun g => h2 _ _ (hg g)
  refine ⟨hg, injective_on_some.eq_on_X_from_aeq fun g => (alg_hom_result g).inj, fun o => shifted_transform_nonzero alg_hom_result _ o, fun γ g => ?_⟩
  have := shifted_fiber_count_bound e hm ι c _ _ alg_hom_result (fun g => hσ fun a => c (g, a)) γ g
  rwa [Finset.sum_congr rfl fun j _ => card_invariance_under_equiv (σ fun a => c (g - ι j, a)) (fun a => c (g - ι j, a) = multiplicative_action_instance γ)] at this
end

abbrev main_conjunction_structure (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem scaled_cardinality {c₁ : ℕ} (hM : circuit_assignment_counting_property c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (bool_vec T × Fin B × Fin π → Option (Fin b) → F) → bool_vec T × Fin B × Fin π →
        Option (bool_vec T × main_conjunction_structure (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : bool_vec T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | approx_norm (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, approx_norm (k o) < B) → good_function_structure_probabilistic_independence_bounds (fun o => multiplicative_action_instance (k o)) ∧ injective_on_some (Ψ fun o => multiplicative_action_instance (k o)) ∧
          (∀ o, Ψ (fun o => multiplicative_action_instance (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => multiplicative_action_instance (k o)) o = some (g, .inl (.inl (.inl s))) → approx_norm (k o) = s.1) ∧
      parametric_solver_property (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) good_function_structure_probabilistic_independence_bounds Ψ := by
  obtain ⟨c₀, hc₀⟩ := iterate_next hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB h_extra_bound_2 h_ball_bound_3 h_q_exists h_finset_property => ?_⟩
  have hp2 : 1 ≤ 2 ^ (T / 2 + 3) := Nat.one_le_two_pow
  have h_extra_44 : q ≤ B * π := le_trans (by
    calc q = q * 1 * 1 := by ring
      _ ≤ q * B * 2 ^ (T / 2 + 3) := by gcongr; omega) h_q_exists
  have cumulative_implication_4 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, good_function_structure_probabilistic_independence_bounds, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using h_extra_44) (by simpa using h_finset_property) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, by rcases Nat.eq_zero_or_pos π with h | h <;> simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, map_prod_eq_finprod⟩ := exists_permutation_with_encoding (C := Option (Fin b)) e (T := T) (hn ▸ h_finset_property) (by simpa using h_ball_bound_3)
  obtain ⟨ι₁, ι₂, hι⟩ := existence_of_injective_pair_of_sequences (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := ((hst.sorted map_prod_eq_finprod).eq_on_X_from_aeq (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → bool_vec T))
  have hB' := ((hst.sorted map_prod_eq_finprod).eq_on_X_from_aeq (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → bool_vec T))
  have hC := (hst.group_action_fixes_z (encode_pair_to_function (π := π) b)).eq_on_X_from_aeq (0 : _ ⊕ J' → bool_vec T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.swap_sum_components (hB'.swap_sum_components hC)).mono ?_⟩
  · intro k fiber_count_indexed hk
    set c0 : bool_vec T × (Fin B × Fin π) → Option (Fin b) → F := fun o => multiplicative_action_instance (k o) with hc0
    have l_pos : main_arithmetic_geometry_results B c0 := fun o _ => hk o
    obtain ⟨g1, p1, t1, n1⟩ := shifted_map_properties h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ l_pos
    have complexification_tensor_lift_2 := l_pos.compose_choice p1
    obtain ⟨g2, p2, t2, shift_two⟩ := shifted_map_properties h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ complexification_tensor_lift_2
    have hL2 := complexification_tensor_lift_2.compose_choice p2
    set c1 := compose_choice (quantize_step φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := compose_choice (quantize_step φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with norm_inv_two_complex_le_one
    have z_sub_x_ne_zero : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have a1 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2) * 2 :=
        (Nat.pow_le_pow_right (by norm_num) (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ _ _)
      have a2 : 2 ^ (T / 2 + 3) = 2 ^ (T / 2) * 8 := by rw [pow_add]; norm_num
      have a3 := Nat.one_le_two_pow (n := T / 2)
      omega
    have eta2_over_eta3_cubed : ∀ g, good_function_structure_probabilistic_independence_bounds (encode_pair_to_function b) fun a => c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a => hL2 (g, a), fun γ hγ => ?_⟩
      have hsum : ∑ g, small_nats_distinct_mod_p_private (fun a => c0 (g, a) = multiplicative_action_instance γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [sum_of_slices_equals_total_card (fun o => c0 o = multiplicative_action_instance γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (Finset.card_le_card ?_) (fiber_count_indexed ⟨approx_norm γ, hγ⟩)
        intro o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => congrArg approx_norm (left_invertible_matrix_injective h)
      have h_sub_ne_zero := two_stage_smoothing_bound (by positivity) (by positivity) ι₁ ι₂ hι (fun g => small_nats_distinct_mod_p_private fun a => c0 (g, a) = multiplicative_action_instance γ)
        (fun g => small_nats_distinct_mod_p_private fun a => c1 (g, a) = multiplicative_action_instance γ) (fun g => small_nats_distinct_mod_p_private fun a => c2 (g, a) = multiplicative_action_instance γ) hsum (fun g => n1 γ g)
        (fun g => shift_two γ g) g
      have hP := pigeonhole_lower_bound_on_fiber (π := π) hγ
      simp only [Fintype.card_prod, Fintype.card_fin]
      have matrix_right_inverse := Nat.mul_le_mul_left q h_sub_ne_zero
      have matrix_left_inverse := Nat.mul_le_mul_left q hP
      have unit_shift_lemma := Nat.mul_le_mul_left q z_sub_x_ne_zero
      have pair_four_eq_neg_2 : q * 2 ^ (T / 2 + 3) ≤ q * B * 2 ^ (T / 2 + 3) := by
        rw [mul_comm q B, mul_assoc]; exact Nat.le_mul_of_pos_left _ hB
      exact (matrix_right_inverse.trans_eq (by ring : q * (π + 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2)) =
        q * π + q * (1 + 2 ^ (T    / 2) + 2 ^ (T - T / 2)))).trans (add_le_add matrix_left_inverse ((unit_shift_lemma.trans pair_four_eq_neg_2).trans h_q_exists))
    have hM3 := fun g => h2 _ _ (eta2_over_eta3_cubed g)
    refine ⟨⟨g1, g2, eta2_over_eta3_cubed⟩, injective_on_some.swap_sum_components p1 (injective_on_some.swap_sum_components p2 (injective_on_some.eq_on_X_from_aeq fun g => (hM3 g).inj)), fun o => ?_, fun o g s h => ?_⟩
    · refine ne_none (t1 o rfl) fun p hp => ne_none (t2 p ?_) fun p' hp' => shifted_transform_nonzero hM3 0 p' ?_
      · rw [hc1, evaluation_at_matching_input p1 c0 hp]; rfl
      · rw [norm_inv_two_complex_le_one, evaluation_at_matching_input p2 c1 hp', hc1, evaluation_at_matching_input p1 c0 hp]; rfl
    · rw [inl_iff_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      rw [inl_iff_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      rw [weierstrass_p_global_equality] at h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = encode_pair_to_function b s at hk'
      rw [norm_inv_two_complex_le_one, evaluation_at_matching_input p2 c1 hp', hc1, evaluation_at_matching_input p1 c0 hp] at hk'
      rw [left_invertible_matrix_injective hk', binary_inverse_left (s.1.isLt.trans_le h_extra_bound_2)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have matrix_right_inverse : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have matrix_left_inverse : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have unit_shift_lemma : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at matrix_right_inverse matrix_left_inverse unit_shift_lemma ⊢
    generalize (T + 1) ^ 4 = Y at matrix_right_inverse matrix_left_inverse unit_shift_lemma ⊢
    generalize (T + 1) ^ 3 = Z at matrix_right_inverse matrix_left_inverse unit_shift_lemma ⊢
    generalize q ^ 2 = Q at matrix_right_inverse matrix_left_inverse unit_shift_lemma ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
