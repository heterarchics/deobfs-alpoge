module

public import Proofs.decision_tree_computability

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma computable_with_exp_bound.bounded_sum_extension (h : computable_with_exp_bound M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    computable_with_exp_bound (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
                              ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, d, hI, hν, hμ⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => inv_fun_decode _ (∑ j, f j (ν ω) fun b => ω (r j b)), fin_function_fin_equiv_combinatorics, by simp,
    fun ω => (encode_decode_roundtrip_combinatorics (hw _ _)).symm, ?_⟩
  have role_composition_with_sign_type := measurable_forall fun j : ι => low_degree_composition_bound (K := B ⊕ I ⊕ Fin (w + 1))
    (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => depends_on_single_coord.block_to_move _)
    fun u => ite_one_zero (fin_function_fin_equiv_combinatorics (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k := transcendental_extension_class_valuation_derivation_degree.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (measurable_precompose hμ (Sum.map Sum.inl id))
    (encode_group_function_constraint (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p := fun x v => fin_function_fin_equiv_combinatorics (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _) role_composition_with_sign_type
      (encode_sum_constraint (fun _ _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding k ?_) fun x => prop_to_field_indicator_iff ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    have h0 : 0 < 2 ^ card B := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, pow_add 2 (card B), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have hM : M ≤ 2 ^ card B * M := Nat.le_mul_of_pos_left _ h0
    have h5 : 2 ^ card B * (2 ^ card I * t) ≤ 2 ^ card B * M * t := by rw [mul_assoc]; gcongr
    generalize 2 ^ card B * (2 ^ card I * t) = u at *
    generalize 2 ^ card B * M = M' at *
    have h3 : t ≤ M' * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M' ≤ M' * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400 * _)]
    generalize M' * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ encode_decode_roundtrip_combinatorics (hw _ _), encode_injective_circuit_complexity_encoding_2⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}

lemma with_gamma_bound.bounded_complexity_composition (h : with_gamma_bound Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : cost_structure z c' ι) :
    with_gamma_bound Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  simp only [card_filter]
  have h0 : 0 < z ^ c' := pow_le_pow_of_le_sorting_network_permutation_bounds (c := 0) zero_le
  have k : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ 2 * z ^ c' := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  have k' : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ z ^ (2 + c') := k.trans (mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds 2) le_rfl)
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz.out _
  refine (computable_with_exp_bound.bounded_sum_extension h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z ^ c')) fun n b => ?_).mono
    (k'.trans (pow_le_pow_of_le_sorting_network_permutation_bounds (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (gamma_add_le le_rfl ((mul_le_pow_x (mul_le_pow_x (mul_le_pow_x (le_self_pow_sorting_network_permutation_bounds 400) (add_le_pow_succ hι (pow_le_pow_of_le_sorting_network_permutation_bounds (c := 0) le_rfl))) (mul_le_pow_x hB le_rfl)) k').trans
      gamma_weight_function_power_bound)).trans (gamma_monotone_bounded_approximation_arrays (by omega))

lemma with_gamma_bound.bounded_evaluation_bounded_approximation_arrays (r : B → R) : with_gamma_bound Γ (card B * 414 + 412) fun ω b => ω (r b) := with_gamma_bound.Sub_prod fun b => with_gamma_bound.complexity_eval (r b)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
