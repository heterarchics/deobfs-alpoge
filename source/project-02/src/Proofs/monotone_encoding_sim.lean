module

public import Proofs.counting_partial_assignment
import Proofs.sign_involution_complexity

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J : Type} [Fintype J] {n : ℕ}

def monotone_consistency {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma symmetry_with_encoding_exists {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, monotone_consistency e fun s => c (σ c s)) ∧
      expressible_by_small_circuit (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        is_unit_of_is_unit_submodule (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let span_decomposition_modular := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => fin_function_fin_equiv_combinatorics fun i => c (e.symm p) (span_decomposition_modular i)
  obtain ⟨L, r, h1, h2, h3⟩ := decompose_sorted_symmetry_without_nonvanishing (n := n) span_decomposition_modular hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => fin_function_fin_equiv_combinatorics fun i => r (span_decomposition_modular i)) k
    have := encode_injective_combinatorics (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (span_decomposition_modular.surjective.forall.2 (congrFun this))
  have h4 := complexity_bound_via_parameters_circuit_complexity_encoding (J := Bool × Fin (n + 1)) (coproduct_type := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : expressible_by_small_circuit _ (gray_code_binary_enumeration (n := n + 1) span_decomposition_modular) := measurable_congr_circuit_complexity_encoding (measurable_sum_elim (h2.mul (h4.comp h1))) h3
  refine (measurable_precompose h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => prop_to_field_indicator_iff ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have a_le_t_minus_invR_times_J_with_Q : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have ackermann_bound_by_A := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {good_function_structure_probabilistic_independence_bounds : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma encoding_simulation_property.greedy_fix [Nonempty J] (h : encoding_simulation_property Kv s good_function_structure_probabilistic_independence_bounds φ) (k : J → Option (Fin b) → F) :
    single_solver_property Kv s (good_function_structure_probabilistic_independence_bounds k) (φ k) :=
  expressible_by_small_circuit.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [depends_on_single_coord.block_to_move _, depends_on_single_coord.const _])

lemma encoding_simulation_property.sorted (h : encoding_simulation_property Kv s good_function_structure_probabilistic_independence_bounds φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : expressible_by_small_circuit s' fun x : Bool × J × Option (Fin b) → F =>
      is_unit_of_is_unit_submodule (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    single_solver_property Kv (card J * (b + 1) + (s' + s)) (fun c => good_function_structure_probabilistic_independence_bounds (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => depends_on_single_coord.block_to_move _
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
