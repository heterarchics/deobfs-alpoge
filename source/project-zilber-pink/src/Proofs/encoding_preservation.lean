module
public import Proofs.counting_partial_assignment
import Proofs.circuit_complexity_encoding_8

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

variable {J : Type} [Fintype J] {n : ℕ}

def monotone_consistency {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma exists_permutation_with_encoding {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, monotone_consistency e fun s => c (σ c s)) ∧
      expressible_by_small_circuit (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        lift_equiv (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  classical
  let period_domain_implies_product_expansion : Fin (card C) → C := (Fintype.equivFin C).symm
  let key : (J → C → F) → Fin (n + 1) → ℕ := fun c q => approx_norm fun i => c (e.symm q) (period_domain_implies_product_expansion i)
  refine ⟨fun c => (e.trans (Tuple.sort (key c))).trans e.symm, fun c => ?_, ?_⟩
  · intro s s' s'' h1 h2 h3
    simp only [Equiv.trans_apply] at h3 ⊢
    have hm := Tuple.monotone_sort (key c)
    have a1 := hm h1
    have a2 := hm h2
    simp only [Function.comp_apply] at a1 a2
    have a3 : key c (Tuple.sort (key c) (e s)) = key c (Tuple.sort (key c) (e s'')) := by
      simp only [key, h3]
    have a_le_t_minus_invR_times_J_with_Q : key c (Tuple.sort (key c) (e s')) = key c (Tuple.sort (key c) (e s)) := by
      have bound_iterated : key c (Tuple.sort (key c) (e s)) ≤ key c (Tuple.sort (key c) (e s')) := a1
      have k_leq_R_bound : key c (Tuple.sort (key c) (e s')) ≤ key c (Tuple.sort (key c) (e s'')) := a2
      omega
    have := encoding_injective_combinatorics a_le_t_minus_invR_times_J_with_Q
    funext t
    simpa [period_domain_implies_product_expansion] using congrFun this (Fintype.equivFin C t)
  · obtain ⟨L, r, hr, hL, hS⟩ := existence_of_decomposition_circuit_complexity_encoding (τ := T) period_domain_implies_product_expansion hn
    have hP := complexity_bound_N_b (J := Bool × Fin (n + 1)) (hensel_lift_structure := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1)
      (b := 8 * (T + 1)) (by simp) (by rw [pow_succ]; omega) (by simp; omega)
    have h1 := reindex_preserves_measure (measurable_sum_elim (B := Fin (n + 1) × Fin T) (expressible_by_small_circuit.mul hL (expressible_by_small_circuit.comp hP hr)))
      fun q : Bool × Fin (n + 1) × C => (q.1, e.symm q.2.1, q.2.2)
    refine expressible_by_small_circuit.mono h1 ?_ fun x => ?_
    · simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left n hC
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (n * T * T), Nat.zero_le (n * T * T * T), Nat.zero_le (T * T * T)]
    · rw [← hS]
      unfold gray_code_binary_enumeration
      congr 1
      apply propext
      constructor
      · intro H s t
        simpa using H (e s) t
      · intro H p t
        simpa using H (e.symm p) t

variable {J' Kv : Type} {b s s' : ℕ} {good_function_structure_probabilistic_independence_bounds : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma encoding_simulation_property.group_action_fixes_z [Nonempty J] (h : encoding_simulation_property Kv s good_function_structure_probabilistic_independence_bounds φ) (k : J → Option (Fin b) → F) :
    approximation_condition_torus_fourier_theta_series Kv s (good_function_structure_probabilistic_independence_bounds k) (φ k) := by
  obtain ⟨i⟩ : Nonempty ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv)) := ⟨(.inl (Classical.arbitrary J), .inl none)⟩
  unfold encoding_simulation_property at h
  refine expressible_by_small_circuit.mono (expressible_by_small_circuit.comp h (g := fun x => Sum.elim x fun q => k q.1 q.2) ?_) le_rfl fun x => rfl
  rintro (j | q)
  · exact ⟨j, id, fun x => rfl⟩
  · exact ⟨i, fun _ => k q.1 q.2, fun x => rfl⟩

lemma encoding_simulation_property.sorted (h : encoding_simulation_property Kv s good_function_structure_probabilistic_independence_bounds φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : expressible_by_small_circuit s' fun x : Bool × J × Option (Fin b) → F =>
      lift_equiv (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    approximation_condition_torus_fourier_theta_series Kv (card J * (b + 1) + (s' + s)) (fun c => good_function_structure_probabilistic_independence_bounds (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  classical
  unfold encoding_simulation_property at h
  unfold approximation_condition_torus_fourier_theta_series
  have h1 : expressible_by_small_circuit s' fun y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
      lift_equiv (∀ s t, y (.inr (s, t)) = y (.inl (.inl (σ (fun a t => y (.inl (.inl a, .inl t))) s), .inl t))) :=
    reindex_preserves_measure h' (fun
      | (true, s, t) => .inr (s, t)
      | (false, a, t) => .inl (.inl a, .inl t) :
      Bool × J × Option (Fin b) → (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b))
  have e : Fintype.card (J × Option (Fin b)) = card J * (b + 1) := by simp
  rw [← e]
  refine sum_elimination_measure (conjunction_measure_additive h1 h)
    (fun x q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2)) fun x sign_form => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨H1, H2⟩
    obtain rfl : sign_form = fun q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2) :=
      funext fun q => H1 q.1 q.2
    exact ⟨rfl, H2⟩
  · rintro ⟨rfl, H2⟩
    exact ⟨fun _ _ => rfl, H2⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
