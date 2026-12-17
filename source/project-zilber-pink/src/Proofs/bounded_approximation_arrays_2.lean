module
public import Proofs.local_consistency_domain
public import Proofs.approximation_circuit_encoding
import Proofs.bounded_approx_arrays
import Proofs.complexity_degree_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def exists_bounded_array [Val] (D j : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (l s : ℕ) : Prop := ∃ A : assignment_family (boolean_formula l), local_consistency D j p A ∧
  ∀ row st side, matrix_transform_vanishing s (A row st side) ∧ ∀ a, central_idempotent_structure j (j + 1) (A row st side a) ∧ p_adic_norm_formula D (A row st side a) ≤ 2 ^ (2 * s)
def exists_group_bounded_array [Val] (D j : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : group_assignment_family (boolean_formula l) H G β ld, group_local_consistency D j p fl (· + q) A ∧
  ∀ st v, matrix_transform_vanishing s (A st v) ∧ ∀ a, central_idempotent_structure j (j + 1) (A st v a) ∧ p_adic_norm_formula D (A st v a) ≤ 2 ^ (2 * s)

theorem extend_3 [Val] {D j l s : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    exists_bounded_array D j p l (1000 * (s + 2 ^ l)) := by
  obtain ⟨A, hA, hW⟩ := main_existence_theorem_bounded_approximation_arrays_3 h
  exact ⟨A, hA, hW⟩

def phi_bounded_property {k d : ℕ} (g : Fin d → bool_vec k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.compatibility_condition_extension_data_boundedness j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → exists_group_bounded_array D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * theta_log_map (2 ^ l)⟩ l
      (K * 2 ^ l * theta_log_map (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem existence_of_approximation_data_bounded_approximation_arrays (h : spanning_set_decomposition_conjecture) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → bool_vec k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, phi_bounded_property g β ld K C C' b n φ := by
  obtain ⟨bounded_kernel_set, hR⟩ := h
  refine ⟨bounded_kernel_set + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, h_degree_eq_5, d_eq_g, hg, h_log_nonneg_24, n₀, b, hN⟩ := hR ν k₀
  obtain ⟨n₁, hn₁⟩ := complexity_degree_bounds.exists_threshold_exponential_bound b
  have hβ : 0 < β := lt_of_lt_of_le hd d_eq_g
  set K := complexity_degree_bounds.large_bound_formula (2 ^ k) d β ld with h_k_def_2
  have hK0 : 0 < K := by simp only [h_k_def_2, complexity_degree_bounds.large_bound_formula]; omega
  refine ⟨k, hk, d, g, β, ld, hd, h_degree_eq_5, hβ, by nlinarith, n₀ + n₁ + 2 * K, b, K, hK0, fun C C' n hC hC' hn => ?_⟩
  have hS : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h_witness_cond : 1 ≤ C' := le_trans (by nlinarith) hC'
  have e := Nat.mul_le_mul_left (n₀ + n₁ + 2 * K) hS
  obtain ⟨φ, hφ, hA⟩ := complexity_degree_bounds.main_existence_theorem_complexity_degree_bounds_3 (J := (C + C' + b) * n) hd hβ hg
    (hN C C' n hC h_witness_cond (by nlinarith) ) le_rfl hC hC' (by nlinarith) (hn₁ (C + C') n (by omega) (by nlinarith))
  exact ⟨φ, hφ, fun V D j l hV hD hm hl q => hA V D j l hV hD hm hl q⟩

lemma exists_bounded_array.mono [Val] {D j l s s' : ℕ} {p p' : parameter_tuple_circuit_complexity_encoding} (h : exists_bounded_array D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : exists_bounded_array D j p' l s' := by
  obtain ⟨A, ⟨ψ, hψ, hA⟩, hW⟩ := h
  refine ⟨A, ⟨ψ, fun x => (hψ x).mono h1 h2 h3 h4, hA⟩, fun row st side => ⟨degree_monotone_circuit_complexity_encoding (hW row st side).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW row st side).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
lemma exists_group_bounded_array.mono [Val] {D j l s s' β ld : ℕ} {p p' : parameter_tuple_circuit_complexity_encoding} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : exists_group_bounded_array D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : exists_group_bounded_array D j p' l s' fl β ld := by
  intro q
  obtain ⟨A, hA, hW⟩ := h q
  refine ⟨A, fun x => (hA x).mono h1 h2 h3 h4, fun st v => ⟨degree_monotone_circuit_complexity_encoding (hW st v).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW st v).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
