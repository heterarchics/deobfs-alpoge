module

public import Proofs.local_consistency_domain
public import Proofs.approximation_circuit_encoding
import Proofs.sum_reindex_decomposition
import Proofs.complexity_degree_bounds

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

def exists_bounded_array [Val] (D j : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (l s : ℕ) : Prop := ∃ A : assignment_family (boolean_formula l), local_consistency D j p A ∧
  ∀ row st side, matrix_transform_vanishing s (A row st side) ∧ ∀ a, support_in_range j (j + 1) (A row st side a) ∧ norm_from_origin D (A row st side a) ≤ 2 ^ (2 * s)
def exists_group_bounded_array [Val] (D j : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : group_assignment_family (boolean_formula l) H G β ld, group_local_consistency D j p fl (· + q) A ∧
  ∀ st v, matrix_transform_vanishing s (A st v) ∧ ∀ a, support_in_range j (j + 1) (A st v a) ∧ norm_from_origin D (A st v a) ≤ 2 ^ (2 * s)

theorem array_from_group_bound [Val] {D j l s : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    exists_bounded_array D j p l (1000 * (s + 2 ^ l)) := exists_large_row_bound h

def phi_bounded_property {k d : ℕ} (g : Fin d → bool_vec k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.compatibility_condition_extension_data_boundedness j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → exists_group_bounded_array D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * neg_log (2 ^ l)⟩ l
      (K * 2 ^ l * neg_log (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem main_existence_theorem_bounded_approximation_arrays_2 (h : spanning_set_decomposition_conjecture) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → bool_vec k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, phi_bounded_property g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, h_log_nonneg_16, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := complexity_degree_bounds.exponential_growth_threshold b
  have hK : 0 < complexity_degree_bounds.large_bound_formula (2 ^ k) d β ld := by unfold complexity_degree_bounds.large_bound_formula; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * complexity_degree_bounds.large_bound_formula (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * complexity_degree_bounds.large_bound_formula (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  obtain ⟨φ, h3, h4⟩ := complexity_degree_bounds.main_theorem_complexity_degree_bounds hd (by omega) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact ⟨φ, h3, h4⟩

lemma exists_bounded_array.mono [Val] {D j l s s' : ℕ} {p p' : parameter_tuple_circuit_complexity_encoding} (h : exists_bounded_array D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : exists_bounded_array D j p' l s' := by
  obtain ⟨A, ⟨ψ, triangular_map, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (triangular_map x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨degree_monotone_circuit_complexity_encoding (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma exists_group_bounded_array.mono [Val] {D j l s s' β ld : ℕ} {p p' : parameter_tuple_circuit_complexity_encoding} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : exists_group_bounded_array D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : exists_group_bounded_array D j p' l s' fl β ld := fun q => by
  obtain ⟨A, triangular_map, hA⟩ := h q
  exact ⟨A, fun x => (triangular_map x).mono h1 h2 h3 h4, fun st v => ⟨degree_monotone_circuit_complexity_encoding (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
