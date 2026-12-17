module
public import Proofs.entropy_distance_bounds
public import Proofs.cone_decomposition_slices
public import Proofs.perm_homomorphism_commutes
public import Proofs.finset_sum_pairing_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
namespace galois_sieve_regularity

def average_of_sequences (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem cone_scalar_mul_invariant {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem average_preserves_property {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) :
    decreasing_truncated_sequence_prop n (average_of_sequences a c) := by
  obtain ⟨ham, ⟨A, hA⟩, block_sign_matrix, h_z_prop⟩ := ha
  obtain ⟨preservation, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (preservation m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold average_of_sequences
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold average_of_sequences
    gcongr
    · exact block_sign_matrix m μ
    · exact hcd m μ
  · funext μ
    simp [average_of_sequences, h_z_prop m hm, hcz m hm]

section main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem unfold_core {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n a E = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P hP) n a fun o α => E α o) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family Cone.cone_module_from_family main_construction_data_additive_combinatorics_sieve.span_membership_set
  simp only [dif_pos hP]
  rw [core_linear_map]

theorem invariant_under_affine_substitution {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.cone_module_from_family P n ![a, c] ![E₀, E₁] := by
  rw [unfold_core w hP, unfold_core w hP]
  congr 1
  have hA : ∀ α, decreasing_truncated_sequence_prop n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.p_power_update_invariance (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem symmetric_in_swap (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : saturation_set → ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n ![a, c] ![F₀, F₁] = w.cone_module_from_family P n ![c, a] ![F₁, F₀] := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family
  rw [fin_two_sum_eq_pair_add, fin_two_sum_eq_pair_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact op_commutativity _ _

theorem half_scaled_average_identity {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {F : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n)}
    (hF : proper_analytic_action_data fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![c, a] F =
      w.cone_module_from_family P n ![average_of_sequences a c, average_of_sequences a c] F := by
  have hA : ∀ α, decreasing_truncated_sequence_prop n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, decreasing_truncated_sequence_prop n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [unfold_core w hP, unfold_core w hP, unfold_core w hP, ← Core.nnonneg_smul, ← Core.nnonneg_smul, ← Core.additive_probabilistic_independence_bounds,
    ← Cone.smul_rational_approximation_construction (w.sys P hP) hA _ hF, ← Cone.smul_rational_approximation_construction (w.sys P hP) hB _ hF]
  have e1 := Cone.additive_homomorphism_cone_pairing_decomposition (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => cone_scalar_mul_invariant (hA α) _) (fun α => cone_scalar_mul_invariant (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [average_of_sequences] <;> ring

end main_construction_data_additive_combinatorics_sieve

theorem property_preserved_under_map_cone_module_symmetry_and_averaging {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → saturation_set → ZMod m}
    {V : σ → saturation_set → ℤ} (h : valid_modular_assignment τ E V) (hV : ∀ α, Loc (V α)) (g : equiv_relabeling_as_monodromy_matrix) :
    valid_modular_assignment τ (fun α => loc_action g (E α)) (fun α => loc_action g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.loc_action g
  · have hloc : Loc fun o => E α o ≠ real_span_lie m (V α) o :=
      ((h.1.1.comp fun x => x α).pair_height_add ((hV α).comp fun v => (v : ZMod m))).comp fun p => p.1 ≠ p.2
    have := prob_action_invariant g hloc
    calc probability_x (fun o => loc_action g (E α) o ≠ real_span_lie m (loc_action g (V α)) o) = probability_x (loc_action g fun o => E α o ≠ real_span_lie m (V α) o) := rfl
      _ = probability_x (fun o => E α o ≠ real_span_lie m (V α) o) := this
      _ ≤ τ := h.2 α

end galois_sieve_regularity
end additive_combinatorics_sieve
