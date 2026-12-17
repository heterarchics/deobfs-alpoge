module
public import Proofs.field_sieve_approximation_2
public import Proofs.galois_field_data_construction
public import Proofs.vojta_integral_functional
public import Proofs.bounded_coefficient_cond
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
public import Proofs.weighted_prime_exception
import Proofs.coordinate_dependence_reindex
import Proofs.independent_family_props
import Proofs.uniform_random_variable_equiv
import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.local_map_group_equivariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem unit_domain_lift {Γ : Type} [Fintype Γ] {E : saturation_set → Γ} (h : proper_analytic_action_data E) : proper_analytic_action_data fun o (_ : Unit) => E o := by
  have h' := independent_family_measure.equiv_preserves_valid_config h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem unit_indexed_condition_implies_trivial_extension {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} {V : saturation_set → 𝓞 L} (h : w.good_reduction_condition_field_sieve_construction P n τ E V) :
    w.valid_modular_assignment P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨unit_domain_lift h.1, fun _ => h.2⟩

theorem unit_const_family_single_eval (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → saturation_set → ZMod ((P : ℕ) ^ n)) : w.cone_module_from_family P n (fun _ : Unit => a) E = w.span_membership_set P n a (E ()) := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family span_of_finset_pairwise
  simp [Finset.univ_unique, op_zero_right]

theorem unit_const_family_full_eval (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : saturation_set → ZMod ((P : ℕ) ^ n)) : w.cone_module_from_family P n (fun _ : Unit => a) (fun _ => E) = w.span_membership_set P n a E := by
  simp [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family, span_of_finset_pairwise, op_zero_right]

theorem local_map_factorization (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P y = w.field_map (w.prime_index_pair P hP) y := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  rw [dif_pos hP]
  rfl

theorem linear_map_scalarity (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P (g • y) = g • w.truncated_composition_in_kernel P y := by
  rw [local_map_factorization w hP, local_map_factorization w hP]
  exact masking_structure.restriction_commutes_with_map _ _ g y

theorem modular_condition_group_twist {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} {V : saturation_set → 𝓞 L} (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix)
    (h : w.good_reduction_condition_field_sieve_construction P n τ E (loc_action g V)) : w.good_reduction_condition_field_sieve_construction P n τ (loc_action g⁻¹ E) V := by
  refine ⟨h.1.loc_action g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w.gamma_existence_2 P n (loc_action g V o) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hV.loc_action g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : loc_action g V o = loc_action g V o' :=
      left_kernel_of_one_minus_eps fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => loc_action g⁻¹ E o ≠ w.gamma_existence_2 P n (V o)) = loc_action g⁻¹ (fun o => E o ≠ w.gamma_existence_2 P n (loc_action g V o)) := by
    conv_lhs => rw [← independent_family_measure.rename_involutive g⁻¹ V, inv_inv]
    rfl
  rw [e, prob_action_invariant g⁻¹ hA]
  exact h.2

theorem approximation_group_equivariance (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} (hω : w.monotone_predicate_le ω) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, decreasing_truncated_sequence_prop n a) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X)
    {x : w.W.M.F} {e τ ε : ℝ} (h : w.permutation_encoding_structure ω n a β X x e τ ε) (g : equiv_relabeling_as_monodromy_matrix) :
    w.permutation_encoding_structure ω n a β (loc_action g X) (g • x) e τ ε := by
  have hV : Loc (w.twisted_module_map β X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h']⟩
  refine prime_weight_structure.weight_exception_sum_bound.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have hSp : P ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 hP)
  have h_k_exists_3 : w.good_reduction_condition_field_sieve_construction P n τ (loc_action g⁻¹ E) (w.twisted_module_map β X) := modular_condition_group_twist hV g hE
  have hU : proper_analytic_action_data fun o (_ : Unit) => loc_action g⁻¹ E o := unit_domain_lift h_k_exists_3.1
  have hm := w.omega_is_good.group_action_rational_approximation_construction P h7 (fun _ : Unit => ha P hP) g hU
  rw [unit_const_family_single_eval, unit_const_family_single_eval] at hm
  simp only [independent_family_measure.rename_involutive] at hm
  rw [linear_map_scalarity w hSp, ← hm]
  calc _ = dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.span_membership_set P n a (loc_action g⁻¹ E)) := _root_.dist_smul g _ _
    _ ≤ e := hQ _ h_k_exists_3

end additive_combinatorics_sieve.Field.field_galois_approximation.local_map_group_equivariance
