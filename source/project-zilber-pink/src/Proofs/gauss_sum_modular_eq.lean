module
public import Proofs.graded_element_construction
public import Proofs.bilinear_modification_cone
public import Proofs.row_operation_weight_decomp
public import Proofs.row_update_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)

open Classical in
theorem modular_equality_general_n (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, decreasing_truncated_sequence_prop n (signed_divisors.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : proper_analytic_action_data fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.omega_is_good.cone_module_from_family P n signed_divisors.b (field_shift_add signed_divisors E s) =
      w.omega_is_good.cone_module_from_family P n signed_divisors.b (update_add_multiple_additive_combinatorics_sieve E (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ) s) := by
  rw [main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P hP, main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr signed_divisors.j), i.2) o else E i o
  have kernel_nonzero : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr signed_divisors.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {signed_divisors.τ} = update_add_multiple_additive_combinatorics_sieve E (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = signed_divisors.τ
      · subst h; simp [H, update_add_multiple_additive_combinatorics_sieve]
      · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply, h]
    · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ signed_divisors.τ →
      H (insert signed_divisors.τ (insert a T)) = update_add_multiple_additive_combinatorics_sieve (H (insert signed_divisors.τ T)) (none, a) (some (.inr signed_divisors.j), a) s := by
    intro T a h_23 a_tau_in_set
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, update_add_multiple_additive_combinatorics_sieve, h_23, a_tau_in_set]
      · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply, h]
    · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), signed_divisors.τ ∉ T →
      (proper_analytic_action_data fun o i => H (insert signed_divisors.τ T) i o) ∧
        Cone.cone_module_from_family (w.omega_is_good.sys P hP) n signed_divisors.b (fun o i => H (insert signed_divisors.τ T) i o) =
          Cone.cone_module_from_family (w.omega_is_good.sys P hP) n signed_divisors.b (fun o i => H {signed_divisors.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact additive_combinatorics_sieve.row_update_energy_increment.independence_add_right hE (kernel_nonzero signed_divisors.τ) s
    | @insert a T h_23 ih =>
      intro hτ
      have a_tau_in_set : a ≠ signed_divisors.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a h_23 a_tau_in_set]
      refine ⟨additive_combinatorics_sieve.row_update_energy_increment.independence_add_right ih'.1 (kernel_nonzero a) s, ?_⟩
      rw [← ih'.2]
      have h_nilpotent_2 : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ),
          signed_divisors.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ signed_divisors.b (some (.inr signed_divisors.j), a) m μ := by
        intro m μ _
        simp [structured_data.b, signed_divisors.eq a a_tau_in_set]
      have h_approx_cond_3 := Cone.p_power_update_invariance (w.omega_is_good.sys P hP) hb (kernel_nonzero a) (0 : Fin 2) h_nilpotent_2 1 s ih'.1
      rw [← h_approx_cond_3]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [update_add_multiple_additive_combinatorics_sieve]
      · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_apply, hi]
  have cubic_diophantine_bound_for_helper_fn : field_shift_add signed_divisors E s = H (insert signed_divisors.τ (Finset.univ.erase signed_divisors.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, field_shift_add]
    · simp [H, field_shift_add]
  rw [cubic_diophantine_bound_for_helper_fn, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem modular_equality_fixed_n (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n)) (hE : proper_analytic_action_data fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b (field_shift_add signed_divisors E s) =
      w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b (update_add_multiple_additive_combinatorics_sieve E (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ) s) := by
  have hb : ∀ i, decreasing_truncated_sequence_prop sc.n (signed_divisors.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := signed_divisors.iterative_join i
    refine ⟨fun m => ?_, ⟨signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [structured_data.b, hz m hm']
  exact modular_equality_general_n signed_divisors P hP sc.n hb E hE s

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
