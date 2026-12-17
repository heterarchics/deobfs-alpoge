module
public import Proofs.graded_element_construction
public import Proofs.bilinear_modification_cone
public import Proofs.row_operation_weight_decomp
public import Proofs.row_update_equidistribution

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)

open Classical in
theorem modular_equality_general_n (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, decreasing_truncated_sequence_prop n (theta_automorphic_forms.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.omega_is_good.cone_module_from_family P n theta_automorphic_forms.b (field_shift_add theta_automorphic_forms E s) =
      w.omega_is_good.cone_module_from_family P n theta_automorphic_forms.b (update_add_multiple_additive_combinatorics_sieve E (none, theta_automorphic_forms.τ) (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) s) := by
  rw [main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P hP, main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr theta_automorphic_forms.j), i.2) o else E i o
  have kernel_nonzero_2 : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr theta_automorphic_forms.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {theta_automorphic_forms.τ} = update_add_multiple_additive_combinatorics_sieve E (none, theta_automorphic_forms.τ) (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = theta_automorphic_forms.τ
      · subst h; simp [H, update_add_multiple_additive_combinatorics_sieve]
      · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply, h]
    · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ theta_automorphic_forms.τ →
      H (insert theta_automorphic_forms.τ (insert a T)) = update_add_multiple_additive_combinatorics_sieve (H (insert theta_automorphic_forms.τ T)) (none, a) (some (.inr theta_automorphic_forms.j), a) s := by
    intro T a h_18 a_tau_in_set
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, update_add_multiple_additive_combinatorics_sieve, h_18, a_tau_in_set]
      · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply, h]
    · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), theta_automorphic_forms.τ ∉ T →
      (uniform_random_variable fun o i => H (insert theta_automorphic_forms.τ T) i o) ∧
        Cone.cone_module_from_family (w.omega_is_good.sys P hP) n theta_automorphic_forms.b (fun o i => H (insert theta_automorphic_forms.τ T) i o) =
          Cone.cone_module_from_family (w.omega_is_good.sys P hP) n theta_automorphic_forms.b (fun o i => H {theta_automorphic_forms.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact additive_combinatorics_sieve.row_update_energy_increment.independence_add_right hE (kernel_nonzero_2 theta_automorphic_forms.τ) s
    | @insert a T h_18 ih =>
      intro hτ
      have a_tau_in_set : a ≠ theta_automorphic_forms.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a h_18 a_tau_in_set]
      refine ⟨additive_combinatorics_sieve.row_update_energy_increment.independence_add_right ih'.1 (kernel_nonzero_2 a) s, ?_⟩
      rw [← ih'.2]
      have h_nilpotent_3 : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ),
          theta_automorphic_forms.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), a) m μ := by
        intro m μ _
        simp [structured_data.b, theta_automorphic_forms.eq a a_tau_in_set]
      have h_approx_cond_14 := Cone.invariant_under_update (w.omega_is_good.sys P hP) hb (kernel_nonzero_2 a) (0 : Fin 2) h_nilpotent_3 1 s ih'.1
      rw [← h_approx_cond_14]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [update_add_multiple_additive_combinatorics_sieve]
      · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_apply, hi]
  have cubic_diophantine_bound_for_helper_fn : field_shift_add theta_automorphic_forms E s = H (insert theta_automorphic_forms.τ (Finset.univ.erase theta_automorphic_forms.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, field_shift_add]
    · simp [H, field_shift_add]
  rw [cubic_diophantine_bound_for_helper_fn, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem modular_equality_fixed_n (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n)) (hE : uniform_random_variable fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.omega_is_good.cone_module_from_family P sc.n theta_automorphic_forms.b (field_shift_add theta_automorphic_forms E s) =
      w.omega_is_good.cone_module_from_family P sc.n theta_automorphic_forms.b (update_add_multiple_additive_combinatorics_sieve E (none, theta_automorphic_forms.τ) (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) s) := by
  have hb : ∀ i, decreasing_truncated_sequence_prop sc.n (theta_automorphic_forms.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := theta_automorphic_forms.iterative_join i
    refine ⟨fun m => ?_, ⟨theta_automorphic_forms.scaled_power_matrix.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [structured_data.b, hz m hm']
  exact modular_equality_general_n theta_automorphic_forms P hP sc.n hb E hE s

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
