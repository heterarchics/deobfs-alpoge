module

public import Proofs.index_pair_compatibility

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace triangular_map_cone_decomposition

theorem finset_sum_swap_single {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) (u w : α → ℕ)
    (h : ∀ x ∈ s, x ≠ a → u x = w x) : ∑ x ∈ s, u x + w a = ∑ x ∈ s, w x + u a := by
  rw [← Finset.add_sum_erase s u ha, ← Finset.add_sum_erase s w ha,
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
  ring

open Classical in
theorem update_sum_identity (E : main_structure_spectral_character_approximation L) (g : quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) (v : ℕ) :
    E.total_index_sum (Function.update g τ (Function.update (g τ) j v)) + g τ j = E.total_index_sum g + v := by
  have hout := finset_sum_swap_single (Finset.mem_univ τ)
    (fun τ' => ∑ j' ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, Function.update g τ (Function.update (g τ) j v) τ' j')
    (fun τ' => ∑ j' ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, g τ' j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  have opaque_X_property_from_group_data := finset_sum_swap_single (Finset.mem_range.mpr hj) (fun j' => Function.update (g τ) j v j')
    (fun j' => g τ j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  simp only [Function.update_self] at hout opaque_X_property_from_group_data
  unfold spectral_character_approximation.main_structure_spectral_character_approximation.total_index_sum
  omega

open Classical in
theorem height_bounded_extension_exists (E : main_structure_spectral_character_approximation L) (m : ℕ) : ∀ (n : ℕ) (f : quotient_valid_sections L), (∀ τ j, f τ j ≤ m) →
    E.total_index_sum f = n → ∃ F : ℕ → quotient_valid_sections L, E.bounded_increment_path m n F ∧ ∀ τ, ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, F n τ j = f τ j := by
  intro n
  induction n with
  | zero =>
    intro f _ h_sum_bound_15
    refine ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => Nat.zero_le _⟩, ?_⟩
    intro τ j hj
    unfold spectral_character_approximation.main_structure_spectral_character_approximation.total_index_sum at h_sum_bound_15
    have h1 := (Finset.sum_eq_zero_iff.mp h_sum_bound_15) τ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_range.mpr hj)
    rw [h2]
    rfl
  | succ n ih =>
    intro f hf h_sum_bound_15
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ 0 < f τ j := by
      by_contra kernel_nonzero_2
      push_neg at kernel_nonzero_2
      have h0 : E.total_index_sum f = 0 := by
        unfold spectral_character_approximation.main_structure_spectral_character_approximation.total_index_sum
        exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j hj =>
          Nat.le_zero.mp (kernel_nonzero_2 τ j (Finset.mem_range.mp hj))
      omega
    have v_le_bound_expr := update_sum_identity E f τ j hj (f τ j - 1)
    obtain ⟨f', hf'⟩ : ∃ f' : quotient_valid_sections L, f' = Function.update f τ (Function.update (f τ) j (f τ j - 1)) := ⟨_, rfl⟩
    rw [← hf'] at v_le_bound_expr
    have h_weighted_bound_2 : E.total_index_sum f' = n := by omega
    have complex_sign_to_zmod2 : ∀ τ' j', f' τ' j' = if τ' = τ ∧ j' = j then f τ j - 1 else f τ' j' := by
      intro τ' j'
      rw [hf']
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    have f_bounded_by_m : ∀ τ' j', f' τ' j' ≤ m := by
      intro τ' j'
      rw [complex_sign_to_zmod2]
      split_ifs with h
      · have := hf τ j; omega
      · exact hf τ' j'
    obtain ⟨F', hC, hA⟩ := ih f' f_bounded_by_m h_weighted_bound_2
    have hnext : ∀ τ' j', Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)) τ' j' =
        if τ' = τ ∧ j' = j then F' n τ j + 1 else F' n τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    refine ⟨fun i => if i ≤ n then F' i else
      Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Nat.zero_le, if_true]
      exact hC.1
    · intro i hi
      by_cases opaque_X_property_from_group_data : i < n
      · obtain ⟨τ', j', hj', heq⟩ := hC.2.1 i opaque_X_property_from_group_data
        refine ⟨τ', j', hj', ?_⟩
        simp only [show i + 1 ≤ n from opaque_X_property_from_group_data, show i ≤ n from opaque_X_property_from_group_data.le, if_true]
        exact heq
      · obtain rfl : i = n := by omega
        refine ⟨τ, j, hj, ?_⟩
        simp only [if_neg (Nat.not_succ_le_self i), if_pos (le_refl i)]
    · intro i hi τ' j'
      by_cases opaque_X_property_from_group_data : i ≤ n
      · simp only [opaque_X_property_from_group_data, if_true]
        exact hC.2.2 i opaque_X_property_from_group_data τ' j'
      · simp only [opaque_X_property_from_group_data, if_false]
        rw [hnext]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have h3 := hA τ' j' hj
          rw [complex_sign_to_zmod2, if_pos ⟨rfl, rfl⟩] at h3
          have := hf τ' j'
          omega
        · exact hC.2.2 n le_rfl τ' j'
    · intro τ' j' hj'
      simp only [if_neg (Nat.not_succ_le_self n)]
      rw [hnext]
      have h3 := hA τ' j' hj'
      rw [complex_sign_to_zmod2] at h3
      split_ifs at h3 ⊢ with h
      · obtain ⟨rfl, rfl⟩ := h
        omega
      · exact h3

end triangular_map_cone_decomposition

theorem direct_limit_exists (E : main_structure_spectral_character_approximation L) (m : ℕ) (f : quotient_valid_sections L) (hf : ∀ τ j, f τ j ≤ m) :
    ∃ F : ℕ → quotient_valid_sections L, E.bounded_increment_path m (E.total_index_sum f) F ∧ ∀ τ, ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, F (E.total_index_sum f) τ j = f τ j :=
  triangular_map_cone_decomposition.height_bounded_extension_exists E m _ f hf rfl

theorem quotient_congruence (E : main_structure_spectral_character_approximation L) {f g : quotient_valid_sections L} (h : ∀ τ, ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, f τ j = g τ j) : E.mk_word f = E.mk_word g := by
  funext τ k μ
  unfold spectral_character_approximation.main_structure_spectral_character_approximation.mk_word
  exact Finset.sum_congr rfl fun j hj => by rw [h τ j (Finset.mem_range.mp hj)]

theorem respects_agreement (E : main_structure_spectral_character_approximation L) {f g f' g' : quotient_valid_sections L} (h : ∀ τ, ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, f τ j = g τ j)
    (h' : ∀ τ, ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, f' τ j = g' τ j) (hT : E.distinct_indexed_pairs f f') : E.distinct_indexed_pairs g g' := by
  intro x y hx hy h1 h2
  exact hT x y hx hy (by rwa [h x.1 x.2 hx]) (by rwa [h' y.1 y.2 hy])

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
