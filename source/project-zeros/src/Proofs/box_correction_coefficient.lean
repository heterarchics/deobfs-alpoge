module

public import Proofs.place_shift_projection

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.box_shift_operations

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

section Carry
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)
  {M m : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem coefficient_invariance_under_shift (a : ℕ) (c : Pl → ℤ) (b : Box M) (d : Box m) (π : Pl) :
    box_diff_mod_quotient e a (box_add_at_index e 1 c b) d π = box_diff_mod_quotient e a b d π := by
  simp only [box_diff_mod_quotient, box_shift_up]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem coefficient_invariance_under_embedding (a : ℕ) (b : Box M) (d : Box m) (π : Pl) :
    box_diff_mod_quotient e a (e.zero_at_special_indices b) (e.zero_at_special_indices d) π = box_diff_mod_quotient e a b d π := by
  simp [box_diff_mod_quotient, root_continuity_and_factorization.zero_at_special_indices, up_not_in_range e π]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem coefficient_bounded_by_one_main_equidistribution_and_entropy_bounds {a : ℕ} (ha : 1 ≤ a) (b : Box M) (d : Box m) (π : Pl) :
    |(box_diff_mod_quotient e a b d π : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  set x : ℤ := (((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ)
  set y : ℤ := (((d (e.up π)).val % a : ℕ) : ℤ)
  have hx0 : 0 ≤ x := Int.emod_nonneg _ ha0.ne'
  have hx1 : x < a := Int.emod_lt_of_pos _ ha0
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hy1 : y < a := by
    have := Nat.mod_lt ((d (e.up π)).val) (by omega : 0 < a)
    simp only [y]
    exact_mod_cast this
  have h0 : 0 ≤ (x + y) / (a : ℤ) := Int.ediv_nonneg (by omega) ha0.le
  have h1 : (x + y) / (a : ℤ) ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul ha0]
    omega
  have : box_diff_mod_quotient e a b d π = (x + y) / (a : ℤ) := rfl
  rw [this, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (((x + y) / (a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    linarith
  · exact_mod_cast h1

def partial_box_correction (a : ℕ) (s : Finset Pl) (b : Box M) (d : Box m) : Box M :=
  box_add_at_index e 1 (fun π => if π ∈ s then -box_diff_mod_quotient e a b d π else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem empty_correction_is_identity (a : ℕ) (b : Box M) (d : Box m) : partial_box_correction e a ∅ b d = b := by
  have : (fun π : Pl => if π ∈ (∅ : Finset Pl) then -box_diff_mod_quotient e a b d π else 0) = 0 := by
    funext π
    simp
  rw [partial_box_correction, this, box_shift_zero]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem insert_step_of_correction (a : ℕ) {s : Finset Pl} {π : Pl} (hπ : π ∉ s) (b : Box M) (d : Box m) :
    partial_box_correction e a (insert π s) b d =
      shift_at_single_place e π (fun c => -box_diff_mod_quotient e a c.1 c.2 π) (partial_box_correction e a s b d) d := by
  unfold shift_at_single_place partial_box_correction
  rw [box_shift_compose]
  congr 1
  funext π'
  simp only [Pi.add_apply, shift_preserves_projection, coefficient_invariance_under_embedding, Finset.mem_insert]
  by_cases h : π' = π
  · subst h
    simp [hπ]
  · simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem full_correction_expansion (a : ℕ) (b : Box M) (d : Box m) :
    partial_box_correction e a Finset.univ b d = box_add_at_index e 1 (fun π => -box_diff_mod_quotient e a b d π) b := by
  simp [partial_box_correction]

end Carry

section Loop
variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : root_continuity_and_factorization Pl h_pl_type σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem corrected_box_distance_bound {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.field_sieve_data sc (M α) (st' α)) (y₀ : approximation_data_field_sieve_construction w (Box m))
    {a : ℕ} (ha : 1 ≤ a) {A : product_finite_type → Box M} {X : product_finite_type → Box m} (h_mul_le_16 : uniform_random_variable (shifted_pair A X)) {δ₁ : ℝ}
    (hM : ∀ π, 4 ≤ M (e.lo π))
    (hδ : ∀ π, 50 * sc.e + 20 * entropy_growth_bound (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤ δ₁)
    (hH : H (shifted_pair (fun o => e.zero_at_special_indices (A o)) (fun o => e.zero_at_special_indices (X o))) ≤ sc.G) (s : Finset Pl) :
    uniform_random_variable (shifted_pair (fun o => partial_box_correction e a s (A o) (X o)) X) ∧
      dist ((perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A ⊞₂ (perturbed_element_construction 1 e.zero_at_special_indices y₀).Y X)
        ((perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => partial_box_correction e a s (A o) (X o)) ⊞₂
          (perturbed_element_construction 1 e.zero_at_special_indices y₀).Y X) ≤ s.card * δ₁ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [empty_correction_is_identity, dist_self, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact h_mul_le_16
  | insert π s hπ ih =>
    obtain ⟨hu, hd⟩ := ih
    have heq : (fun o => partial_box_correction e a (insert π s) (A o) (X o)) =
        fun o => shift_at_single_place e π (fun c => -box_diff_mod_quotient e a c.1 c.2 π) (partial_box_correction e a s (A o) (X o)) (X o) :=
      funext fun o => insert_step_of_correction e a hπ (A o) (X o)
    rw [heq]
    refine ⟨box_shift_preserves_independence e hu π _, ?_⟩
    have bound_monotone_exponent : (fun o => e.zero_at_special_indices (partial_box_correction e a s (A o) (X o))) = fun o => e.zero_at_special_indices (A o) :=
      funext fun o => shift_preserves_projection e _ _
    have h_apply_3 : H (shifted_pair (fun o => e.zero_at_special_indices (partial_box_correction e a s (A o) (X o))) (fun o => e.zero_at_special_indices (X o))) ≤ sc.G := by
      rw [bound_monotone_exponent]
      exact hH
    have step := box_shift_distance_bound_box_shift_operations e J' y₀ hu π (fun c => -box_diff_mod_quotient e a c.1 c.2 π)
      (fun c => by push_cast; rw [abs_neg]; exact coefficient_bounded_by_one_main_equidistribution_and_entropy_bounds e ha c.1 c.2 π) (hM π) h_apply_3
    rw [Finset.card_insert_of_notMem hπ]
    push_cast
    linarith [dist_triangle ((perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A ⊞₂ (perturbed_element_construction 1 e.zero_at_special_indices y₀).Y X)
      ((perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => partial_box_correction e a s (A o) (X o)) ⊞₂
          (perturbed_element_construction 1 e.zero_at_special_indices y₀).Y X)
      ((perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
          (fun o => shift_at_single_place e π (fun c => -box_diff_mod_quotient e a c.1 c.2 π) (partial_box_correction e a s (A o) (X o)) (X o)) ⊞₂
          (perturbed_element_construction 1 e.zero_at_special_indices y₀).Y X), hδ π]

end Loop
end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
