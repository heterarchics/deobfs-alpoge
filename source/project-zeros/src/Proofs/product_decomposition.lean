module
public import Proofs.index_cast_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.product_decomposition_two_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.index_cast_equidistribution

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem product_construction_decomposition_two_indices (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → bounded_measurable_function L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (left_kernel_of_one_minus_eps : E.family_independence X)
    (hF : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) :
    E.product_construction_diophantine_approximation_main_10 a q X = E.ℛ.sieve_map_definition (a x) n₁ (cast_family_by_index_equality hx (X x)) ⊞₂ E.ℛ.sieve_map_definition (a y) n₂ (cast_family_by_index_equality (hz y hxy.symm) (X y)) ⊞₂
      E.product_construction_diophantine_approximation_main_10 (fun z : subtype_ne_two_elements_diophantine_approximation_main_10 x y => a z.1) (fun _ => n₂) (fun z => cast_family_by_index_equality (hz z.1 z.2.1) (X z.1)) := by
  let U := cast_family_by_index_equality hx (X x)
  let Y₀ := cast_family_by_index_equality (hz y hxy.symm) (X y)
  let T₀ : subtype_ne_two_elements_diophantine_approximation_main_10 x y → product_finite_type → vec_mod_q E.w.D n₂ := fun z => cast_family_by_index_equality (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (subtype_ne_two_elements_diophantine_approximation_main_10 x y)) → bounded_measurable_function L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := option_independence.option_triple_case_map (ι := subtype_ne_two_elements_diophantine_approximation_main_10 x y) n₁ n₂ n₂
  let shifted_basis_vector : ∀ o, product_finite_type → vec_mod_q E.w.D (qq o) := option_independence.option_option_case_split U Y₀ T₀
  have modular_estimates : uniform_random_variable fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := split_preserves_property E hxy q X hx hz left_kernel_of_one_minus_eps
  have hJX : E.family_independence shifted_basis_vector := option_independence.indep_preserved_under_option_option_split _ _ _ modular_estimates
  have h_good_regime : ∀ o, E.parameter_size_constraints_complexity_degree_bounds m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.parameter_size_constraints_complexity_degree_bounds m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.parameter_size_constraints_complexity_degree_bounds m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.parameter_size_constraints_complexity_degree_bounds m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := indep_pi_iff.1 hJX
  have hxo : ∀ o, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o)) ∧ stabilizer_of_coloring (shifted_basis_vector o) (E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o)) := by
    intro o
    have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a' o) :=
      ⟨(h_good_regime o).1, (h_good_regime o).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (h_good_regime o).2.2.2.1⟩
    exact ⟨E.ℛ.apply_satisfies (shifted_basis_vector o) hT (h_good_regime o).2.2.2.2 (hX'.1 o), E.ℛ.fix (shifted_basis_vector o) hT (h_good_regime o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.tomasking_structure.is_dense_field_ext
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hX'.2 hxo
  let e : Option (Option (subtype_ne_two_elements_diophantine_approximation_main_10 x y)) ≃ ι := lift_to_sum_zmod hxy
  have existence_special_eigenvector : ∀ o, E.ℛ.sieve_map_definition (a (e o)) (q (e o)) (X (e o)) = E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.sieve_map_definition (a x) (q x) (X x) = E.ℛ.sieve_map_definition (a x) n₁ (cast_family_by_index_equality hx (X x))
      exact operator_respects_index_cast E hx (a x) _
    · show E.ℛ.sieve_map_definition (a y) (q y) (X y) = E.ℛ.sieve_map_definition (a y) n₂ Y₀
      exact operator_respects_index_cast E _ (a y) _
    · show E.ℛ.sieve_map_definition (a z.1) (q z.1) (X z.1) = E.ℛ.sieve_map_definition (a z.1) n₂ (T₀ z)
      exact operator_respects_index_cast E _ (a z.1) _
  calc E.product_construction_diophantine_approximation_main_10 a q X = span_of_finset_pairwise Finset.univ (fun i => E.ℛ.sieve_map_definition (a i) (q i) (X i)) := rfl
    _ = span_of_finset_pairwise (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.sieve_map_definition (a i) (q i) (X i)) := by
      rw [Finset.map_univ_equiv]
    _ = span_of_finset_pairwise Finset.univ (fun o => E.ℛ.sieve_map_definition (a (e o)) (q (e o)) (X (e o))) :=
      convex_finset_sum_and_digit_independence.sum_embedding_map cone_indep_bounds e.toEmbedding (fun o _ => by
        show E.ℛ.sieve_map_definition (a (e o)) (q (e o)) (X (e o)) ∈ 𝒦
        rw [existence_special_eigenvector o]
        exact hmem o)
    _ = span_of_finset_pairwise Finset.univ (fun o => E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o)) := by
      congr 1
      funext o
      exact existence_special_eigenvector o
    _ = _ := option_independence.double_option_univ_decomposition cone_indep_bounds _ hmem

end spectral_character_approximation.main_structure_spectral_character_approximation.product_decomposition_two_indices

end
