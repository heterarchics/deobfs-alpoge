module
public import Proofs.sieve_construction
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finite_sum_convex_fubini

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def option_case_select {M : ℕ} (norm_sup exponential_growth_bounds_4 : ℕ) : Option (Fin M) → ℕ
  | none => norm_sup
  | some _ => exponential_growth_bounds_4

instance option_case_select_nezero {M norm_sup exponential_growth_bounds_4 : ℕ} [NeZero norm_sup] [NeZero exponential_growth_bounds_4] :
    ∀ i : Option (Fin M), NeZero (option_case_select (M := M) norm_sup exponential_growth_bounds_4 i)
  | none => ‹_›
  | some _ => ‹_›

def option_indexed_family {D : Type} {M norm_sup exponential_growth_bounds_4 : ℕ} (U : product_finite_type → vec_mod_q D norm_sup) (T : Fin M → product_finite_type → vec_mod_q D exponential_growth_bounds_4) :
    ∀ i : Option (Fin M), product_finite_type → vec_mod_q D (option_case_select norm_sup exponential_growth_bounds_4 i)
  | none => U
  | some k => T k

def equiv_product_curry (D : Type) (M norm_sup exponential_growth_bounds_4 : ℕ) :
    (vec_mod_q D norm_sup × (Fin M → vec_mod_q D exponential_growth_bounds_4)) ≃ ∀ i : Option (Fin M), vec_mod_q D (option_case_select norm_sup exponential_growth_bounds_4 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

theorem box_sum_erasable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) {m m' : ℕ} {a b : bounded_measurable_function L}
    (ha : E.parameter_size_constraints_complexity_degree_bounds m a F.q) (hb : E.parameter_size_constraints_complexity_degree_bounds m' b F.q₁) (X₀ : product_finite_type → vec_mod_q E.w.D F.q)
    (h_x_nonneg : uniform_random_variable (fun ω => (X₀ ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω))) (j : Fin F.M) :
    E.ℛ.sieve_map_definition a F.q X₀ ⊞₂ span_of_finset_pairwise Finset.univ (fun k => E.ℛ.sieve_map_definition b F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) =
      (E.ℛ.sieve_map_definition a F.q X₀ ⊞₂ E.ℛ.sieve_map_definition b F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ⊞₂
        span_of_finset_pairwise (Finset.univ.erase j) (fun k => E.ℛ.sieve_map_definition b F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) := by
  classical
  haveI := F.hq
  haveI := F.hq₁
  haveI : E.w.W.IsDense := E.w.tomasking_structure.is_dense_field_ext
  let a' : Option (Fin F.M) → bounded_measurable_function L := fun i => match i with
    | none => a
    | some _ => b
  let shifted_basis_vector : ∀ i, product_finite_type → vec_mod_q E.w.D (option_case_select F.q F.q₁ i) := option_indexed_family X₀ F.is_bounded_element_bounded_integer_matrix_constructions
  have left_kernel_of_one_minus_eps : uniform_random_variable fun ω i => shifted_basis_vector i ω := by
    have h' := indep_equiv_map h_x_nonneg (equiv_product_curry E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := indep_pi_iff.1 left_kernel_of_one_minus_eps
  have hx : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a' i) (option_case_select F.q F.q₁ i) (shifted_basis_vector i)) ∧
      stabilizer_of_coloring (shifted_basis_vector i) (E.ℛ.sieve_map_definition (a' i) (option_case_select F.q F.q₁ i) (shifted_basis_vector i)) := by
    intro i
    rcases i with _ | k
    · have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨ha.1, ha.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha.2.2.2.1⟩
      exact ⟨E.ℛ.apply_satisfies X₀ hT ha.2.2.2.2 (hX'.1 none), E.ℛ.fix X₀ hT ha.2.2.2.2 (hX'.1 none)⟩
    · have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m' b := ⟨hb.1, hb.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hb.2.2.2.1⟩
      exact ⟨E.ℛ.apply_satisfies (F.is_bounded_element_bounded_integer_matrix_constructions k) hT hb.2.2.2.2 (hX'.1 (some k)),
        E.ℛ.fix (F.is_bounded_element_bounded_integer_matrix_constructions k) hT hb.2.2.2.2 (hX'.1 (some k))⟩
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hX'.2 hx
  have ha0 : E.ℛ.sieve_map_definition a F.q X₀ ∈ 𝒦 := hmem none
  have corollary_Q : ∀ k, E.ℛ.sieve_map_definition b F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k) ∈ 𝒦 := fun k => hmem (some k)
  have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hsplit : span_of_finset_pairwise Finset.univ (fun k => E.ℛ.sieve_map_definition b F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) =
      E.ℛ.sieve_map_definition b F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) ⊞₂ span_of_finset_pairwise (Finset.univ.erase j) (fun k => E.ℛ.sieve_map_definition b F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact independent_sum_insert cone_indep_bounds hj (fun i _ => corollary_Q i)
  rw [hsplit]
  exact (convex_hull_like_set.associativity_x cone_indep_bounds ha0 (corollary_Q j) (additive_combinatorics_sieve.cone_sum_in_cone cone_indep_bounds _ (fun i _ => corollary_Q i))).symm

end spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve

end
