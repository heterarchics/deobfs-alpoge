module
public import Proofs.weighted_sum_distributivity
public import Proofs.spectral_approximation_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.modulus_family_selector
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section section_begin

variable {E : main_structure_spectral_character_approximation L}

def select_dimension (F : E.construction_parameters_structure) (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance modulus_selector_ne_zero (F : E.construction_parameters_structure) (i : Option (Fin F.M)) : NeZero (select_dimension F i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def select_vector (F : E.construction_parameters_structure) : ∀ i : Option (Fin F.M), product_finite_type → vec_mod_q E.w.D (select_dimension F i)
  | none => F.X
  | some k => F.is_bounded_element_bounded_integer_matrix_constructions k

theorem family_selector_properties (F : E.construction_parameters_structure) :
    uniform_random_variable F.X ∧ E.family_independence F.is_bounded_element_bounded_integer_matrix_constructions ∧ (∀ k, uniform_random_variable (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions k))) ∧ E.family_independence (select_vector F) := by
  have hU := F.unit_interval_measure
  obtain ⟨hX, hXs, -⟩ := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)).1 hU
  refine ⟨hX, hXs, fun k => ?_, ?_⟩
  · let e : (vec_mod_q E.w.D F.q × (Fin F.M → vec_mod_q E.w.D F.q₁)) ≃ (vec_mod_q E.w.D F.q × (Fin F.M → vec_mod_q E.w.D F.q₁)) :=
      { toFun := fun p => (fun j => p.1 j + (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        invFun := fun p => (fun j => p.1 j - (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := independent_family_measure.indep_equiv_map hU e
    exact ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3 (E := E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions k)) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)).1 h).1
  · let e : (vec_mod_q E.w.D F.q × (Fin F.M → vec_mod_q E.w.D F.q₁)) ≃ (∀ i : Option (Fin F.M), vec_mod_q E.w.D (select_dimension F i)) :=
      { toFun := fun p i => Option.rec (motive := fun i => vec_mod_q E.w.D (select_dimension F i)) p.1 (fun k => p.2 k) i
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun p => rfl
        right_inv := fun f => by funext i; cases i <;> rfl }
    have h := independent_family_measure.indep_equiv_map hU e
    have h_sum_elim_eq : (fun o i => select_vector F i o) = fun ω => e (F.X ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) := by
      funext o i
      cases i <;> rfl
    show uniform_random_variable (fun o i => select_vector F i o)
    rw [h_sum_elim_eq]
    exact h

end section_begin

theorem existence_uniform_bound_constant : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, ∀ j, norm_from_origin (F.indexed_c j) = F.count_ones := by
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.approximation_parameter_bounds.main_approximation_existence_approximation_parameter_bounds (L := L)
  refine ⟨matrix_divisibility_implies_subspace_preservation, fun E hE F j => ?_⟩
  have h_good_regime : E.parameter_size_constraints_complexity_degree_bounds F.m F.c F.q := (h3 E hE F).1 F.c (by simp) F.q (by simp)
  have to_witness : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.c := ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  obtain ⟨hX, -, witt_vector_exists, -⟩ := family_selector_properties F
  obtain ⟨g, hg⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.conj hX (witt_vector_exists j)
  unfold construction_parameters_structure.indexed_c construction_parameters_structure.count_ones
  rw [← hg, ← (E.ℛ.eqv to_witness h_good_regime.2.2.2.2) g F.X hX]
  have h := admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3 (A := E.w.W) g (E.ℛ.sieve_map_definition F.c F.q F.X) (E.ℛ.sieve_map_definition F.c F.q F.X)
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_sq_eq_sq_norm, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at h
  exact (pow_left_inj₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.modulus_family_selector

end
