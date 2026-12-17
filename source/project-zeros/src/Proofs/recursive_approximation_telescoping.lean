module

public import Proofs.truncated_product_moment
public import Proofs.finset_enumeration_bijection
public import Proofs.index_reindexing_preservation
public import Proofs.backward_iteration_injective

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coefficient_zero_index_is_zero {g : Parameters} {n R : ℕ} {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : sieve_data_structure_lattice_approximation_and_height_bounds g n R approximation_step_frobenius_approximation_convergence ϑ) :
    C.weighted_step_function 0 = 0 := by
  funext τ k μ
  show (C.S 0 τ).iterative_join k μ = 0
  unfold CoefficientData.iterative_join
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.nonzero_neq_implies_zero τ i, if_neg (by omega)]

theorem operator_well_defined_on_equal_indices {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {nat_matrix_to_real : ℕ} {B : ℝ} (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (a : bounded_measurable_function L)
    {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : product_finite_type → 𝓞 L) :
    ℛ.sieve_map_definition a q (fun o => basis_repr_to_zmod (w.basis_poly_term 1) q (y o)) = ℛ.sieve_map_definition a q' (fun o => basis_repr_to_zmod (w.basis_poly_term 1) q' (y o)) := by
  subst hq
  rfl

theorem norm_invariant_on_equal_indices {w : main_construction_data_additive_combinatorics_sieve L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (t : 𝓞 L) :
    lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) q t) = lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) q' t) := by
  subst hq
  rfl

theorem unit_property_transfer_on_equal_indices {w : main_construction_data_additive_combinatorics_sieve L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : product_finite_type → 𝓞 L)
    (hu : uniform_random_variable fun o => basis_repr_to_zmod (w.basis_poly_term 1) q' (y o)) : uniform_random_variable fun o => basis_repr_to_zmod (w.basis_poly_term 1) q (y o) := by
  subst hq
  exact hu

theorem small_approximation_identity {w : main_construction_data_additive_combinatorics_sieve L} (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (top : product_finite_type → 𝓞 L) {k : ℕ} (hk : k < G.n) :
    (fun o => lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small top k o))) = G.small top k := by
  funext o
  obtain ⟨d, hd⟩ : ∃ d, G.n - k = d + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : G.n - (d + 1) = k := by omega
  simp only [field_data_structure_field_valuation_galois.small, hd, field_data_structure_field_valuation_galois.generic_lift_sequence]
  rw [norm_invariant_on_equal_indices (w := w) (show G.modulus_exponent_shifted k = G.modulus_exponent_shifted (G.n - (d + 1)) by rw [hk']), coeff_reduction_divisor]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {nat_matrix_to_real : ℕ} {B : ℝ}

theorem recursive_function_well_defined_on_equal_inputs (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) (option_elim_nat : ℕ → ℕ)
    [∀ j, NeZero (option_elim_nat j)] {v v' : ℕ → product_finite_type → 𝓞 L} (boolean_component_weight : ∀ j < G.n, v j = v' j) (h : ℕ) :
    truncated_product_def ℛ G a option_elim_nat v h = truncated_product_def ℛ G a option_elim_nat v' h := by
  unfold truncated_product_def span_of_finset_pairwise
  refine congrArg (List.foldr _ _) (List.map_congr_left fun j hj => ?_)
  rw [boolean_component_weight j (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem adjacent_step_bound (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) {c : ℕ} {g : Parameters} {p₀ : place_type_measure_minkowski_constructions L}
    {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ} (C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n)
    (hF : auxiliary_hypotheses_structure w G c (sieve_parameter_context.depth sc m) g p₀ approximation_step_frobenius_approximation_convergence) (hT : ∀ r ≤ G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function r))
    (option_elim_nat : ℕ → ℕ) [∀ j, NeZero (option_elim_nat j)] (v : ℕ → product_finite_type → 𝓞 L)
    (hA : ∀ j < G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted j) ∧ is_admissible_packing w sc m (option_elim_nat j))
    (hU : ∀ j < G.n, uniform_random_variable fun o => basis_repr_to_zmod (w.basis_poly_term 1) (option_elim_nat j) (v j o))
    (hiv : ∀ j < G.n, (fun o => lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) (option_elim_nat j) (v j o))) = v j)
    {k h : ℕ} (hk : k < G.n) (h1 : k ≤ h) (h2 : h ≤ k + 1) :
    w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift v k (G.conditional_sequence_update_recursive_approximation v h k))
      (truncated_product_def ℛ G C.weighted_step_function option_elim_nat v h) := by
  obtain ⟨σ, hσ⟩ := finset_enumeration_bijection.finset_bijective_enumeration (Finset.range G.n)
  have nonunit_preservation : ∀ i, σ i < G.n := fun i => Finset.mem_range.1 (finset_enumeration_bijection.enumeration_mem_finset_enumeration_bijection hσ i)
  let q : Fin (Finset.range G.n).card → ℕ := fun i => if σ i < h then G.modulus_exponent_shifted (σ i) else option_elim_nat (σ i)
  haveI zero_character_bounded_denominator : ∀ i, NeZero (q i) := fun i => by
    show NeZero (ite _ _ _)
    split <;> infer_instance
  let X : ∀ i, product_finite_type → vec_mod_q w.D (q i) := fun i o => basis_repr_to_zmod (w.basis_poly_term 1) (q i) (G.conditional_sequence_update_recursive_approximation v h (σ i) o)
  have h_homogeneous : ∀ i, (fun o => lift_vec_to_O (w.basis_poly_term 1) (X i o)) = G.conditional_sequence_update_recursive_approximation v h (σ i) := by
    intro i
    funext o
    show lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) (q i) (G.conditional_sequence_update_recursive_approximation v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [norm_invariant_on_equal_indices (show q i = G.modulus_exponent_shifted (σ i) from if_pos hi)]
      simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, if_pos hi, coeff_reduction_divisor]
    · rw [norm_invariant_on_equal_indices (show q i = option_elim_nat (σ i) from if_neg hi)]
      simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, if_neg hi]
      exact congrFun (hiv _ (nonunit_preservation i)) o
  have hunif : ∀ i, uniform_random_variable (X i) := by
    intro i
    show uniform_random_variable fun o => basis_repr_to_zmod (w.basis_poly_term 1) (q i) (G.conditional_sequence_update_recursive_approximation v h (σ i) o)
    by_cases hi : σ i < h
    · refine unit_property_transfer_on_equal_indices (show q i = G.modulus_exponent_shifted (σ i) from if_pos hi) _ ?_
      have e : (fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted (σ i)) (G.conditional_sequence_update_recursive_approximation v h (σ i) o)) = G.X (σ i) := by
        funext o
        simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, if_pos hi, coeff_reduction_divisor]
      rw [e]
      exact G.X_k_is_valid_element (nonunit_preservation i)
    · refine unit_property_transfer_on_equal_indices (show q i = option_elim_nat (σ i) from if_neg hi) _ ?_
      simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, if_neg hi]
      exact hU _ (nonunit_preservation i)
  have hadm : ∀ i, is_admissible_packing w sc m (q i) := fun i => by
    show is_admissible_packing w sc m (ite _ _ _)
    split
    · exact (hA _ (nonunit_preservation i)).1
    · exact (hA _ (nonunit_preservation i)).2
  have hcard : (Fintype.card (Fin (Finset.range G.n).card) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin, Finset.card_range]
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by
      haveI := (w.basis_poly_term 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have h0 : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T := hF.card_le
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have key := ℛ.h_main_bound_8 m (fun i => C.weighted_step_function (G.n - σ i)) q X (fun _ => 1) hcard
    (fun i => hT _ (Nat.sub_le _ _)) hadm hunif (fun _ => le_rfl)
  have existence_special_eigenvector : (span_of_finset_pairwise Finset.univ fun i => (1 : ℝ≥0) • ℛ.sieve_map_definition (C.weighted_step_function (G.n - σ i)) (q i) (X i)) =
      truncated_product_def ℛ G C.weighted_step_function option_elim_nat v h := by
    show _ = span_of_finset_pairwise (Finset.range G.n) fun j => if j < h then ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) (G.X j)
      else ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (option_elim_nat j) fun o => basis_repr_to_zmod (w.basis_poly_term 1) (option_elim_nat j) (v j o)
    rw [finset_enumeration_bijection.reindex_finset_enumeration_bijection hσ]
    congr 1
    funext i
    simp only [one_smul, Function.comp]
    show ℛ.sieve_map_definition (C.weighted_step_function (G.n - σ i)) (q i) (fun o => basis_repr_to_zmod (w.basis_poly_term 1) (q i) (G.conditional_sequence_update_recursive_approximation v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [if_pos hi, operator_well_defined_on_equal_indices ℛ _ (show q i = G.modulus_exponent_shifted (σ i) from if_pos hi)]
      congr 1
      funext o
      simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, if_pos hi, coeff_reduction_divisor]
    · rw [if_neg hi, operator_well_defined_on_equal_indices ℛ _ (show q i = option_elim_nat (σ i) from if_neg hi)]
      congr 1
      funext o
      simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, if_neg hi]
  rw [← existence_special_eigenvector]
  refine index_reindexing_preservation.index_reindexing_preserves_property_decidable (fun i => G.index_split k hk (σ i)) ?_ ?_ ?_ ?_ ?_ key
  · intro i j hij
    exact finset_enumeration_bijection.enumeration_injective_finset_enumeration_bijection hσ (G.index_split_injective hk (nonunit_preservation i).le (nonunit_preservation j).le hij)
  · intro i τ
    show C.weighted_step_function (G.n - G.option_sum_elim_to_nat k (G.index_split k hk (σ i))) τ = (1 : ℝ≥0) • C.weighted_step_function (G.n - σ i) τ
    rw [G.index_split_inverse_left hk (nonunit_preservation i).le, one_smul]
  · intro α hα τ
    show C.weighted_step_function (G.n - G.option_sum_elim_to_nat k α) τ = 0
    by_cases hlt : G.option_sum_elim_to_nat k α < G.n
    · exfalso
      obtain ⟨i, hi⟩ := finset_enumeration_bijection.enumeration_surjective_finset_enumeration_bijection hσ (Finset.mem_range.2 hlt)
      exact hα i (by rw [hi, G.index_split_surjective hk α hlt])
    · rw [show G.n - G.option_sum_elim_to_nat k α = 0 by omega, coefficient_zero_index_is_zero]
      rfl
  · intro p
    rw [sieve_parameter_context.depth_n_equals_m hm1 hmn]
    exact (C.S _ _).S_is fun i => C.f_eval_valuation_le_one _ _ i
  · intro i
    rw [G.option_elim_roundtrip v hk h1 h2 (nonunit_preservation i).le]
    exact (h_homogeneous i).symm

theorem telescoping_distance_bound_recursive_approximation_distance_2 (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) {c : ℕ} {g : Parameters} {p₀ : place_type_measure_minkowski_constructions L}
    {cp : ext_group_action_structure w.toExt} (S : dense_embedding_data w.tomasking_structure cp p₀) {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ}
    (C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n) (hF : auxiliary_hypotheses_structure w G c (sieve_parameter_context.depth sc m) g p₀ approximation_step_frobenius_approximation_convergence)
    (hT : ∀ r ≤ G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function r)) (option_elim_nat : ℕ → ℕ) [∀ j, NeZero (option_elim_nat j)] (v : ℕ → product_finite_type → 𝓞 L)
    (hA : ∀ j < G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted j) ∧ is_admissible_packing w sc m (option_elim_nat j))
    (hU : ∀ j < G.n, uniform_random_variable fun o => basis_repr_to_zmod (w.basis_poly_term 1) (option_elim_nat j) (v j o))
    (hiv : ∀ j < G.n, (fun o => lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) (option_elim_nat j) (v j o))) = v j)
    (h_morphism : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift v k (w.twisted_module_map 1 (G.X k))) x →
      w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift v k (v k)) x' →
      dist (S.base_point (g.β.toNNReal • x')) (S.base_point (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist (S.base_point (g.β.toNNReal • truncated_product_def ℛ G C.weighted_step_function option_elim_nat v 0)) (S.base_point (g.β.toNNReal • truncated_product_def ℛ G C.weighted_step_function option_elim_nat v G.n)) ≤
      G.n * g.β / sc.T := by
  rw [mul_div_assoc]
  refine telescoping_distance_bound_recursive_approximation_distance_3 S g.β.toNNReal ℛ G C.weighted_step_function option_elim_nat v (g.β / sc.T) fun k hk => ?_
  have hx := adjacent_step_bound ℛ G C hm1 hmn hF hT option_elim_nat v hA hU hiv hk (Nat.le_succ k) le_rfl
  have hx' := adjacent_step_bound ℛ G C hm1 hmn hF hT option_elim_nat v hA hU hiv hk le_rfl (Nat.le_succ k)
  have e1 : G.conditional_sequence_update_recursive_approximation v (k + 1) k = w.twisted_module_map 1 (G.X k) := by
    simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, if_pos (Nat.lt_succ_self k)]
  have e2 : G.conditional_sequence_update_recursive_approximation v k k = v k := by simp only [field_data_structure_field_valuation_galois.conditional_sequence_update_recursive_approximation, lt_irrefl, if_false]
  rw [e1] at hx
  rw [e2] at hx'
  rw [dist_comm]
  exact h_morphism k hk _ _ hx hx'

end spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_distance_bound_conjunction (c : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (cp : ext_group_action_structure w.toExt) (p₀ : place_type_measure_minkowski_constructions L)
    (S : dense_embedding_data w.tomasking_structure cp p₀) (sc : sieve_parameter_context) (g : Parameters) (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (m : ℕ)
    (C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) :
    1 ≤ m → m ≤ sc.n → auxiliary_hypotheses_structure w G c (sieve_parameter_context.depth sc m) g p₀ approximation_step_frobenius_approximation_convergence → (∀ r ≤ G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function r)) →
    (∀ k < G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted k) ∧ is_admissible_packing w sc m (G.M k)) →
    ((∀ k < G.n, ∀ x x' : w.W.M.F, w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift G.lambda_at_least_100 k (w.twisted_module_map 1 (G.X k))) x →
        w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift G.lambda_at_least_100 k (G.lambda_at_least_100 k)) x' →
        dist (S.base_point (g.β.toNNReal • x')) (S.base_point (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.base_point (g.β.toNNReal • build_moment_sequence_via_M ℛ G C.weighted_step_function)) (S.base_point (g.β.toNNReal • build_moment_sequence_via_range ℛ G C.weighted_step_function)) ≤
        G.n * g.β / sc.T) ∧
    ∀ weakly_in_subalgebra : product_finite_type → vec_mod_q w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (weakly_in_subalgebra = G.R ∨ ∃ j < G.N, weakly_in_subalgebra = G.sign_order_encard_bounds j) →
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    (∀ k < G.n, ∀ x x' : w.W.M.F, w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift (sequence_def w G c' weakly_in_subalgebra) k (w.twisted_module_map 1 (G.X k))) x →
        w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift (sequence_def w G c' weakly_in_subalgebra) k ((sequence_def w G c' weakly_in_subalgebra) k)) x' →
        dist (S.base_point (g.β.toNNReal • x')) (S.base_point (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.base_point (g.β.toNNReal • truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (quotient_mod_v w c' weakly_in_subalgebra)) 0))
          (S.base_point (g.β.toNNReal • build_moment_sequence_via_range ℛ G C.weighted_step_function)) ≤ G.n * g.β / sc.T := by
  intro hm1 hmn hF hT hA
  refine ⟨fun h_morphism => ?_, fun weakly_in_subalgebra mul_inv_cancel_2 c' hc' h_morphism => ?_⟩
  · rw [← truncated_product_special_case ℛ G C.weighted_step_function, ← truncated_product_at_full ℛ G C.weighted_step_function G.M G.lambda_at_least_100]
    exact telescoping_distance_bound_recursive_approximation_distance_2 ℛ G S C hm1 hmn hF hT G.M G.lambda_at_least_100 hA (fun j hj => G.m_k_valid_for_k_le_n hj.le)
      (fun j hj => G.proj_k hj.le) h_morphism
  · have e : ∀ j < G.n, sequence_def w G c' weakly_in_subalgebra j = G.small (quotient_mod_v w c' weakly_in_subalgebra) j := fun j hj => by
      unfold sequence_def
      rw [if_neg hj.ne]
    rw [recursive_function_well_defined_on_equal_inputs ℛ G C.weighted_step_function G.modulus_exponent_shifted (fun j hj => (e j hj).symm) 0, ← truncated_product_at_full ℛ G C.weighted_step_function G.modulus_exponent_shifted (sequence_def w G c' weakly_in_subalgebra)]
    refine telescoping_distance_bound_recursive_approximation_distance_2 ℛ G S C hm1 hmn hF hT G.modulus_exponent_shifted (sequence_def w G c' weakly_in_subalgebra) (fun j hj => ⟨(hA j hj).1, (hA j hj).1⟩)
      (fun j hj => ?_) (fun j hj => ?_) h_morphism
    · rw [e j hj]
      exact (indep_pi_iff.1 (span_finset_pairwise_properties.small_solution_existence_span_finset_pairwise_properties w G weakly_in_subalgebra mul_inv_cancel_2 c')).1 ⟨j, hj⟩
    · rw [e j hj]
      exact small_approximation_identity G (quotient_mod_v w c' weakly_in_subalgebra) hj

end spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
