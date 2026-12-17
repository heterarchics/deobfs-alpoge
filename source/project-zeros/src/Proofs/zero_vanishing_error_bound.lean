module

public import Proofs.filtration_partial_truncation
public import Proofs.convex_combination_expansion
public import Proofs.filtration_measurable_map
public import Proofs.filtration_error_terms
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance
public import Proofs.convex_sum_pairing_bounds
public import Proofs.stabilizer_distance_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem zero_cone_evaluation_bounds_3 (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : w.W.M.F) :=
  fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g

private theorem property_holds_at_zero_zero_vanishing_error_bound (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) : is_nonpositive_on_special_set (0 : w.W.M.F) :=
  additive_combinatorics_sieve.Field.field_galois_approximation.stabilizer_and_nonnegativity_preservation.zero_is_in_cone w

private theorem zero_left_vanishing {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} (x : w.W.M.F) : inner_product_form (0 : w.W.M.F) x = 0 := by
  simp [inner_product_form, norm_from_origin, dist_comm]

theorem main_error_bound_zero_vanishing_error_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    |inner_product_form F.B (matrix_patch F 0) - automorphism_family_distance F.m' (E.weighted_step_function F.v) (F.e 0)| ≤ E.sc.e * E.sc.T ^ 2 := by
  classical
  refine ⟨2, fun E intro_hypothesis F => ?_⟩
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := intro_hypothesis.1
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) norm_inv_two_complex_le_one
  have hm' : 1 ≤ F.m' := le_trans F.m_ge_one F.m_leq_D_n
  have h_main_implication_2 : bounded_measurable_function.is_pull_family E.g F.m' (E.weighted_step_function F.v) := fun τ => by
    obtain ⟨h1, h2, h3⟩ := F.existence_of_threshold_c_top.2.2.2.1 τ
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (le_trans F.m_leq_D_n hk)⟩, h2, h3⟩
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (E.weighted_step_function F.v) :=
    ⟨hm', F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2⟩
  have hte : ∀ j, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) := fun j =>
    ⟨hm', F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have zero_character_bounded_denominator : is_admissible_packing E.w E.sc F.m' (F.S.N 0) := F.adm 0 (Nat.zero_le _)
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    have h1 := ((indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1)
    have h2 := (indep_pair_iff_probabilistic_independence_bounds_3.1 h1).1
    exact (indep_pi_iff (E := fun (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)))).1 h2 |>.1 ⟨0, by omega⟩
  have key : inner_product_form F.B (matrix_patch F 0) = inner_product_form F.B (E.ℛ.sieve_map_definition (F.e 0) (F.S.N 0) (F.X.X 0)) := by
    rcases Nat.eq_zero_or_pos F.r with hr | hr
    · have hS : F.S.r = 0 := F.r_eq.trans hr
      have bilinear_sum_eq : matrix_patch F 0 = 0 := by
        have : IsEmpty (Fin F.S.r) := by rw [hS]; infer_instance
        simp [matrix_patch, main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, Finset.univ_eq_empty, span_of_finset_pairwise]
      have he : F.e 0 = 0 := spectral_index_splitting.error_term_vanishes_beyond_rank F (by omega)
      rw [bilinear_sum_eq, he, E.ℛ.zero]
    · rw [spectral_index_splitting.convex_combination_componentwise F (k := 0) (ceil_t_pow := 0) hr (Or.inl rfl)]
      set option_option_family_morphism : ∀ α : Option (spectral_index_splitting.Spec 0 F.S.r ⊕ Unit), product_finite_type → vec_mod_q E.w.D (F.S.N (spectral_index_splitting.u0_lower_bound 0 F.S.r α)) :=
        fun α => spectral_index_splitting.select_prime_by_index F 0 (spectral_index_splitting.u0_lower_bound 0 F.S.r α) with h_last_mul_zero
      have left_kernel_of_one_minus_eps : uniform_random_variable (fun o α => option_option_family_morphism α o) := by
        have h3 := spectral_index_splitting.triple_decomposition F hr
        have hp := indep_pair_iff_probabilistic_independence_bounds_3.1 h3
        have hN := spectral_index_splitting.span_neq_distinct_points F hr
        have hind := hp.2.2.mono (Y' := fun ω (γ : spectral_index_splitting.Spec 0 F.S.r ⊕ Unit) => spectral_index_splitting.lift_to_Q F 0 γ ω)
          (independent_family_measure.indep_self _) (by
          intro ω ω' h
          have h1 : spectral_index_splitting.T₀ F 0 ω = spectral_index_splitting.T₀ F 0 ω' := congrArg Prod.fst h
          have h2 : F.X.X (0 + 1) ω = F.X.X (0 + 1) ω' := congrArg Prod.snd h
          funext γ
          beta_reduce
          rcases γ with (i | i) | ⟨⟩
          · exact i.elim0
          · rw [spectral_index_splitting.element_at_fin_upper_component]
            exact congrFun (congrArg Prod.snd h1) i
          · rw [spectral_index_splitting.element_at_unit_component]
            exact h2)
        have h_lift_preserves_pair := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hp.1, hN, hind⟩
        have h := independent_family_measure.indep_equiv_map h_lift_preserves_pair
          (Equiv.piOptionEquivProd (β := fun α => vec_mod_q E.w.D (F.S.N (spectral_index_splitting.u0_lower_bound 0 F.S.r α)))).symm
        convert h using 2 with ω
        funext α
        cases α with
        | none =>
          simp only [h_last_mul_zero, spectral_index_splitting.select_prime_by_index, spectral_index_splitting.u0_lower_bound]
          rfl
        | some γ => rfl
      have hU : ∀ α, uniform_random_variable (option_option_family_morphism α) := fun α => ((indep_pi_iff (E := option_option_family_morphism)).1 left_kernel_of_one_minus_eps).1 α
      have hadm : ∀ α, is_admissible_packing E.w E.sc F.m' (F.S.N (spectral_index_splitting.u0_lower_bound 0 F.S.r α)) := fun α =>
        F.adm _ (spectral_index_splitting.spec_index_bounded_by_r F hr α)
      set y : ∀ α : Option (spectral_index_splitting.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        E.ℛ.sieve_map_definition (F.e (spectral_index_splitting.u0_lower_bound 0 F.S.r α)) (F.S.N (spectral_index_splitting.u0_lower_bound 0 F.S.r α)) (option_option_family_morphism α) with hy
      set y' : ∀ α : Option (spectral_index_splitting.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        if α = none then F.B else 0 with hy'
      have mono_exponent_proof : option_option_family_morphism none = F.X.X 0 := by simp [h_last_mul_zero, spectral_index_splitting.select_prime_by_index, spectral_index_splitting.u0_lower_bound]
      have hB : F.B = span_of_finset_pairwise Finset.univ y' := by
        rw [additive_combinatorics_sieve.sum_single_nonzero Finset.univ y' (j := none) (Finset.mem_univ _)]
        · simp [hy']
        · intro i _ hi; simp [hy', hi]
      have h_13 : ∀ α, is_nonpositive_on_special_set (y α) := fun α => E.ℛ.apply_satisfies (option_option_family_morphism α) (hte _) (hadm α) (hU α)
      have primitive_recursive_primitive_recursive_approximation_3 : ∀ α, stabilizer_of_coloring (option_option_family_morphism α) (y α) := fun α => E.ℛ.fix (option_option_family_morphism α) (hte _) (hadm α) (hU α)
      have hBN : is_nonpositive_on_special_set F.B := E.ℛ.apply_satisfies (F.X.X 0) hypotheses_imply_all_satisfying zero_character_bounded_denominator h_log_height_nonneg_4
      have effective_transfer_property_holds : stabilizer_of_coloring (option_option_family_morphism none) F.B := by rw [mono_exponent_proof]; exact E.ℛ.fix (F.X.X 0) hypotheses_imply_all_satisfying zero_character_bounded_denominator h_log_height_nonneg_4
      have nonpos_on_special_2 : ∀ α, is_nonpositive_on_special_set (y' α) := fun α => by
        by_cases h : α = none
        · simp only [hy', h, if_true]; exact hBN
        · simp only [hy', h, if_false]; exact property_holds_at_zero_zero_vanishing_error_bound E.w
      have h_stabilizer_32 : ∀ α, stabilizer_of_coloring (option_option_family_morphism α) (y' α) := fun α => by
        by_cases h : α = none
        · subst h; simp only [hy', if_true]; exact effective_transfer_property_holds
        · simp only [hy', h, if_false]; exact zero_cone_evaluation_bounds_3 E.w _
      have hsum := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum left_kernel_of_one_minus_eps y' y nonpos_on_special_2 h_13 h_stabilizer_32 primitive_recursive_primitive_recursive_approximation_3
      have box_finset_sum_eq : (span_of_finset_pairwise Finset.univ fun α : Option (spectral_index_splitting.Spec 0 F.S.r ⊕ Unit) =>
          E.ℛ.sieve_map_definition (F.e (spectral_index_splitting.u0_lower_bound 0 F.S.r α)) (F.S.N (spectral_index_splitting.u0_lower_bound 0 F.S.r α))
            (spectral_index_splitting.select_prime_by_index F 0 (spectral_index_splitting.u0_lower_bound 0 F.S.r α))) = span_of_finset_pairwise Finset.univ y := rfl
      rw [box_finset_sum_eq]
      conv_lhs => rw [hB]
      rw [hsum, Fintype.sum_option]
      have h_prod_bound : ∑ a : spectral_index_splitting.Spec 0 F.S.r ⊕ Unit, inner_product_form (y' (some a)) (y (some a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [hy', Option.some_ne_none, if_false]
        exact zero_left_vanishing _
      rw [h_prod_bound, add_zero]
      simp only [hy', if_true, hy]
      rw [mono_exponent_proof]
      rfl
  rw [key]
  exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound (R := E.ℛ) hc norm_inv_two_complex_le_one hypotheses_imply_all_satisfying (hte 0) zero_character_bounded_denominator h_log_height_nonneg_4

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound

end
