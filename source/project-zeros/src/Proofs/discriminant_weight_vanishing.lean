module
public import Proofs.restricted_function_eval
public import Proofs.measurable_partition_fiber
public import Proofs.field_independence_counting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.discriminant_weighted_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem discriminant_positive_discriminant_weighted_bounds (E : main_structure_spectral_character_approximation L) : (0 : ℝ) < E.A := by
  have hβ := E.g.beta_pos_x
  have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ one_point_weighted_sum_probabilistic_independence_bounds).le]
  exact mul_pos hβ one_point_weighted_sum_probabilistic_independence_bounds

theorem field_condition (E : main_structure_spectral_character_approximation L) (F : E.construction_parameters_structure) : E.parameter_size_constraints_complexity_degree_bounds F.m F.c F.q := by
  have hr := F.r_le
  refine ⟨F.m_ge_one, F.m_le_n, F.m_le_z, main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold main_structure_spectral_character_approximation.multi_pair_truncation
    split_ifs
    · exact zero_le_one
    · exact Real.toNNReal_le_one.2 ((div_le_one (discriminant_positive_discriminant_weighted_bounds E)).2 (F.filtration_bound k))
    · exact zero_le_one
  · intro τ j k
    unfold main_structure_spectral_character_approximation.multi_pair_truncation
    split_ifs
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.sigma_antitone (Nat.le_succ k)) (discriminant_positive_discriminant_weighted_bounds E).le)
      | (rename_i ha hb; exact absurd ⟨ha.1, ha.2.1, by omega⟩ hb)
  · intro τ j k hk
    unfold main_structure_spectral_character_approximation.multi_pair_truncation
    split_ifs with h0 h1
    · rfl
    · exact absurd h1.2.2 (by omega)
    · rfl

theorem vanishing_weight_independence (E : main_structure_spectral_character_approximation L) (F : E.construction_parameters_structure) (w : Fin F.M → ℝ≥0) (j : Fin F.M) (hw : w j = 0) :
    stabilizer_of_coloring (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω)) (F.idempotent_decomposition_properties w) := by
  obtain ⟨-, -, four_k_eq, -⟩ := vector_properties F
  have hc := field_condition E F
  have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.c := ⟨hc.1, hc.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hc.2.2.2.1⟩
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.measurable_product_map E.w Finset.univ fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    exact filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _
  · refine weighted_triple_approximation.scalar_mul_preserves_vanishing ?_ (w i)
    refine (E.ℛ.fix (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions i)) hT F.adm (four_k_eq i)).mono ?_
    intro ω ω' h
    have h1 : F.X ω = F.X ω' := congrArg Prod.fst h
    have h3 : F.is_bounded_element_bounded_integer_matrix_constructions i ω = F.is_bounded_element_bounded_integer_matrix_constructions i ω' := congrFun (congrArg Prod.snd h) ⟨i, hij⟩
    exact congrArg₂ (fun (a : vec_mod_q E.w.D F.q) (b : vec_mod_q E.w.D F.q₁) j => a j + (((b j).val : ℕ) : ZMod F.q)) h1 h3

end spectral_character_approximation.main_structure_spectral_character_approximation.discriminant_weighted_bounds

end
