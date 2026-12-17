module
public import Proofs.field_structure_module_gen
public import Proofs.lattice_point_approx
public import Proofs.bounded_orthogonality
public import Proofs.exp_weighted_pair_construction
public import Proofs.restriction_contraction
public import Proofs.norm_triangle_sieve
public import Proofs.weighted_sum_step_decomposition
public import Proofs.kernel_equivariance_local
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition
public import Proofs.lattice_eval_orthogonal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace index_bound_reindexing

theorem index_bound_property (g : Parameters) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.consistent_weighting (g.interval_indicator_sum i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.pairing_map i →
      ∀ i', (g.pairing_map i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjoint_intervals hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold Parameters.interval_indicator_sum
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold Parameters.interval_indicator_sum
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem distribution_of_negated_shift {D ν κ : Type} [Fintype D] [DecidableEq D] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {X : ∀ γ, product_finite_type → vec_mod_q D (reindexed_Q γ)} (hX : uniform_random_variable fun o γ => X γ o)
    {pos : κ → ν} (hinj : Function.Injective pos) : uniform_random_variable fun o α => X (pos α) o := by
  classical
  let f : (∀ γ, vec_mod_q D (reindexed_Q γ)) →+ (∀ α, vec_mod_q D (reindexed_Q (pos α))) :=
    { toFun := fun x α => x (pos α), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if h : ∃ α, pos α = γ then cast (congrArg (fun γ => vec_mod_q D (reindexed_Q γ)) h.choose_spec)
      (y h.choose) else 0, ?_⟩
    funext α
    have h : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show (if h : ∃ α', pos α' = pos α then cast (congrArg (fun γ => vec_mod_q D (reindexed_Q γ)) h.choose_spec)
      (y h.choose) else 0) = y α
    rw [dif_pos h]
    have key : ∀ (α' : κ) (e : pos α' = pos α), cast (congrArg (fun γ => vec_mod_q D (reindexed_Q γ)) e) (y α') = y α := by
      intro α' e
      obtain rfl := hinj e
      rfl
    exact key _ h.choose_spec
  exact uniform_random_variable.comp hX (surjective_add_hom_is_measurable f hsurj)

end index_bound_reindexing

open index_bound_reindexing in
theorem main_convergence_theorem_field_structure_main_convergence (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation)
      (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → product_finite_type → vec_mod_q w.D ω),
      field_structure_predicates K reindexed_Q a Λ X pos ω W →
    ∀ (k : equiv_relabeling_as_monodromy_matrix) (inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) → (∀ α, loc_action k (W α) = W α) →
      inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o) → global_growth_estimate.Is (fun o α => W α o) → global_growth_estimate.is_compatible_with (fun o γ => X γ o) →
      inductive_hypothesis_statement_inductive_bound_existence.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
    ∀ (hpos : K.U.is_admissible_packing fun α => reindexed_Q (pos α)) (u : (w.A.res p.1.P).M.F),
      (u = 0 ∨ u = w.field_map p (K.U.combine_x (fun α => reindexed_Q (pos α)) hpos fun α => X (pos α))) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top (w.A.res p.1.P)) (global_growth_estimate.tag_negate (w.A.res p.1.P)) u ∧ inner_product_form u (global_growth_estimate.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ global_growth_estimate.top (w.A.res p.1.P))) (u ⊞₂ global_growth_estimate.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P)) (inductive_hypothesis_statement_inductive_bound_existence.tag_negate (w.A.res p.1.P)) u ∧ (∀ C, module_generated_by_family w p W C → 0 ≤ inner_product_form u C) ∧
        norm_from_origin u ≤ r_val ^ 3 := by
  obtain ⟨c₀, hc₀⟩ := lattice_point_approximation_main hH
  refine ⟨c₀, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ X pos ω _ W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_inductive_bound h_inductive_bound_4
    hpos u hu
  have h_sc_lower_bound := K.h_lower_bound_25
  rcases hu with rfl | rfl
  · have hT : k • global_growth_estimate.top (w.A.res p.1.P) = global_growth_estimate.top (w.A.res p.1.P) := by
      rw [partition_block.Is.top h_wronskian_vanish, W_equivariance k h_wronskian_vanish.depends_on]
      congr 1
      funext o α
      exact congrFun (local_witness α) o
    refine ⟨(step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization (top_is_bounded _ global_growth_estimate) 0).2 (by simp), by simp, ?_,
      (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization (top_is_bounded _ inductive_hypothesis_statement_inductive_bound_existence) 0).2 (by simp), fun C _ => by simp, ?_⟩
    · rw [midpoint_zero_left, hT, dist_self]
      exact mul_nonneg (by norm_num) sc.chain_edge_lengths_positive.le
    · rw [norm_zero_normed_cone_structure_3]
      positivity
  · have h_pos_x : uniform_random_variable fun o α => X (pos α) o := distribution_of_negated_shift hG.h_proper_analytic_15 hG.inj
    have exp_nilpotent : ∀ α, uniform_random_variable (X (pos α)) := fun α => (indep_pi_iff.1 h_pos_x).1 α
    obtain ⟨Λ₁, h_extra_10, -⟩ := K.good κ (fun α => reindexed_Q (pos α)) id Function.injective_id hpos
    have e₁ : Λ₁.def_height_bounds_and_constructions_3 (fun α => X (pos α)) = K.U.combine_x (fun α => reindexed_Q (pos α)) hpos (fun α => X (pos α)) :=
      h_extra_10 _ h_pos_x
    have hP2 : 2 ≤ prime_ideal_degree p := (p.1.P).2.two_le
    have hd : (Fintype.card w.D : ℝ) ≤ r_val := by
      have h2 : (2 : ℝ) ≤ prime_ideal_degree p := by exact_mod_cast hP2
      have hlt : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
      calc (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := hlt.le
        _ ≤ (prime_ideal_degree p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
        _ ≤ r_val := K.valuation_nonneg_pow_valuation_int_part_algebraic_laws
    have valuation_bound_estimate_discriminant_solution_decomposition : ∀ α, norm_from_origin (Λ₁.part α (X (pos α))) ≤ r_val ^ 2 := by
      intro α
      have hs := Λ₁.sq_norm_eq_integral_sq α (X (pos α)) (exp_nilpotent α)
      have hn := K.log_y_bound
      have hx := norm_nonneg_normed_cone_structure_3 (Λ₁.part α (X (pos α)))
      have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have iterated_deriv_eq : (Fintype.card w.D : ℝ) ^ 2 ≤ r_val ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
      have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * r_val ^ 2 * r_val := by
        have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2)
        calc 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y
            = 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) := by ring
          _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * r_val := hm
          _ ≤ 2 * r_val ^ 2 * r_val := by nlinarith
      have h4 : norm_from_origin (Λ₁.part α (X (pos α))) ^ 2 ≤ (r_val ^ 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h4
    have h_red : norm_from_origin (K.U.combine_x (fun α => reindexed_Q (pos α)) hpos (fun α => X (pos α))) ≤ r_val ^ 3 := by
      rw [← e₁]
      calc norm_from_origin (Λ₁.def_height_bounds_and_constructions_3 (fun α => X (pos α))) ≤ ∑ α, norm_from_origin (Λ₁.part α (X (pos α))) := by
            unfold main_construction_data_additive_combinatorics_sieve.approximation_data_field_sieve_construction.def_height_bounds_and_constructions_3
            exact norm_triangle_and_sieve_bound.subadditivity_of_weight w _ _
        _ ≤ ∑ _α : κ, r_val ^ 2 := Finset.sum_le_sum fun α _ => valuation_bound_estimate_discriminant_solution_decomposition α
        _ = Fintype.card κ * r_val ^ 2 := by simp
        _ ≤ r_val * r_val ^ 2 := mul_le_mul_of_nonneg_right K.card (by positivity)
        _ = r_val ^ 3 := by ring
    obtain ⟨Λ', h_witt_cond, -⟩ := K.good ν reindexed_Q pos hG.inj hpos
    have e' : Λ'.def_height_bounds_and_constructions_3 X = K.U.combine_x (fun α => reindexed_Q (pos α)) hpos (fun α => X (pos α)) := h_witt_cond X h_pos_x
    have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ prime_power_exponent p := one_le_pow₀ (by exact_mod_cast (le_trans one_le_two hP2))
    have hUs : ∀ α, decreasing_truncated_sequence_prop sc.n (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) ∧ g.consistent_weighting (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) ∧
        ∀ m μ, auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p) m μ ≤ 1 := fun α => by
      obtain ⟨-, h1, h2, -⟩ := sieve_step_bound g (K.iA α) house_one_le_one_house_function_and_theta_polynomials
      exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => h1.2.2.2 m (le_trans sc.n_at_least_one hm)⟩,
        index_bound_property g (K.threshold_le α), h2⟩
    have h0 : decreasing_truncated_sequence_prop sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.consistent_weighting (0 : ℕ → ℝ → ℝ≥0) ∧
        ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
      ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
    have bounded_coeff_sum : ∀ i, decreasing_truncated_sequence_prop sc.n (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) i) ∧
        g.consistent_weighting (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) i) ∧
        ∀ m μ, main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) i m μ ≤ 1 := by
      intro i
      unfold main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset
      split_ifs
      · rw [Function.extend_def]
        split_ifs
        · exact hUs _
        · exact h0
      · exact h0
    have hG' : field_structure_predicates K reindexed_Q (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) Λ' X pos ω W :=
      { delta_mul_bound := le_rfl
        bounded_family_cond := ⟨bounded_coeff_sum, hG.bounded_family_cond.2⟩
        card := hG.card
        h_proper_analytic_15 := hG.h_proper_analytic_15
        squared_norm_general_construction := by
          rw [e']
          have h3 := norm_nonneg_normed_cone_structure_3 (K.U.combine_x (fun α => reindexed_Q (pos α)) hpos (fun α => X (pos α)))
          calc norm_from_origin (K.U.combine_x (fun α => reindexed_Q (pos α)) hpos (fun α => X (pos α))) ^ 2 ≤ (r_val ^ 3) ^ 2 :=
                pow_le_pow_left₀ h3 h_red 2
            _ = r_val ^ 6 := by ring
        inj := hG.inj
        proper_analytic_action_22 := hG.proper_analytic_action_22
        dvd := hG.dvd
        side := hG.side }
    obtain ⟨h1, h2, h3, -, h5, reduction_coordinate_height_dichotomy⟩ :=
      hc₀ c hc cF hcF w sc g r_val σ p κ K ν reindexed_Q _ _ Λ' X pos ω W hG' k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_inductive_bound h_inductive_bound_4
    rw [← e']
    refine ⟨h1, h2, h3, h5, reduction_coordinate_height_dichotomy, ?_⟩
    rw [(restriction_element_map.restriction_preserves_invariants w.tomasking_structure p _).2, e']
    exact h_red

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
