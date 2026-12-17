module
public import Proofs.diophantine_approximation_stability
public import Proofs.diophantine_approximation_close_points
public import Proofs.chinese_remainder_decomposition
public import Proofs.approximant_distance_bound
public import Proofs.galois_field_decomposition
public import Proofs.indexed_set_disjointness
public import Proofs.good_tower_construction
public import Proofs.eval_linear_combination
public import Proofs.approx_distance_bound_2
public import Proofs.density_estimate_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.indexed_set_covering_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_covering_bound_indexed_set_covering_construction (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (f : main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.filtration_data_field_galois_approximation m r f →
      E.approximation_property_diophantine_approximation_main_10 m r (E.Z ^ k)⁻¹ (E.mk_word f) := by
  intro k
  obtain ⟨k', c₁, h_param_13⟩ := main_structure_spectral_character_approximation.main_contradiction_theorem (L := L) 3 k
  obtain ⟨c₂, cF, hIp⟩ := density_estimate_extension.main_density_estimate_density_estimate_extension hH k'
  obtain ⟨c₃, h_ineq_bound⟩ := density_estimate_extension.approximation_distance_bound_density_estimate_extension (L := L) k'
  obtain ⟨c₄, hB⟩ := density_estimate_extension.nonempty_solution_existence (L := L) cF
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r f h1 witt_map_eq hmn hr hch => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hδ : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos jac_det_field) _)
  obtain ⟨F, hF, rfl⟩ := hch
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · intro _ X H _
    have h0 : E.mk_word (F 0) = 0 := by
      rw [hF.1]
      funext τ j μ
      simp [main_structure_spectral_character_approximation.mk_word]
    simp only [h0, main_structure_spectral_character_approximation.eval_S, E.ℛ.zero, dist_self]
    exact hδ.le
  · obtain ⟨K⟩ := hB E h_e4_ne_zero m r F h1 witt_map_eq hmn hr1 hr hF
    have hn : K.G.n = r := K.n_eq
    have h_lin_indep_3 : r ≤ ⌈E.Z ^ 5⌉₊ := by
      have h_iterate_product_bound_2 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
      exact_mod_cast (hr.trans h_iterate_product_bound_2).trans (Nat.le_ceil _)
    set A : Fin 2 → product_finite_type → vec_mod_q E.w.D E.top := fun j ω =>
      basis_repr_to_zmod (E.w.basis_poly_term 1) E.top (E.w.twisted_module_map 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (K.H j) ω) with hA
    have h_lift_preserves_pair : ∀ j : Fin 2, uniform_random_variable fun ω => (K.Ê ω, K.H j ω) := by
      intro j
      have hU := K.unit_interval_measure
      fin_cases j
      · exact independent_family_measure.indep_fst (E' := fun ω => (K.H 1 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (independent_family_measure.indep_equiv_map hU
            { toFun := fun x => ((x.1, x.2.1), x.2.2), invFun := fun y => (y.1.1, y.1.2, y.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
      · exact independent_family_measure.indep_fst (E' := fun ω => (K.H 0 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (independent_family_measure.indep_equiv_map hU
            { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)),
              invFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hD : ∀ j : Fin 2, uniform_random_variable (A j) ∧ ∀ ω, E.w.twisted_module_map 1 (A j) ω =
        E.w.twisted_module_map 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (K.H j) ω :=
      fun j => density_estimate_extension.eval_linear_combination_identity E h_lin_indep_3 K.Ê (K.H j) (h_lift_preserves_pair j)
    have h_sum_le_tower : ∀ j : Fin 2, probability_x (fun ω => E.w.twisted_module_map 1 (A j) ω ≠
        E.w.twisted_module_map 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (K.H j) ω) ≤ E.sc.τ / 4 := by
      intro j
      have homogeneous_form_eval_diophantine_approximation_main_2 : (fun ω => E.w.twisted_module_map 1 (A j) ω ≠
          E.w.twisted_module_map 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (K.H j) ω) = fun _ => False :=
        funext fun ω => by simp [(hD j).2 ω]
      have h0 : probability_x (fun _ : product_finite_type => False) = 0 := by simp [probability_x]
      rw [homogeneous_form_eval_diophantine_approximation_main_2, h0]
      exact div_nonneg E.sc.tau_positive_2.le (by norm_num)
    have hip : ∀ j : Fin 2, automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r)) - (E.Z ^ k')⁻¹ ≤
        inner_product_form (E.S.residual_map (lattice_approximation_and_height_bounds.build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) (E.eval_S (E.mk_word (F r)) E.top (A j)) := by
      intro j
      refine hIp E h_prob_indep_bound_5 m r F h1 witt_map_eq hmn hr1 hr hF cF le_rfl K j (A j) (hD j).1 ?_
      have e : (fun ω => E.w.twisted_module_map 1 (A j) ω ≠
          E.w.twisted_module_map 1 (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) ω) =
          fun ω => E.w.twisted_module_map 1 (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) ω ≠
            E.w.twisted_module_map 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (K.H j) ω := by
        funext ω
        rw [(hD j).2 ω, ne_comm]
      rw [e]
      exact K.agree j
    have hpre : ∀ s ≤ r, E.bounded_increment_path m s F := fun s hs =>
      ⟨hF.1, fun i hi => hF.2.1 i (lt_of_lt_of_le hi hs), fun i hi => hF.2.2 i (le_trans hi hs)⟩
    have h_main_implication_2 : ∀ s ≤ r, bounded_measurable_function.is_pull_family E.g m (E.mk_word (F s)) := fun s hs => construction_preserves_property_indexed_set_covering_construction E ⟨F, hpre s hs, rfl⟩
    have unit_factorization_2 : ∀ i : {k : Fin K.G.n // 1 ≤ k.1}, E.parameter_size_constraints_complexity_degree_bounds m (K.C.weighted_step_function (K.G.n - i.1.1)) (K.G.modulus_exponent_shifted i.1.1) := by
      intro i
      refine ⟨h1, hmn, witt_map_eq, ?_, (K.adm i.1.1 i.1.2).1⟩
      rw [K.step_value_eq_word _ (Nat.sub_le _ _)]
      exact h_main_implication_2 _ (le_trans (Nat.sub_le _ _) hn.le)
    have hcard : (Fintype.card {k : Fin K.G.n // 1 ≤ k.1} : ℝ) ≤ E.Z ^ 3 := by
      refine le_trans ?_ hr
      have hc := Fintype.card_subtype_le (fun k : Fin K.G.n => 1 ≤ k.1)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc.trans hn.le
    exact h_param_13 E h_approx_condition m r (E.mk_word (F r)) (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.weighted_step_function (K.G.n - i.1.1))
      (fun i => K.G.modulus_exponent_shifted i.1.1) (fun i => K.G.X i.1.1) K.Ê (K.H 0) (K.H 1) (A 0) (A 1)
      (E.S.residual_map (lattice_approximation_and_height_bounds.build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) hcard h1 witt_map_eq hmn (h_main_implication_2 r le_rfl) hr unit_factorization_2 K.unit_interval_measure (hD 0).1 (hD 1).1
      (h_sum_le_tower 0) (h_sum_le_tower 1) (h_ineq_bound E w_unipotent m r F h1 witt_map_eq hmn hr1 hr hF cF K) (hip 0) (hip 1)

end spectral_character_approximation.indexed_set_covering_construction

end
