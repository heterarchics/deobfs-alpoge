module

public import Proofs.sieve_construction
public import Proofs.concentration_bounds
public import Proofs.restricted_function_eval
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finite_sum_convex_fubini
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.option_family_ramification
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def option_dim_selector {M : ℕ} (norm_sup exponential_growth_bounds_4 : ℕ) : Option (Fin M) → ℕ
  | none => norm_sup
  | some _ => exponential_growth_bounds_4

instance option_dim_selector_ne_zero {M norm_sup exponential_growth_bounds_4 : ℕ} [NeZero norm_sup] [NeZero exponential_growth_bounds_4] :
    ∀ i : Option (Fin M), NeZero (option_dim_selector (M := M) norm_sup exponential_growth_bounds_4 i)
  | none => ‹_›
  | some _ => ‹_›

def option_family_selector {D : Type} {M norm_sup exponential_growth_bounds_4 : ℕ} (U : product_finite_type → vec_mod_q D norm_sup) (T : Fin M → product_finite_type → vec_mod_q D exponential_growth_bounds_4) :
    ∀ i : Option (Fin M), product_finite_type → vec_mod_q D (option_dim_selector norm_sup exponential_growth_bounds_4 i)
  | none => U
  | some k => T k

def option_family_equiv_prod_option_family_ramification (D : Type) (M norm_sup exponential_growth_bounds_4 : ℕ) :
    (vec_mod_q D norm_sup × (Fin M → vec_mod_q D exponential_growth_bounds_4)) ≃ ∀ i : Option (Fin M), vec_mod_q D (option_dim_selector norm_sup exponential_growth_bounds_4 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

def option_case_select_on_galois_elements {M : ℕ} (a b : bounded_measurable_function L) : Option (Fin M) → bounded_measurable_function L
  | none => a
  | some _ => b

theorem main_existence_bound_option_family_ramification (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : product_finite_type → vec_mod_q E.w.D F.q,
      uniform_random_variable (fun ω => (X₀ ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)) →
      choice_admissibility E.w.toExt E.sc.T F.Y_sum_component ∧ choice_admissibility E.w.toExt E.sc.T (base_sieve_def F) ∧
        dist (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ ⊞₂ base_sieve_def F)) filtration_data_field_galois_approximation.o ≤ E.A * E.sc.T := by
  intro κ
  obtain ⟨c₁, h₁⟩ := spectral_character_approximation.equidistribution_approximation_bounds.convex_combination_bound_diophantine_approximation_main_10 (L := L) (κ + 1)
  obtain ⟨c₂, h₂⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.existence_of_constants (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM X₀ hU => ?_⟩
  classical
  haveI := F.hq
  haveI := F.hq₁
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  obtain ⟨h_good_regime, -⟩ := h₂ E (hE.mono (le_max_right _ _)) F
  have successor_x : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q₁ := h_good_regime F.y (by simp) F.q₁ (by simp)
  have fs : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q₁ := h_good_regime F.s (by simp) F.q₁ (by simp)
  have cubic_polynomial_log_height_main_inequality : E.parameter_size_constraints_complexity_degree_bounds F.m F.constant_sigma_r F.q := h_good_regime F.constant_sigma_r (by simp) F.q (by simp)
  let shifted_basis_vector : ∀ i, product_finite_type → vec_mod_q E.w.D (option_dim_selector F.q F.q₁ i) := option_family_selector X₀ F.is_bounded_element_bounded_integer_matrix_constructions
  have left_kernel_of_one_minus_eps : uniform_random_variable fun ω i => shifted_basis_vector i ω := by
    have h' := indep_equiv_map hU (option_family_equiv_prod_option_family_ramification E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := indep_pi_iff.1 left_kernel_of_one_minus_eps
  have z_lower_bound_2 : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hp : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ jac_det_field
  have h_m_le_z_3 : (F.M : ℝ) ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hM1 : (F.M : ℝ) + 1 ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have h_card_embeddings : (Fintype.card Empty : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by
    rw [Finset.univ_eq_empty]; exact additive_combinatorics_sieve.finite_sum_empty_eq_zero u
  have entropy_dual_neg : ∀ a : bounded_measurable_function L, E.parameter_size_constraints_complexity_degree_bounds F.m a F.q₁ →
      choice_admissibility E.w.toExt E.sc.T (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) := by
    intro a ha
    have ht := h₁ E h_approx_condition (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.is_bounded_element_bounded_integer_matrix_constructions (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 0) (by rw [Fintype.card_fin]; exact h_m_le_z_3) h_card_embeddings (fun _ => ha)
      (fun k => hX'.1 (some k)) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simpa only [one_smul, h0, op_zero_right] using ht.1
  have hfo : ∀ i, E.parameter_size_constraints_complexity_degree_bounds F.m (option_case_select_on_galois_elements (M := F.M) F.constant_sigma_r F.s i) (option_dim_selector F.q F.q₁ i) := by
    intro i
    rcases i with _ | _
    · exact cubic_polynomial_log_height_main_inequality
    · exact fs
  have max_coefficient_norm := h₁ E h_approx_condition (ν := Option (Fin F.M)) (μ := Empty) F.m (option_case_select_on_galois_elements F.constant_sigma_r F.s) (option_dim_selector F.q F.q₁) shifted_basis_vector
    (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact hM1) h_card_embeddings hfo hX'.1
    (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have hx : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (option_case_select_on_galois_elements F.constant_sigma_r F.s i) (option_dim_selector F.q F.q₁ i) (shifted_basis_vector i)) ∧
      stabilizer_of_coloring (shifted_basis_vector i) (E.ℛ.sieve_map_definition (option_case_select_on_galois_elements F.constant_sigma_r F.s i) (option_dim_selector F.q F.q₁ i) (shifted_basis_vector i)) := by
    intro i
    have hTm : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (option_case_select_on_galois_elements F.constant_sigma_r F.s i) :=
      ⟨(hfo i).1, (hfo i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hfo i).2.2.2.1⟩
    exact ⟨E.ℛ.apply_satisfies (shifted_basis_vector i) hTm (hfo i).2.2.2.2 (hX'.1 i), E.ℛ.fix (shifted_basis_vector i) hTm (hfo i).2.2.2.2 (hX'.1 i)⟩
  haveI : E.w.W.IsDense := E.w.tomasking_structure.is_dense_field_ext
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hX'.2 hx
  have huniv : (Finset.univ : Finset (Option (Fin F.M))) =
      insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; rcases i with _ | _ <;> simp
  have hsum : span_of_finset_pairwise Finset.univ (fun i => E.ℛ.sieve_map_definition (option_case_select_on_galois_elements F.constant_sigma_r F.s i) (option_dim_selector F.q F.q₁ i) (shifted_basis_vector i)) =
      E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ ⊞₂ base_sieve_def F := by
    rw [huniv, independent_sum_insert cone_indep_bounds (by simp) (fun i _ => hmem i),
      additive_combinatorics_sieve.finite_sum_embedding_map cone_indep_bounds _ _ (fun i _ => hmem i)]
    rfl
  have det_diophantine : choice_admissibility E.w.toExt E.sc.T (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ ⊞₂ base_sieve_def F) := by
    rw [← hsum]
    simpa only [one_smul, h0, op_zero_right] using max_coefficient_norm.1
  refine ⟨entropy_dual_neg F.y successor_x, entropy_dual_neg F.s fs, ?_⟩
  refine le_trans (le_of_eq (E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm _)) ?_
  refine (step_function_structure_entropy_decomposition_determinant.le_R E.S.pair_equiv_fin_mul.sub_unit_trivial _).trans ?_
  rw [norm_smul_nnreal]
  exact mul_le_mul_of_nonneg_left det_diophantine.2 (NNReal.coe_nonneg _)

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.option_family_ramification

end
