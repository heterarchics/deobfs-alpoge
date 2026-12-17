module

public import Proofs.sieve_parameter_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

section Defs
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (product_finite_type → ZMod q) → W.M.F)

def psi_alpha (X : product_finite_type → ZMod q) (E : product_finite_type → ZMod P) : W.M.F := ρ • yo (shift_label X fun ω => -zmod_to_int_lift E ω) ⊞₂ l • kernel_quotient_path_construction W X
open Classical in
def conditional_modular_form_map (E : product_finite_type → ZMod P) : W.M.F :=
  if h : ∃ X : product_finite_type → ZMod q, uniform_random_variable (computable_pair_computable_function_closure_5_2 X E) then proj_onto_config_range E (psi_alpha l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : product_finite_type → ZMod q} {E : product_finite_type → ZMod P}
theorem negated_E_preserves_property (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 X E)) : uniform_random_variable (shift_label X fun ω => -zmod_to_int_lift E ω) :=
  let ⟨hX, _, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  (mod_shift_preserves_independence hX hi (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).1
include hy
theorem equivariance_under_group_action_sieve_projection_bounds (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 X E)) (g : equiv_relabeling_as_monodromy_matrix) : g • psi_alpha l ρ yo X E = psi_alpha l ρ yo (loc_rename g X) (loc_rename g E) := by
  rw [psi_alpha, smul_add_2, smul_comm, hy g _ (negated_E_preserves_property hu), smul_comm, group_action_on g (indep_pair_iff_probabilistic_independence_bounds_2.1 hu).1.1]
  rfl
theorem lift_satisfies_sieve_projection_bounds (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 X E)) : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X E) (psi_alpha l ρ yo X E) :=
  cond_set_closed_add (scaled_element_satisfies_predicate hy (negated_E_preserves_property hu) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) ρ) (scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence (indep_pair_iff_probabilistic_independence_bounds_2.1 hu).1 (relation_left_projection _ _) l)
theorem conditional_map_equals_lift (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 X E)) : conditional_modular_form_map l ρ yo E = proj_onto_config_range E (psi_alpha l ρ yo X E) := by
  have ex : ∃ X : product_finite_type → ZMod q, uniform_random_variable (computable_pair_computable_function_closure_5_2 X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (sigma_finite_independence_unique ex.choose_spec hu)
  have variable_inl : loc_rename g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have next_n_formula : loc_rename g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [conditional_modular_form_map, dite_eq_left ex, ← projection_is_fixed_point E _ g next_n_formula, barycenter_equivariance_probabilistic_independence_bounds_2, equivariance_under_group_action_sieve_projection_bounds l ρ hy ex.choose_spec, variable_inl, next_n_formula]
theorem conditional_map_is_equivalence : Eqv (conditional_modular_form_map l ρ yo : (product_finite_type → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := exists_independent_surjective (ZMod q) hE.1
  have hu := indep_pair_join_finite hX hE hi
  rw [conditional_map_equals_lift l ρ hy hu, barycenter_equivariance_probabilistic_independence_bounds_2, equivariance_under_group_action_sieve_projection_bounds l ρ hy hu, conditional_map_equals_lift l ρ hy (X := loc_rename g X) (E := loc_rename g E) (hu.loc_rename g)]
theorem additivity_under_independent_data [W.IsDense] {Γ : Type} {Z : product_finite_type → Γ} (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 X E)) (hi : Indep Z (computable_pair_computable_function_closure_5_2 X E)) {a : W.M.F}
    (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_fixed_point Z a) : a ⊞₂ conditional_modular_form_map l ρ yo E = proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z E) (a ⊞₂ psi_alpha l ρ yo X E) := by
  rw [proj_add_independent_left hi (relation_right_projection _ _) hN ha (lift_satisfies_sieve_projection_bounds l ρ hy hu), conditional_map_equals_lift l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : bounded_computable_fn W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : approx_condition_C T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem distance_bound_yo_approximation {Δ : Type} {X : product_finite_type → ZMod q} {A : product_finite_type → Δ} {V : product_finite_type → ℤ} {E : product_finite_type → ZMod (p ^ n)} (hX : uniform_random_variable X)
    (hi : Indep X A) (hV : measurable_wrt V A) (hE : measurable_wrt E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (shift_label X fun ω => V ω - zmod_to_int_lift E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep_trans_right hi fun ω ω' e => by simp only [zmod_to_int_lift, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, int_lift_rounds_back_mod_q, sub_self]
  · have h₁ := int_lift_nonneg E ω
    have h₂ : (zmod_to_int_lift E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast int_lift_le_q E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem approximation_property_of_lift : pairwise_approximate_independence (ρ * δ) (conditional_modular_form_map l ρ yo : (product_finite_type → ZMod (p ^ n)) → W.M.F) fun E => l • kernel_quotient_path_construction W E := fun E E₀ hu => by
  obtain ⟨sub_zero_one, h_action_data, residue_field_alg_instance⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  obtain ⟨X, prob_indep_bound, iX⟩ := exists_independent_surjective (ZMod q) hu.1
  obtain ⟨h_shift_independence, h_indep_7⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift E₀) prob_indep_bound iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨h_indep_surj, h_surj_4⟩ := shift sub_zero_one residue_field_alg_instance (measurable_self E₀)
  obtain ⟨h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := mod_shift_preserves_independence (V := fun ω => -zmod_to_int_lift E ω) prob_indep_bound iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  set E' := fun ω => E ω + E₀ ω with h_k_exists_2
  have i₀ : Indep E₀ (computable_pair_computable_function_closure_5_2 X E) := indep_join_swap iX residue_field_alg_instance
  have h_indep_shift : Indep (shift_label X (zmod_to_int_lift E₀)) (computable_pair_computable_function_closure_5_2 E' E₀) := indep_trans_right h_indep_7 (by rw [h_k_exists_2]; main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have i₁ : Indep E₀ (computable_pair_computable_function_closure_5_2 (shift_label X (zmod_to_int_lift E₀)) E') := indep_join_swap h_indep_shift h_surj_4
  have p₀ := indep_pair_join_finite prob_indep_bound sub_zero_one (indep_trans_right iX (relation_left_projection _ _))
  have p₁ := indep_pair_join_finite h_shift_independence h_indep_surj (indep_trans_right h_indep_shift (relation_left_projection _ _))
  have h_finite_place_log := (loc_implies_of_map (W := W) h_action_data.1).smul l
  have main_upper_bound_expression : stabilizer_of_fixed_point E₀ (l • kernel_quotient_path_construction W E₀) := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 h_action_data.1) l
  have part : measurable_wrt (computable_pair_computable_function_closure_5_2 E₀ E') (computable_pair_computable_function_closure_5_2 E₀ E) ∧ measurable_wrt (computable_pair_computable_function_closure_5_2 E₀ E) (computable_pair_computable_function_closure_5_2 E₀ E') := by
    refine ⟨by rw [h_k_exists_2]; main_implication_chain_3_holds_equivalence_block_matrix_properti, fun ω ω' e => ?_⟩
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, h_k_exists_2] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [add2_comm _ (l • kernel_quotient_path_construction W E₀), add2_comm _ (l • kernel_quotient_path_construction W E₀), additivity_under_independent_data l ρ hy p₁ i₁ h_finite_place_log main_upper_bound_expression, additivity_under_independent_data l ρ hy p₀ i₀ h_finite_place_log main_upper_bound_expression,
    barycenter_well_defined part.1 part.2]
  refine (projection_lipschitz_sieve_projection_bounds _ _ _).trans ?_
  have merge : ∀ {Y : product_finite_type → ZMod q} {L : product_finite_type → ZMod (p ^ n)}, uniform_random_variable (computable_pair_computable_function_closure_5_2 Y L) → Indep E₀ (computable_pair_computable_function_closure_5_2 Y L) →
      l • kernel_quotient_path_construction W E₀ ⊞₂ psi_alpha l ρ yo Y L = ρ • yo (shift_label Y fun ω => -zmod_to_int_lift L ω) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 E₀ Y) := fun {Y L} hY hi => by
    rw [psi_alpha, indep_addition_commute hi h_finite_place_log main_upper_bound_expression (scaled_element_satisfies_predicate hy (negated_E_preserves_property hY) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) ρ)
      (scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence (indep_pair_iff_probabilistic_independence_bounds_2.1 hY).1 (relation_left_projection _ _) l), (independent_gaussian_additivity (indep_trans_right hi (relation_left_projection _ _))).1,
      smul_sup_x]
  have T_r_determine_point : kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 E₀ (shift_label X (zmod_to_int_lift E₀))) = kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 E₀ X) := by
    refine invariant_under_mutual_refinement (by main_implication_chain_3_holds_equivalence_block_matrix_properti) fun ω ω' e => ?_
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, shift_label, zmod_to_int_lift] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, T_r_determine_point]
  refine (boxop_contractive_right _ _ _).trans ?_
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := distance_bound_yo_approximation hj hP hm (V := fun ω => zmod_to_int_lift E ω + zmod_to_int_lift E₀ ω) (E := E') h_val_eq_one ring_homomorphism_composition_special_vectors_and_weights (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (by rw [h_k_exists_2]; main_implication_chain_3_holds_equivalence_block_matrix_properti)
    (fun ω => by simp [int_lift_rounds_back_mod_q, h_k_exists_2]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (zmod_to_int_lift E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast int_lift_le_q E ω
      have h₂ : (zmod_to_int_lift E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast int_lift_le_q E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [int_lift_nonneg E ω, int_lift_nonneg E₀ ω]
  convert carry using 3
  funext ω
  simp only [shift_label]
  push_cast
  ring

theorem distance_bound_under_shift {E E' : product_finite_type → ZMod (p ^ n)} (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    dist (ρ • epsilon_bound_v2 η lam • T.G j E' ⊞₂ conditional_modular_form_map l ρ yo (span_scaled_element E E' p)) (ρ • epsilon_bound_v2 η lam • T.G j E' ⊞₂ conditional_modular_form_map l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨sub_zero_one, h_indep_surj, residue_field_alg_instance⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  obtain ⟨X, prob_indep_bound, iX⟩ := exists_independent_surjective (ZMod q) hu.1
  have fL : measurable_wrt (span_scaled_element E E' p) (computable_pair_computable_function_closure_5_2 E E') := by unfold span_scaled_element; main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨h_basis_ext_2, iL⟩ : uniform_random_variable (span_scaled_element E E' p) ∧ Indep (span_scaled_element E E' p) E' := shift sub_zero_one residue_field_alg_instance (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have i₀ : Indep E' (computable_pair_computable_function_closure_5_2 X E) := indep_join_swap iX residue_field_alg_instance
  have i₁ : Indep E' (computable_pair_computable_function_closure_5_2 X (span_scaled_element E E' p)) := indep_join_swap (indep_trans_right iX (indep_pair_projection fL (relation_right_projection _ _))) iL
  have p₀ := indep_pair_join_finite prob_indep_bound sub_zero_one (indep_trans_right iX (relation_left_projection _ _))
  have p₁ := indep_pair_join_finite prob_indep_bound h_basis_ext_2 (indep_trans_right iX fL)
  have Z_equiv := T.S_G_is j hj.le
  have norm_squared_bound := ((Z_equiv.phi_satisfies_property _ h_indep_surj).smul (epsilon_bound_v2 η lam)).smul ρ
  have constraint_function : stabilizer_of_fixed_point E' (ρ • epsilon_bound_v2 η lam • T.G j E') := cond_set_closed_smul (scaled_element_satisfies_predicate Z_equiv.eqv h_indep_surj (measurable_self _) _) ρ
  have part : measurable_wrt (computable_pair_computable_function_closure_5_2 E' E) (computable_pair_computable_function_closure_5_2 E' (span_scaled_element E E' p)) := fun ω ω' e => by
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, span_scaled_element] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [additivity_under_independent_data l ρ hy p₁ i₁ norm_squared_bound constraint_function, additivity_under_independent_data l ρ hy p₀ i₀ norm_squared_bound constraint_function,
    barycenter_well_defined (Z := computable_pair_computable_function_closure_5_2 E' (span_scaled_element E E' p)) (Z' := computable_pair_computable_function_closure_5_2 E' E) (by unfold span_scaled_element; main_implication_chain_3_holds_equivalence_block_matrix_properti) part]
  refine (projection_lipschitz_sieve_projection_bounds _ _ _).trans ?_
  have merge : ∀ {L : product_finite_type → ZMod (p ^ n)}, uniform_random_variable (computable_pair_computable_function_closure_5_2 X L) → Indep E' (computable_pair_computable_function_closure_5_2 X L) →
      ρ • epsilon_bound_v2 η lam • T.G j E' ⊞₂ psi_alpha l ρ yo X L =
        ρ • (yo (shift_label X fun ω => -zmod_to_int_lift L ω) ⊞₂ epsilon_bound_v2 η lam • T.G j E') ⊞₂ l • kernel_quotient_path_construction W X := fun {L} hL hi => by
    rw [psi_alpha, (isometry_and_assoc_independent hi norm_squared_bound constraint_function (scaled_element_satisfies_predicate hy (negated_E_preserves_property hL) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) ρ)
      (scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence prob_indep_bound (relation_left_projection _ _) l)).2, smul_sup_x, add2_comm (ρ • epsilon_bound_v2 η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (boxop_contractive_right _ _ _).trans ?_
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := mod_shift_preserves_independence (V := fun ω => -zmod_to_int_lift E ω) prob_indep_bound iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨sum_problem_instance_parameters, i₂⟩ := mod_shift_preserves_independence (V := fun ω => -(p * zmod_to_int_lift E' ω)) h_val_eq_one ring_homomorphism_composition_special_vectors_and_weights (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have two := hP.two _ E' (indep_pair_join_finite h_val_eq_one h_indep_surj (indep_trans_right ring_homomorphism_composition_special_vectors_and_weights (relation_right_projection _ _)))
  have carry := distance_bound_yo_approximation hj hP hm (V := fun ω => zmod_to_int_lift E ω + p * zmod_to_int_lift E' ω) (E := span_scaled_element E E' p) sum_problem_instance_parameters i₂ (by main_implication_chain_3_holds_equivalence_block_matrix_properti) fL
    (fun ω => by simp [int_lift_rounds_back_mod_q, span_scaled_element]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (zmod_to_int_lift E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast int_lift_le_q E ω
      have h₂ : (p : ℝ) * (zmod_to_int_lift E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast int_lift_le_q E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (zmod_to_int_lift E' ω : ℝ) := mul_nonneg (by positivity) (int_lift_nonneg E' ω)
      push_cast
      constructor <;> linarith [int_lift_nonneg E ω]
  rw [show (shift_label (shift_label (shift_label X fun ω => -zmod_to_int_lift E ω) fun ω => -(p * zmod_to_int_lift E' ω)) fun ω => zmod_to_int_lift E ω + p * zmod_to_int_lift E' ω - zmod_to_int_lift (span_scaled_element E E' p) ω) =
    shift_label X fun ω => -zmod_to_int_lift (span_scaled_element E E' p) ω from funext fun ω => by simp only [shift_label]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((boxop_contractive_right _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
