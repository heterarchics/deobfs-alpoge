import Proofs.sieve_embedding_height_aliases
import Proofs.group_action_invariance
import Proofs.sup_convolution_lattice
import Proofs.normed_cone_structure_laws
import Proofs.geodesic_convexity
import Proofs.int_sieve_bilinear_axioms
import Proofs.diagram_eval_lipschitz
import Proofs.orthogonal_pair_projection

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace distance_squared_lower_bounds
theorem sup_additivity_of_projection {L : Type*} [valued_complete_lattice L] (u w : step_function_structure_entropy_decomposition_determinant L) : (u ⊞₂ w).shift_by_neg_mean = u.shift_by_neg_mean ⊞₂ w.shift_by_neg_mean := by
  symm
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem squared_bound_from_linear {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)
theorem dist_squared_lower_bound_distance_squared_lower_bounds_3 {x x' : step_function_structure_entropy_decomposition_determinant 𝔏} {c : ℝ} (h : v.b x' (v.scale_selection x) - inner_product_form x.shift_by_neg_mean x'.shift_by_neg_mean ≤ c)
    (h' : v.b x (v.scale_selection x') - inner_product_form x'.shift_by_neg_mean x.shift_by_neg_mean ≤ c) :
    dist x.shift_by_neg_mean x'.shift_by_neg_mean ^ 2 - 6 * c - 4 * (norm_from_origin x.shift_by_neg_mean * √c) ≤ dist (v.scale_selection x) (v.scale_selection x') ^ 2 := by
  have short : ∀ y z, dist (v.scale_selection y) (v.scale_selection z) ≤ dist y.shift_by_neg_mean z.shift_by_neg_mean := fun y z => (v.norm_map_lipschitz_and_bilinear_bounds y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').shift_by_neg_mean = x.shift_by_neg_mean ⊞₂ (2 : ℝ≥0) • x'.shift_by_neg_mean := by
    rw [sup_additivity_of_projection, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
  have h_inner_prod_ineq : inner_product_form x.shift_by_neg_mean x'.shift_by_neg_mean + 2 * norm_from_origin x'.shift_by_neg_mean ^ 2 ≤ inner_product_form x'.shift_by_neg_mean (x.shift_by_neg_mean ⊞₂ (2 : ℝ≥0) • x'.shift_by_neg_mean) := by
    have := inner_add_le_right x'.shift_by_neg_mean x.shift_by_neg_mean ((2 : ℝ≥0) • x'.shift_by_neg_mean)
    rwa [bregman_smul_right, dist_self_eq_norm_sq, dist_symm_normed_cone_structure, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.scale_selection (x ⊞₂ x')) (v.scale_selection x) ≤ norm_from_origin x'.shift_by_neg_mean := E.global_zeta_properties.translation_distance_bound_group_action_invariance v x x'
  have d₁₂ : dist (v.scale_selection (x ⊞₂ x')) (v.scale_selection (x ⊞₂ (2 : ℝ≥0) • x')) ≤ norm_from_origin x'.shift_by_neg_mean := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.shift_by_neg_mean = x'.shift_by_neg_mean ⊞₂ x'.shift_by_neg_mean := by
      simpa only [one_smul, one_add_one_eq_two] using (midpoint_smul_add 1 1 x'.shift_by_neg_mean).symm
    rw [two, sup_additivity_of_projection, e]
    simpa only [dist_self, zero_add, dist_self_add_eq_norm] using shift_isometry x.shift_by_neg_mean x'.shift_by_neg_mean x.shift_by_neg_mean
        (x'.shift_by_neg_mean ⊞₂ x'.shift_by_neg_mean)
  have h_shifted_norm_bound : norm_from_origin x'.shift_by_neg_mean ^ 2 - 2 * (c / 2) ≤
      (dist (v.scale_selection x) (v.scale_selection (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine squared_bound_from_linear ?_
    have realized_L_lipschitz := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b v x' (v.scale_selection x) (v.scale_selection (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.parallelogram_and_inner_product_inequality x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have of_target : dist (v.scale_selection (x ⊞₂ x')) (mid (v.scale_selection x) (v.scale_selection (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((midpoint_distance_inequality_convex_geometry_busemann _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have tail_span : norm_from_origin x.shift_by_neg_mean ^ 2 - 2 * (c + norm_from_origin x.shift_by_neg_mean * √c) ≤
      dist (v.scale_selection x') (mid (v.scale_selection x) (v.scale_selection (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine squared_bound_from_linear ?_
    have realized_L_lipschitz := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b v x (v.scale_selection x') (v.scale_selection (x ⊞₂ x')))).1
    have low := (v.parallelogram_and_inner_product_inequality x (x ⊞₂ x')).1
    have sup := inner_add_le_right x.shift_by_neg_mean x.shift_by_neg_mean x'.shift_by_neg_mean
    have triangular_map := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.scale_selection x') (v.scale_selection (x ⊞₂ x')) _).trans
      (add_le_add le_rfl of_target)) (norm_nonneg_normed_cone_structure_2 x.shift_by_neg_mean)
    rw [sup_additivity_of_projection] at low
    rw [dist_self_eq_norm_sq] at sup
    rw [dist_symm_normed_cone_structure] at h'
    linarith
  have side : dist (v.scale_selection x') (v.scale_selection (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤
      norm_from_origin x.shift_by_neg_mean ^ 2 + norm_from_origin x'.shift_by_neg_mean ^ 2 + 2 * inner_product_form x.shift_by_neg_mean x'.shift_by_neg_mean := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_formula_geodesic_square_embedding, norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, NNReal.coe_ofNat]
    linarith
  have cn := midpoint_distance_inequality_convex_geometry_busemann (v.scale_selection x) (v.scale_selection (x ⊞₂ (2 : ℝ≥0) • x')) (v.scale_selection x')
  rw [dist_sq_formula_geodesic_square_embedding, dist_comm]
  linarith
end distance_squared_lower_bounds

theorem bilinear_convexity_bound_alias_holds : bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_2 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.parallelogram_and_inner_product_inequality x x').1)
      (dist_symm_normed_cone_structure x.shift_by_neg_mean x'.shift_by_neg_mean ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).shift_by_neg_mean = mid x.shift_by_neg_mean x'.shift_by_neg_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, distance_squared_lower_bounds.sup_additivity_of_projection, mid_eq_half_smul_midpoint, one_div]
  have sup_icIci_family : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.scale_selection ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.scale_selection x) ≤ 1 / 2 * dist x.shift_by_neg_mean x'.shift_by_neg_mean := by
    refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, geodesic_dist_from_start _ _ sup_icIci_family]
  have d₂ : dist (v.scale_selection ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.scale_selection x') ≤ (1 - 1 / 2) * dist x.shift_by_neg_mean x'.shift_by_neg_mean := by
    refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
    rw [mean, mid, geodesic_dist_to_end _ _ sup_icIci_family]
  have of_target : dist (v.scale_selection ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.scale_selection x) (v.scale_selection x')) ≤
      √(2 * c + norm_from_origin x.shift_by_neg_mean * √c) := by
    refine Real.le_sqrt_of_sq_le ((midpoint_distance_inequality_convex_geometry_busemann _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := distance_squared_lower_bounds.dist_squared_lower_bound_distance_squared_lower_bounds_3 v h h'
    linarith
  have extended_config_implies_main := v.b_is_additive T (v.scale_selection x) (v.scale_selection x') _ sup_icIci_family
  have realized_L_lipschitz := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b v T (v.scale_selection ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))
      (mid (v.scale_selection x) (v.scale_selection x')))).1
  have := mul_le_mul_of_nonneg_left of_target (norm_nonneg_normed_cone_structure_2 T.shift_by_neg_mean)
  rw [mid] at realized_L_lipschitz this
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)

namespace coprime_weight_combination

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem zero_is_triple {τ : Type} (Z : τ → integer_valued_function) : twisted_all_steps_in_complement Z Z 0 := by
  simp [twisted_all_steps_in_complement, probabilistic_independence_bounds.probability_x]

theorem coprime_inl_component [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    compatible_weight_pair (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (sum_elim_weight w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [submodule_x, Fintype.sum_sum_type, sum_elim_weight]

theorem coprime_inr_component [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    compatible_weight_pair (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (sum_elim_weight w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [submodule_x, Fintype.sum_sum_type, sum_elim_weight]

theorem coprime_preserved_under_combination {A : masking_structure} (P : A.pair_type_of_A_F) (w : σ → 𝒜 → A.computable_with_exp_bound) (w' : σ' → 𝒜' → A.computable_with_exp_bound)
    (hw : polynomial_vanishes_on_weight_matrix P w) (hw' : polynomial_vanishes_on_weight_matrix P w') : polynomial_vanishes_on_weight_matrix P (sum_elim_weight w w') := by
  unfold polynomial_vanishes_on_weight_matrix matrix_submodule_retraction at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ))
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, sum_elim_weight]

end coprime_weight_combination

theorem main_result_33 : implication_chain_to_sieve_bilinear_intersection_axioms_4 := by
  intro embedding_exists_alias_2 approx_implies_alias A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP morphism_evaluation_at_points hZ' h
    h' ht
  have hF := coprime_weight_combination.coprime_preserved_under_combination P w w' h.1 h'.1
  have local_transfer : ∀ {τ : Type} [Fintype τ] (X : τ → integer_valued_function), transformed_process 1 X = X :=
    fun X => funext fun _ => probabilistic_independence_bounds.kernel_distance_bounds.action_one_id _
  have hl : S.approximation_property_sieve_approximation_properties_3 P (Sum.elim Z Z') (sum_elim_weight w w' ∘ Sum.inl) a y e p := by
    have := (approx_implies_alias S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 morphism_evaluation_at_points
      (by rw [local_transfer]; exact coprime_weight_combination.zero_is_triple Z) (coprime_weight_combination.coprime_inl_component w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.approximation_property_sieve_approximation_properties_3 P (Sum.elim Z Z') (sum_elim_weight w w' ∘ Sum.inr) a' y' e' p := by
    have := (approx_implies_alias S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [local_transfer]; exact coprime_weight_combination.zero_is_triple Z') (coprime_weight_combination.coprime_inr_component w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.approximation_property_sieve_approximation_properties_3 P (Sum.elim Z Z') (sum_elim_weight w w') (sum_type_weight a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((embedding_exists_alias_2 S P (sum_elim_weight w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.approximation_property_sieve_approximation_properties_3 P (Sum.elim Z Z') (sum_elim_weight w w') (sum_type_weight (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((embedding_exists_alias_2 S P (sum_elim_weight w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (approx_implies_alias S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : sum_type_weight a (0 : σ' × Fin n → ℝ≥0) + sum_type_weight 0 a' = sum_type_weight a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [sum_type_weight]
  rwa [hw] at hsum

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem log_bound_inequality_sieve_bilinear_intersection_axioms {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ∧
      z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ z / 2 + Real.log 2 := by
  have hm : auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have monomial_degree_lt : (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have integrality_result : Real.exp (z / 2) < auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have nonvanishing_log_representation : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) monomial_degree_lt
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem binary_tree_cardinality_bound (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z).card ≤ 2 ^ p
  | 0, z => by simp [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset]
  | p + 1, z => by
    simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (binary_tree_cardinality_bound x p _) (binary_tree_cardinality_bound x p _))

private theorem tree_element_approximation_bound {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_bound_inequality_sieve_bilinear_intersection_axioms hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem main_result_dyadic_partition_bound : dyadic_partition_bound_alias := by
  intro x p z hx hz
  refine ⟨binary_tree_cardinality_bound x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := tree_element_approximation_bound hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

section

open NumberField Module
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem padic_val_log_bound_sieve_bilinear_intersection_axioms_3 (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem opaque_condition_i_implies_existence : implication_prop_sieve_bilinear_intersection_axioms := by
  intro h_prime_splitting_finite A n S₀ ξ f_is_additive hκ cont
  obtain ⟨-, h_factorization_4, -⟩ := h_prime_splitting_finite A.F
  choose s hs using h_factorization_4
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      f_is_additive := f_is_additive
      W := S₀.W.sigma s
      pmin := S₀.pmin
      linear_poly_t := S₀.linear_poly_t
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      kappa_nonneg := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      quadratic_fourier_condition := S₀.quadratic_fourier_condition
      hensel_lift_main := S₀.hensel_lift_main
      η := S₀.η
      one_le := S₀.one_le
      h_eta_pos_3 := S₀.h_eta_pos_3 },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have boolean_component_weight := padic_val_log_bound_sieve_bilinear_intersection_axioms_3 S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have linear_le_tower := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have cons_le_sum_pairs : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [algebraic_cocycle_data.card, masking_structure.dim, normalized_log_discriminant_algebraic_number_theory_minkowski]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace lattice_weighted_bounds
section Weights
variable {n : ℕ} (j : Fin n)
theorem false_indicator_evaluation_leq (l : ℕ) : tag_of (fun i => indicator_pair_function j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [tag_of, Finset.sum_eq_single j (fun i _ h => by simp [indicator_pair_function, h]) (by simp)]
  simp [indicator_pair_function]
theorem fin_sum_single_indicator {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem counting_function_value (l : ℕ) : tag_of (fun i => indicator_pair_function j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [tag_of, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [indicator_pair_function, if_true]; split_ifs <;> rfl, fin_sum_single_indicator j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem complement_indicator_relation : interleave_condition (fun i => indicator_pair_function j (false, i)) fun i =>
    indicator_pair_function j (true, i) := fun l => by
  simp only [false_indicator_evaluation_leq, counting_function_value]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem sub_rank_eq_card (κ : ℝ) :
    measure_minkowski_constructions.top_val n κ (fun i => indicator_pair_function j (false, i)) - measure_minkowski_constructions.top_val n κ
        (fun i => indicator_pair_function j (true, i)) = κ := by
  rw [measure_minkowski_constructions.top_val, measure_minkowski_constructions.top_val, Finset.sum_eq_single j (fun i _ h => by simp [indicator_pair_function, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [indicator_pair_function, if_true]; split_ifs <;> simp, fin_sum_single_indicator j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [indicator_pair_function]
    ring
  · simp [indicator_pair_function, Nat.eq_zero_of_not_pos h]
theorem kappa_sandwich_bound {A : masking_structure} (S : algebraic_cocycle_data A n) :
    S.κ ≤ weighted_distance S (indicator_pair_function j) 0 ^ 2 ∧ weighted_distance S (indicator_pair_function j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (indicator_pair_function j q : ℝ)) ^ 2 := by
  have drop_first_var_aeval := S.kappa_nonneg
  have g_at_base : ∀ x y, 0 ≤ inner_product_of_up_maps_formula Bool n S.κ x y := fun x y => by unfold inner_product_of_up_maps_formula; split_ifs <;> positivity
  have g1 : ∀ x y, inner_product_of_up_maps_formula Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold inner_product_of_up_maps_formula
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ drop_first_var_aeval
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (indicator_pair_function j x : ℝ) * inner_product_of_up_maps_formula Bool n S.κ x y * indicator_pair_function j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g_at_base x y)) (NNReal.coe_nonneg _)
  simp only [weighted_distance, atom_collection, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (indicator_pair_function j x : ℝ) * inner_product_of_up_maps_formula Bool n S.κ x y * indicator_pair_function j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [indicator_pair_function, inner_product_of_up_maps_formula, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left drop_first_var_aeval (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (indicator_pair_function j x).coe_nonneg (indicator_pair_function j y).coe_nonneg)
    linarith
end Weights

def half_module {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def weight_nnratio {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem shift_summation_property {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    compatible_weight_pair (fun v => v + shift N v) (half_module w 0) (half_module w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [submodule_x, half_module, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem matrix_shift_decomposition {A : masking_structure} {𝒜 : Type} (P : A.pair_type_of_A_F) (w : 𝒜 → A.computable_with_exp_bound) (s : A.computable_with_exp_bound) :
    (Matrix.of fun α l => P.2 (half_module w s α l)) =
      matrix_row_update_add (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (half_module w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [half_module, matrix_row_update_add]
theorem piecewise_sum_formula_lattice_weighted_bounds {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem weight_nnratio_sum (K : ℕ) : ∑ v : Fin (K + 2), (weight_nnratio v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold weight_nnratio; split_ifs <;> simp, piecewise_sum_formula_lattice_weighted_bounds]
  ring
theorem metric_sum_lower_bound_lattice_weighted_bounds_3 (sup_icIci_family : katet_midpoint_distance_bound) {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (poly_f : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, norm_from_origin (z v) = r) (hy : ∀ v, norm_from_origin (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (weight_nnratio v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [piecewise_sum_formula_lattice_weighted_bounds]
    field_simp
    ring
  · have triangular_map := dist_triangle (u v) (weight_nnratio v • y v) (z v)
    have hu := hu v
    unfold weight_nnratio at triangular_map hu
    split_ifs at triangular_map hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at triangular_map hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) poly_f.le
    · have := sup_icIci_family (y v) (z v) r e (hz v) (hd v) poly_f he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) poly_f.le
theorem h_S_h_upper_bound {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (drop_first_var_aeval : 0 ≤ k) (e0 : 0 ≤ e) (existence_algebraic_additive_map : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (quaternion_complex_linear_matrix : 0 ≤ G) (wronskian_valuation_bounds : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg drop_first_var_aeval (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos existence_algebraic_additive_map)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) drop_first_var_aeval
end lattice_weighted_bounds

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end
