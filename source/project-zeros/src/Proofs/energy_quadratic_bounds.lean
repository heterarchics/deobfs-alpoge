module
public import Proofs.rat_integral_functional
public import Proofs.step_projection_volume
public import Proofs.lattice_discriminant_bounds
public import Proofs.step_sequence_approximation

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds matrix_step_filtration_foundations
namespace energy_lower_bounds_and_inequality_chains
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) {k : ℕ} (E : h.matrix_family_structure k)

theorem energy_lower_bound_via_quadratic_form {p : L × L} (hp : p ≠ 0) :
    E.mk_step_function_data.sup_value ≤ ∑ v, inner_product_form (E.z v) (E.mk_step_function_data.support_pair (-(E.g v 0 1), E.g v 0 0)) - norm_from_origin (E.mk_step_function_data.support_pair p) ^ 2 := by
  have h1 := E.tomatrix_step_function_data_structure.norm_of_d_eq_total_norm
  have h2 := E.mk_step_function_data.self_discriminant_is_square hp
  have h3 : ∀ v, E.mk_step_function_data.local_energy_density (E.g v) (E.z v) (E.R v) ≤ inner_product_form (E.z v) (E.mk_step_function_data.support_pair (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (matrix_step_filtration_foundations.height_limit_upper_lower_bounds (E.det v) E.mk_step_function_data (E.z v) (E.R v) (E.int v)).2
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.divisibility_relation] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem floor_function_on_interval {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.total_rank_sum : ℝ) - j - 1) (E.total_rank_sum - j)) :
    E.tomatrix_step_function_data_structure.top_index a = j + 1 := by
  have hc : ⌈a⌉ = (E.total_rank_sum : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index, hc]
  omega

theorem sum_weights_bounded : ∑ j ∈ Finset.range (2 * E.total_rank_sum), (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).sup_value ≤ E.mk_step_function_data.sup_value := by
  set f : ℝ → ℝ := fun a => (E.mk_step_function_data.step a).sup_value with hf
  have rational_in_zmultiples_implies_zero : ∀ a, 0 ≤ f a := fun a => matrix_step_filtration_foundations.integral_element_structure.digit_extraction_is_nonnegative _
  have hint : Integrable f := matrix_step_filtration_foundations.step_approximation_integrability.integrable_cocycle E.mk_step_function_data
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.total_rank_sum : ℝ) - j - 1) (E.total_rank_sum - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.total_rank_sum)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have complex_sign_to_zmod2 : ∀ j, ∫ a in s j, f a = (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).sup_value := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).sup_value)
      (fun a ha => by simp only [hf]; rw [show E.mk_step_function_data.step a = E.tomatrix_step_function_data_structure.make_bound_element (E.tomatrix_step_function_data_structure.top_index a) from rfl,
        floor_function_on_interval h E    ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.total_rank_sum), (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).sup_value
      = ∑ j ∈ Finset.range (2 * E.total_rank_sum), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (complex_sign_to_zmod2 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.total_rank_sum), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall rational_in_zmultiples_implies_zero)
    _ = E.mk_step_function_data.sup_value := rfl

theorem E_g_eq_algebraMap (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) (i j : Fin 2) :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem holds_for_positive_Q (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.twisted_all_steps_in_complement ((Q : L), 1) := by
  refine ⟨fun h0 => one_ne_zero (congrArg Prod.snd h0), fun v => ?_⟩
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, E_g_eq_algebraMap h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem homomorphism_vanishes_at_zero : h.normalized_degree (E.step_infimum_submodule 0) = 0 := by
  have : h.e (Fin 0) (E.step_infimum_submodule 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp only [Ext.normalized_degree, this, ← entropy_structure.trivial_degree_equals_deg h.deg, entropy_structure.degree_bot_is_zero, zero_div]

theorem real_inequality_chain_for_d_k_R {d k R : ℝ} (moller_column_decomposition : 1 ≤ d) (from_membership : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have degree_le_x : k ≤ k ^ 2 := by nlinarith
  have h_k_le_d : 1 ≤ k * R := by nlinarith
  have k_sq_le_k_sq_r : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ k ^ 2 * R := by nlinarith
  have hdk : k ^ 2 * R ≤ d * (k ^ 2 * R) := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, h_k_le_d⟩
  have hxx : 4 * (4 * d * k ^ 2 * R) ≤ (4 * d * k ^ 2 * R) ^ 2 := by nlinarith
  have e1 : d * (k * R) ≤ d * (k ^ 2 * R) := by nlinarith
  nlinarith

theorem product_inequality_bound {c1 total_rank_sum K Λ h_lin_indep_4 : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (h_matrix_eq : total_rank_sum = K) (valuation_compat : total_rank_sum + 1 ≤ 2 * K)
    (h_lower_bound_26 : 0 ≤ h_lin_indep_4) (log_b_nonneg_2 : h_lin_indep_4 ≤ 2 * Λ) : 2 * total_rank_sum * (c1 * (total_rank_sum + 1) * h_lin_indep_4) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst h_matrix_eq
  have h1 : (total_rank_sum + 1) * h_lin_indep_4 ≤ (2 * total_rank_sum) * (2 * Λ) := mul_le_mul valuation_compat log_b_nonneg_2 h_lower_bound_26 (by linarith)
  have h2 : 0 ≤ 2 * total_rank_sum * c1 := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

end energy_lower_bounds_and_inequality_chains
end additive_combinatorics_sieve.Field
