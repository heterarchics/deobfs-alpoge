module
public import Proofs.vojta_integral_functional
public import Proofs.trunc_matrix_coeff_bound
public import Proofs.lattice_map_properties
public import Proofs.rank_reduction_distance_bound
public import Proofs.partition_sum_bounds
public import Proofs.step_projection_volume
public import Proofs.submodule_relation_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem res_red_commutes_with_eval (p : transcendental_witness L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.reduce_submodule_mod_p_field_valuation_galois p.1.ι S :=
  h.truncation_pointwise_compatibility p S

theorem step_red_commutes (p : transcendental_witness L) (y : h.W.M.F) (a : ℝ) : (h.field_map p y).step a = (h.res p).red (y.step a) := by
  simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]

theorem eval_subadditive_on_span {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* algebraic_closure_zmod P)
    (A : J → h.W.M.Sub Unit) : h.reduce_submodule_mod_p_field_valuation_galois ι (matrix_step_filtration_foundations.singletons_iInf A) ≤ matrix_step_filtration_foundations.singletons_iInf fun j => h.reduce_submodule_mod_p_field_valuation_galois ι (A j) := by
  unfold matrix_step_filtration_foundations.singletons_iInf
  refine le_iInf fun j => (h.lattice_map_subgroup_monotone ι (iInf_le _ j)).trans ?_
  have h4 := h.lattice_map_inf_le ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem reduction_uniqueness_field_ext_reduction_map {k : ℕ} (E : h.matrix_family_structure k) (p : transcendental_witness L) {E₁ E₂ : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k}
    (h₁ : E.matrix_family_local_compat p E₁) (h₂ : E.matrix_family_local_compat p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', x_calc_value, ap', z', R', it'⟩
  obtain ⟨hg1, coordinate_satisfies_H, hR1⟩ := h₁
  obtain ⟨hg2, hz2, valuation_compat⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (coordinate_satisfies_H v).trans (hz2 v).symm
  have g_inverse_lipschitz : R = R' := hR1.trans valuation_compat.symm
  subst e1 e2 g_inverse_lipschitz
  rfl

theorem sum_Icc_eq_sum_range_shift_field_ext_reduction_map (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

def def_energy_difference_sum {k : ℕ} {K : Type} [Field K] {M' : finite_strict_complete_distance.{0} K} (E : h.matrix_family_structure k) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e))

variable {k : ℕ} (E : h.matrix_family_structure k) (p : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k)

theorem reduction_degree_bound (hE : E.matrix_family_local_compat p E') (e : ℕ) : (h.res p).red (E.atom_collection e) ≤ E'.atom_collection e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.atom_collection e = (matrix_submodule_construction.lam E.z E.R).preimage_2 ((block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e).map (algebraMap (𝓞 L) L)) :=
    evaluation_via_mapped_construction (algebraMap (𝓞 L) L) E.tomatrix_step_function_data_structure E.parameterized_level_map E.cast E.one e
  have h2 : E'.atom_collection e = (matrix_submodule_construction.lam E'.z E'.R).preimage_2 ((block_matrix_construction_field_valuation_galois E.parameterized_level_map E'.R e).map p.1.ι) :=
    evaluation_via_mapped_construction p.1.ι E' E.parameterized_level_map hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.res_red_commutes_with_eval]
  have h3 := h.lattice_map_inf_le p.1.ι (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e) (⊤ : h.W.M.Sub (Fin e)) (matrix_submodule_construction.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ?_))
  refine (h.eval_subadditive_on_span p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold matrix_submodule_construction.lam
  congr 1
  funext i
  rw [← h.res_red_commutes_with_eval, ← h.step_red_commutes, hz]

theorem height_difference_nonneg (hE : E.matrix_family_local_compat p E') : 0 ≤ h.def_energy_difference_sum E E' := by
  unfold def_energy_difference_sum
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := finite_strict_complete_distance.rank_monotone_in_naturals (h.reduction_degree_bound E p E' hE e)
  rwa [(h.res p).preserves_lattice_configuration_box_element] at h1

theorem mass_squared_identity (hE : E.matrix_family_local_compat p E') (q : L × L) (q' : algebraic_closure_zmod p.1.P × algebraic_closure_zmod p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    p_adic_norm_formula ((E'.h (h.A.res p.1.P).mass).box_sum_over_finite_set q') ^ 2 = p_adic_norm_formula ((E.h h.W.mass).box_sum_over_finite_set q) ^ 2 + 2 * h.def_energy_difference_sum E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h_matrix_eq : E'.is_real_vector = E.is_real_vector := by unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector; rw [hR]
  have s1 := matrix_step_filtration_foundations.matrix_step_function_data_structure.sum_bound_quadratic_identity E' hq'
  have s2 := matrix_step_filtration_foundations.matrix_step_function_data_structure.sum_bound_quadratic_identity E.tomatrix_step_function_data_structure hq
  have hm : ∀ v, (E'.z v).step_mean = (E.z v).step_mean := fun v => by rw [hz v]; exact (h.map_preserves_lattice_configuration_box_element_3 p _).1
  have m1 : (h.A.res p.1.P).M.lift_sum_formula = 1 := (h.A.res p.1.P).mass
  have double_poly_map : h.W.M.lift_sum_formula = 1 := h.W.mass
  simp only [hm, h_matrix_eq, m1] at s1
  rw [double_poly_map] at s2
  rw [def_energy_difference_sum, sum_Icc_eq_sum_range_shift_field_ext_reduction_map, Finset.sum_sub_distrib, s1, s2]
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.h]
  ring

theorem eventually_height_bound_field_ext_reduction_map : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.local_error_decomposition supported_by_K_only := by
  classical
  obtain ⟨c, hc⟩ := cardinality_log_sum_bounds.weighted_sum_energy_bound h
  refine ⟨max c 0, fun supported_by_K_only supported_by_k_3 k E => ?_⟩
  let ex : transcendental_witness L → ℝ := fun p =>
    if hx : ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k, E.matrix_family_local_compat p E' then h.def_energy_difference_sum E hx.choose else 0
  have hex : ∀ p (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k), E.matrix_family_local_compat p E' → ex p = h.def_energy_difference_sum E E' := by
    intro p E' hE
    have hx : ∃ E'' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k, E.matrix_family_local_compat p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.reduction_uniqueness_field_ext_reduction_map E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.height_difference_nonneg E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.normalized_log_norm_field_ext_galois_submodule p =
        ∑ p ∈ s.filter (fun p => ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k, E.matrix_family_local_compat p E'), ex p * h.normalized_log_norm_field_ext_galois_submodule p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have nonvanishing_log_representation : 0 ≤ Real.log (2 * E.H * E.is_real_vector) := by
        rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ supported_by_K_only := le_trans (le_max_left _ _) supported_by_k_3
      have key : c * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ supported_by_K_only * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) nonvanishing_log_representation
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.mass_squared_identity E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact rank_monotonicity_and_evaluation_bounds.distance_squared_bound_by_rank_sum h E p E' hE q hq

end masking_structure

end additive_combinatorics_sieve.Field
