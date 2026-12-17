module

public import Proofs.convolution_shift_approx
public import Proofs.cone_operator_inequality
public import Proofs.height_lower_bound_ineq
public import Proofs.symplectic_adic_embedding
public import Proofs.outer_measure_lifting
public import Proofs.prime_log_sum_bounds
public import Proofs.diophantine_inequality
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.modular_form_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding spectral_character_approximation.global_zeta_properties.scalar_map_padic_val_property spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

open Classical in
def image_of_integer_map (P : Nat.Primes) {k : ℕ} (ν : Fin k → ℤ) : Finset (OnePoint (ZMod (P : ℕ))) :=
  Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))

open additive_combinatorics_sieve.Cone in
open Classical in
theorem main_inequality_with_data (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ]
    [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (intertwining_structured_decomposition_partition_3 : st_monotone_gap_condition e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_lo_bound_2 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n)) (hE : uniform_random_variable fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => (ν v : ZMod P))
    (s : ℤ) (h_sum_bound_5 : ∀ v, (ν v : ZMod P) ≠ (s : ZMod P))
    (x : Fin k → w.A.M.F) (evaluated_family_in_kernel y : w.A.M.F) {δ₁ η combined_structural_conditions_analytic_coordinate_subalgebra : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hx : ∀ v : Fin k, ∃ exists_derivative_operator : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 exists_derivative_operator ∧
      dist (w.A.field_map P (x v)) ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator)) ≤ δ₁)
    (hxi : ∃ block_index_injection : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 block_index_injection ∧
      dist (w.A.field_map P evaluated_family_in_kernel) ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e.lo π)))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ block_index_injection)) ≤ δ₁)
    (hy : dist (w.A.field_map P y) ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₁)
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1)) (h_combined_conditions : ∀ u, norm_from_origin (D.z u) ≤ combined_structural_conditions_analytic_coordinate_subalgebra)
    (hDz : ∀ u : Fin k, dist (D.z u.castSucc) (σ' • x u) ≤ η)
    (d_is_integral : dist (D.z (Fin.last k)) (hi.toNNReal • evaluated_family_in_kernel) ≤ η)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (prime_int_p : 8 * √(sc.n : ℝ) * ((k + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * δ₁)) ≤ (P : ℕ))
    (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F) (hz : ∀ v, z (int_to_onepoint_embedding P ν v) = w.A.field_map P (D.z v.castSucc))
    (hzi : z OnePoint.infty = w.A.field_map P (D.z (Fin.last k))) :
    k * σ' * sum_st_diagonal sc.n st + hi * sum_lo_plus_inr e sc.n st - 2 * Fintype.card Pl -
        ((k + 1) * (η + ((σ' : ℝ) + hi) * δ₁) * norm_from_origin y + δ₁ * ((k + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * δ₁))) ≤
      inner_product_form (limit_of_frobenius_twists (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P ν))) z
        ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) (w.A.field_map P y) := by
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_ratio_nonneg : (0 : ℝ) ≤ hi := by linarith
  have coe_to_nnreal_eq : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_ratio_nonneg
  have hι : Function.Injective fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hNcard : (image_of_integer_map P ν).card = k := by
    rw [image_of_integer_map, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have infty_not_in_good_set : OnePoint.infty ∉ image_of_integer_map P ν := by
    intro h
    rw [image_of_integer_map, Finset.mem_image] at h
    obtain ⟨v, -, boolean_component_weight⟩ := h
    exact OnePoint.coe_ne_infty _ boolean_component_weight
  choose exists_derivative_operator h_u_distinct using hx
  obtain ⟨block_index_injection, explicit_5x5_matrix⟩ := hxi
  obtain ⟨B, hB⟩ : ∃ B : Fin k → (w.core P).W'.M.F, ∀ u, B u = span_of_finset_pairwise Finset.univ (Sum.elim
      (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) := ⟨_, fun u => rfl⟩
  obtain ⟨integral_inverse_pair, hBi⟩ : ∃ integral_inverse_pair : (w.core P).W'.M.F, integral_inverse_pair = span_of_finset_pairwise Finset.univ (Sum.elim
      (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e.lo π)))
      (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e (Sum.inr i))))) := ⟨_, rfl⟩
  have h_stabilizer_dist : ∀ u, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (exists_derivative_operator u) ∧ dist (w.A.field_map P (x u)) ((w.core P).core_morphism_map (B u ⊞₂ exists_derivative_operator u)) ≤ δ₁ := fun u => by
    rw [hB u]
    exact h_u_distinct u
  have h_coloring_and_dist : exists_coloring_stabilizer_probabilistic_independence_bounds_3 block_index_injection ∧ dist (w.A.field_map P evaluated_family_in_kernel) ((w.core P).core_morphism_map (integral_inverse_pair ⊞₂ block_index_injection)) ≤ δ₁ := by
    rw [hBi]
    exact explicit_5x5_matrix
  obtain ⟨zc, coeff_complex_height_bound, coeff_height_bound_2⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      (∀ u, zc ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = σ' • (B u ⊞₂ exists_derivative_operator u)) ∧
        zc OnePoint.infty = hi.toNNReal • (integral_inverse_pair ⊞₂ block_index_injection) := by
    refine ⟨fun v => if v = OnePoint.infty then hi.toNNReal • (integral_inverse_pair ⊞₂ block_index_injection) else
      Function.extend (fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun u => σ' • (B u ⊞₂ exists_derivative_operator u)) (fun _ => 0) v, fun u => ?_, ?_⟩
    · simp only [if_neg (OnePoint.coe_ne_infty _)]
      exact hι.extend_apply _ _ u
    · exact if_pos rfl
  have h_kappa_in_set : ∀ v ∈ image_of_integer_map P ν, ∃ derivative_witness : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 derivative_witness ∧
      zc v = σ' • (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ derivative_witness) := by
    intro v boolean_component_weight
    rw [image_of_integer_map, Finset.mem_image] at boolean_component_weight
    obtain ⟨u, -, rfl⟩ := boolean_component_weight
    exact ⟨exists_derivative_operator u, (h_u_distinct u).1, by rw [coeff_complex_height_bound u, hB u]⟩
  have hzI : ∃ ei' : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 ei' ∧
      zc OnePoint.infty = hi.toNNReal • (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e.lo π)))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ ei') :=
    ⟨block_index_injection, explicit_5x5_matrix.1, by rw [coeff_height_bound_2, hBi]⟩
  have hs' : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ insert OnePoint.infty (image_of_integer_map P ν) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [image_of_integer_map, Finset.mem_image]
    rintro ⟨v, -, boolean_component_weight⟩
    exact h_sum_bound_5 v (OnePoint.coe_injective boolean_component_weight)
  have h_red : ∀ (a : w.A.M.F) (b : (w.core P).W'.M.F), dist (w.A.field_map P a) ((w.core P).core_morphism_map b) ≤ δ₁ →
      norm_from_origin b ≤ norm_from_origin a + δ₁ := by
    intro a b hab
    rw [← (Core.embedding_preserves_gram_and_norm (w.core P) b b).2, ← entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P a]
    have h2 := dist_triangle ((w.core P).core_morphism_map b) (w.A.field_map P a) 0
    rw [dist_comm ((w.core P).core_morphism_map b) (w.A.field_map P a)] at h2
    show dist ((w.core P).core_morphism_map b) 0 ≤ dist (w.A.field_map P a) 0 + δ₁
    linarith
  have h_n_le_d : ∀ (a b : w.A.M.F), norm_from_origin a ≤ norm_from_origin b + dist b a := by
    intro a b
    show dist a 0 ≤ dist b 0 + dist b a
    linarith [dist_triangle a b 0, dist_comm a b]
  have h_norm_bound_62 : ∀ v ∈ insert OnePoint.infty (image_of_integer_map P ν), norm_from_origin (zc v) ≤ combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v boolean_component_weight
    rw [Finset.mem_insert] at boolean_component_weight
    rcases boolean_component_weight with rfl | boolean_component_weight
    · rw [coeff_height_bound_2, normed_smul_metric_space.norm_smul_nnreal, coe_to_nnreal_eq]
      have h1 := h_red evaluated_family_in_kernel _ h_coloring_and_dist.2
      have h3 := h_n_le_d (hi.toNNReal • evaluated_family_in_kernel) (D.z (Fin.last k))
      rw [normed_smul_metric_space.norm_smul_nnreal, coe_to_nnreal_eq] at h3
      have h4 := h_combined_conditions (Fin.last k)
      have h5 : hi * norm_from_origin (integral_inverse_pair ⊞₂ block_index_injection) ≤ hi * norm_from_origin evaluated_family_in_kernel + hi * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 h_ratio_nonneg
      have reduction_coordinate_height_dichotomy : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [d_is_integral]
    · rw [image_of_integer_map, Finset.mem_image] at boolean_component_weight
      obtain ⟨u, -, rfl⟩ := boolean_component_weight
      rw [coeff_complex_height_bound u, normed_smul_metric_space.norm_smul_nnreal]
      have h1 := h_red (x u) _ (h_stabilizer_dist u).2
      have h3 := h_n_le_d (σ' • x u) (D.z u.castSucc)
      rw [normed_smul_metric_space.norm_smul_nnreal] at h3
      have h4 := h_combined_conditions u.castSucc
      have h5 : (σ' : ℝ) * norm_from_origin (B u ⊞₂ exists_derivative_operator u) ≤ σ' * norm_from_origin (x u) + σ' * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg σ')
      have reduction_coordinate_height_dichotomy : 0 ≤ hi * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDz u]
  have hwit := spectral_character_approximation.global_zeta_properties.cone_operator_inequality.main_inequality_bound_cone_operator_inequality w sc e st hst hle intertwining_structured_decomposition_partition_3 lo hi hsupp hs1 hhi hlh σ' hσ1 h_lo_bound_2 P h_card_bound_8
    E hE (image_of_integer_map P ν) infty_not_in_good_set (by rw [hNcard]; exact hk) zc h_kappa_in_set hzI _ hs' h_norm_bound_62 (by rw [hNcard]; exact hp)
    (by rw [hNcard]; exact prime_int_p)
  rw [hNcard] at hwit
  have h_extra_32 : ∀ v, dist (z (int_to_onepoint_embedding P ν v))
      ((w.core P).core_morphism_map (zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))) ≤
      η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v
    rw [hz v, coeff_complex_height_bound v, Core.nnonneg_smul]
    have h1 := dist_triangle (w.A.field_map P (D.z v.castSucc)) (w.A.field_map P (σ' • x v))
      (σ' • (w.core P).core_morphism_map (B v ⊞₂ exists_derivative_operator v))
    rw [entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.dist_smul_nnreal] at h1
    have h2 := w.dist_nonexpanding_under P (D.z v.castSucc) (σ' • x v)
    rw [entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_stabilizer_dist v).2 (NNReal.coe_nonneg σ')
    have h4 : 0 ≤ hi * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDz v]
  have h_dist_bound : dist (z OnePoint.infty) ((w.core P).core_morphism_map (zc OnePoint.infty)) ≤ η + ((σ' : ℝ) + hi) * δ₁ := by
    rw [hzi, coeff_height_bound_2, Core.nnonneg_smul]
    have h1 := dist_triangle (w.A.field_map P (D.z (Fin.last k))) (w.A.field_map P (hi.toNNReal • evaluated_family_in_kernel))
      (hi.toNNReal • (w.core P).core_morphism_map (integral_inverse_pair ⊞₂ block_index_injection))
    rw [entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.dist_smul_nnreal, coe_to_nnreal_eq] at h1
    have h2 := w.dist_nonexpanding_under P (D.z (Fin.last k)) (hi.toNNReal • evaluated_family_in_kernel)
    rw [entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left h_coloring_and_dist.2 h_ratio_nonneg
    have h4 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [d_is_integral]
  have hfin := spectral_character_approximation.global_zeta_properties.height_lower_bound.lower_bound_height_inequality w P ν s zc _ hwit z h_extra_32 h_dist_bound (w.A.field_map P y) hy
  rw [entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at hfin
  have hsum : ∑ v ∈ insert OnePoint.infty (image_of_integer_map P ν), norm_from_origin (zc v) ≤
      (k + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * δ₁) := by
    calc ∑ v ∈ insert OnePoint.infty (image_of_integer_map P ν), norm_from_origin (zc v)
        ≤ ∑ _v ∈ insert OnePoint.infty (image_of_integer_map P ν), (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * δ₁) :=
          Finset.sum_le_sum h_norm_bound_62
      _ = (k + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * δ₁) := by
          rw [Finset.sum_const, Finset.card_insert_eq_ite, if_neg infty_not_in_good_set, hNcard, nsmul_eq_mul]
          push_cast
          ring
  have hm := mul_le_mul_of_nonneg_left hsum hδ₁
  unfold image_of_integer_map at hm
  linarith

open Classical in
theorem asymptotic_inequality_existence (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) →
      D.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty →
    ∀ η combined_structural_conditions_analytic_coordinate_subalgebra : ℝ, 0 ≤ η → η ≤ 5 * ((σ' : ℝ) + hi) → combined_structural_conditions_analytic_coordinate_subalgebra ≤ 10 * ((σ' : ℝ) + hi) * sc.T → (∀ u, norm_from_origin (D.z u) ≤ combined_structural_conditions_analytic_coordinate_subalgebra) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ η) →
      dist (D.z (Fin.last k)) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ≤ η →
    sc.ω.weight_exception_sum_bound (2 * (sc.T ^ c₁)⁻¹) fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P ν v) = w.A.field_map P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.field_map P (D.z (Fin.last k)) →
        k * σ' * sum_st_diagonal sc.n st + hi * sum_lo_plus_inr e sc.n st - 2 * Fintype.card Pl -
            ((k + 1) * (η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) * norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) +
              (sc.T ^ c₁)⁻¹ * ((k + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹))) ≤
          inner_product_form (limit_of_frobenius_twists (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P ν))) z
            ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))) := by
  obtain ⟨supported_by_K_only, hL⟩ := spectral_character_approximation.global_zeta_properties.convolution_shift_approximation.main_approximation_existence_convolution_shift_approximation hS c₁
  refine ⟨supported_by_K_only + c₁ + 8, ?_⟩
  intro c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton lo hi hsupp hhi hlh J k ν h_neq_filter hk h_length_bound_2
    diff_helper σ' hσ1 h_lo_bound_2 h_card_bound_25 hΛ B' Z h_omega_bound_2 s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 h_12 η combined_structural_conditions_analytic_coordinate_subalgebra h_cc_nonzero h_exp_eta_le combined_bound_2 h_combined_conditions hDz d_is_integral
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_ideal_gen_prop := sc.t_upper_bound
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lo_le_one : (1 : ℝ) ≤ lo := h_sigma_fst.trans h_lo_bound_2
  have h_ratio_nonneg : (0 : ℝ) ≤ hi := by linarith
  have h_t_upper_bound : ∀ x : ℝ, x ≤ sc.T ^ ((1 : ℝ) / 100) → x ≤ sc.T := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have k_le_t_2 : (k : ℝ) ≤ sc.T := h_t_upper_bound _ h_length_bound_2
  have hUX : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := uniform_random_variable.comp h_omega_bound_2 box_pair_to_product_map
  have h_time_bound : sc.T ≤ (σ' : ℝ) * sc.G * sc.T := by
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G := by nlinarith
    nlinarith
  have h_trivial_implies_inclusion : sc.T ^ (c₁ + 2) ≤ sc.ω.Λ := by
    refine le_trans ?_ hΛ
    calc sc.T ^ (c₁ + 2) ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
      _ ≤ ((σ' : ℝ) * sc.G * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h_time_bound c
  have volume_zero := spectral_character_approximation.global_zeta_properties.prime_log_sum_avoidance.injective_mod_p_avoidance_prime_log_sum_avoidance sc.ω c₁ ν h_neq_filter s h_sum_bound_5 hT h_length_bound_2 h_set_eq_singleton.H_at_least_one h_set_eq_singleton.h_log_bound_128
    diff_helper h_exp_bound_35 h_trivial_implies_inclusion
  have h_linear_map := hL c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J ν h_length_bound_2 diff_helper s h_exp_bound_35 B' Z h_omega_bound_2
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_linear_map volume_zero) (two_mul _).symm.le ?_
  rintro P h_weighted_homog_sum ⟨hl, hinj, theorem_aux⟩
  refine ⟨hinj, theorem_aux, fun z hz hzi => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  obtain ⟨-, -, h_beta_bound_12, tuple_component, -, -, -, h_bound_plus_kappa⟩ := id parameter_constraints_main.2
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_beta_bound_12
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have sup_tangent_det_pos := sc.scaled_component_has P h_weighted_homog_sum
  have h_sc_lo_ge_100 : (100 : ℝ) ≤ sc.lo := by
    have h1 : sc.T ≤ g.β * sc.T := by nlinarith
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ beta_in_t (by omega)
    linarith
  have h_card_bound_8 : 7 ≤ (P : ℕ) := by
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith [sup_tangent_det_pos.1]
    exact_mod_cast this
  have log_height_nonneg : 0 ≤ sc.Y := by linarith [sup_tangent_det_pos.2]
  have hδ₁ : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have delta_sum_nonneg : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  obtain ⟨hp, prime_int_p⟩ := spectral_character_approximation.global_zeta_properties.polynomial_diophantine_constraints.diophantine_inequality_bound (c := c) (n := sc.n) (k := k) (p := ((P : ℕ) : ℝ)) (by omega) hT h_ideal_gen_prop
    h_sigma_fst sc.n_leq_T k_le_t_2 h_ratio_nonneg h_card_bound_25 combined_bound_2 h_exp_eta_le hδ₁ hΛ sc.lambda_le_Y_squared log_height_nonneg (h_bound_plus_kappa.trans (mul_le_mul_of_nonneg_left sup_tangent_det_pos.1 (by norm_num)))
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4 := by
    intro α
    have hQ := h_set_eq_singleton.q_lower_bound_4 α
    have norm_inv_two_complex_le_one : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t (by omega)
    have h_strict_witness : 0 ≤ sc.Y ^ sc.n := pow_nonneg log_height_nonneg _
    have q_pos_3 : (0 : ℝ) < Q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hcard : (Fintype.card σ : ℝ) ≤ sc.T := h_t_upper_bound _ h_set_eq_singleton.card_le
    have hτ : g.β⁻¹ ≤ sc.τ := parameter_constraints_main.1.2
    have beta_ne_zero : (0 : ℝ) < g.β := by linarith
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ 2 := by
      rw [div_le_div_iff₀ q_pos_3 (by positivity)]
      have : sc.Y ^ sc.n * (g.β * sc.T) ^ 2 ≤ Q α :=
        le_trans (mul_le_mul_of_nonneg_left norm_inv_two_complex_le_one h_strict_witness) hQ
      linarith
    have h2 : sc.T * (10 / (g.β * sc.T) ^ 2) ≤ g.β⁻¹ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, le_div_iff₀ beta_ne_zero]
      have h_bound_86 : 40 ≤ g.β * sc.T := by
        have : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
        linarith
      have key : sc.T * 10 * 4 * g.β ≤ (g.β * sc.T) ^ 2 := by
        calc sc.T * 10 * 4 * g.β = 40 * (g.β * sc.T) := by ring
          _ ≤ (g.β * sc.T) * (g.β * sc.T) := mul_le_mul_of_nonneg_right h_bound_86 (by positivity)
          _ = (g.β * sc.T) ^ 2 := by ring
      linarith [key]
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.T * (10 / (g.β * sc.T) ^ 2) :=
          mul_le_mul hcard h1 (by positivity) (by linarith)
      _ ≤ g.β⁻¹ / 4 := h2
      _ ≤ sc.τ / 4 := by linarith
  have h_idempotent_eq : ∀ α, probability_x (fun ω => lift_vec_to_O (fun o => zmod_shift_add (B' o) (Z o) α) ω ≠
      ∑ β, (1 : Matrix σ σ ℤ) α β * lift_vec_to_O (fun o => zmod_shift_add (B' o) (Z o) β) ω) ≤ sc.τ / 4 := by
    intro α
    have h0 : probability_x (fun ω => lift_vec_to_O (fun o => zmod_shift_add (B' o) (Z o) α) ω ≠
        ∑ β, (1 : Matrix σ σ ℤ) α β * lift_vec_to_O (fun o => zmod_shift_add (B' o) (Z o) β) ω) = 0 := by
      first
        | exact entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.prob_of_false (fun ω h => h (by simp [Matrix.one_apply]))
        | simp [Matrix.one_apply, pr]
    rw [h0]
    exact div_nonneg sc.tau_positive_2.le (by norm_num)
  obtain ⟨E, trunc_error_bound, fourier_parity, -⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds.lifting_modular_vectors_with_error (1 : Matrix σ σ ℤ) h_weighted_homog_sum
    (X := fun α o => zmod_shift_add (B' o) (Z o) α) (X' := fun α o => zmod_shift_add (B' o) (Z o) α) hUX h_idempotent_eq hq
  have h_sieve_bound_10 : valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) :=
    ⟨trunc_error_bound, fun α => (fourier_parity α).trans (by linarith [sc.tau_positive_2])⟩
  obtain ⟨hxl, hxl_bound, opaque_theorem_in_namespace_Y⟩ := hl h_card_bound_8 E h_sieve_bound_10
  have h_integrable_10 : dist (D.z (Fin.last k)) (hi.toNNReal • (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B'))) ≤ η := by
    rw [normed_smul_metric_space.smul_dist_add]
    exact d_is_integral
  exact main_inequality_with_data w sc e st (fun α => (J α).iterative_join) h_set_eq_singleton.le_one h_set_eq_singleton.span_abbrev lo hi hsupp
    (fun α j μ h => ((J α).supp j μ h).1) hhi hlh σ' hσ1 h_lo_bound_2 P h_card_bound_8 E trunc_error_bound hk ν hinj s theorem_aux
    (fun u => (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))
    (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B'))
    ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) delta_sum_nonneg hxl hxl_bound opaque_theorem_in_namespace_Y D h_combined_conditions hDz
    h_integrable_10 hp prime_int_p z hz hzi

end spectral_character_approximation.global_zeta_properties.modular_form_inequalities
