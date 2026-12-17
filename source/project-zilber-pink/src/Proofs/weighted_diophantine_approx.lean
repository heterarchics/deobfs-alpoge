module
public import Proofs.field_sieve_separation
public import Proofs.combined_jacobian_sieve
public import Proofs.galois_valuation_product
public import Proofs.pairwise_independence_sum
public import Proofs.cone_module_rational_approx
public import Proofs.projection_module_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private theorem scalar_mul_distributes_over {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (c : ℝ≥0)
    (s : Finset ι) (u : ι → X) : c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => c • u i := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, box_equivariant, ih]

private theorem counting_function_smul_scalar (w_is_grade_zero : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) :
    w_is_grade_zero.span_membership_set P n (fun m μ => c * a m μ) E = c • w_is_grade_zero.span_membership_set P n a E := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, additive_combinatorics_sieve.Cone.cone_construction_smul (w_is_grade_zero.sys P h7) ha c hE, Core.nnonneg_smul]
  · exact (normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c).symm

private theorem scaled_weight_admissibility {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) :
    decreasing_truncated_sequence_prop n fun m μ => c * a m μ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun m => (hm m).const_mul c, ⟨c * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) c.2⟩,
    fun m μ => mul_le_mul_of_nonneg_left (hmono m μ) c.2, fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

private theorem zero_weight_admissible (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem sum_additive {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) :
    (span_of_finset_pairwise s u).step_mean = ∑ i ∈ s, (u i).step_mean := by
  have key : ∀ l : List w.W.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem structure_morphism_data.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : prime_weight_structure} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) {V : ν → saturation_set → 𝓞 L} {x : w.W.M.F}
    (h : w.structure_morphism_data ω n ε e τ a V x) (c : ℝ≥0) :
    w.structure_morphism_data ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  unfold main_construction_data_additive_combinatorics_sieve.structure_morphism_data at h ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono _ h le_rfl fun P _ hP E hE => ?_
  have hP' := hP E hE
  have fiberwise_indep : ∀ i, proper_analytic_action_data (E i) := (indep_pi_iff.1 hE.1).1
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family at hP' ⊢
  have height_product_bound_height_invariance_and_dependence : (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P n (fun m μ => c * a i m μ) (E i)) =
      c • span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P n (a i) (E i) := by
    rw [scalar_mul_distributes_over]
    congr 1
    funext i
    exact counting_function_smul_scalar w.omega_is_good P (ha i) c (fiberwise_indep i)
  rw [w.projection_is_homogeneous_nnreal, height_product_bound_height_invariance_and_dependence]
  erw [normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem main_approximation_product_indexed {ν : Type} [Fintype ν] [DecidableEq ν] {ω : prime_weight_structure} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    (U : ∀ α, saturation_set → uniform_ball w.D (q α)) (hU : ∀ α, proper_analytic_action_data (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.monotone_predicate_le ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)).step_mean = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.structure_morphism_data ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.twisted_module_map 1 (U α)) y) ∧
    w.structure_morphism_data ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.twisted_module_map 1 (U α))
      (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  have hs : (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.approximate_linear_combination_bound Finset.univ hs hN1 (fun i => (J i).Y (U i.1)) c ω hω
    (fun i _ => main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w (J i) (hU i.1)) (fun i _ => (J i).approx (U i.1) (hU i.1)) (fun i _ => hc i)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ N := by exact_mod_cast hN
  have h_sieve_weight_2 : (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)).step_mean = 0 := by
    rw [w.sum_additive]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w (J i) (hU i.1), mul_zero]
  have quadratic_form_real_part_nonnegativity : ∀ i ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), ω.weight_exception_sum_bound ε fun P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ n),
      w.good_reduction_condition_field_sieve_construction P n τ E (fun o => inv_apply_2 (w.ext_galois_basis i.2) (U i.1 o)) →
        dist (w.truncated_composition_in_kernel P ((J i).Y (U i.1))) (w.omega_is_good.span_membership_set P n (a i) E) ≤ e :=
    fun i _ => (J i).names (U i.1) (hU i.1)
  have h_matrix_eq_2 := ω.weight_condition_finset_sum Finset.univ (fun _ => ε) _ quadratic_form_real_part_nonnegativity
  have h_log_cubed_eq_3 : ∑ _i : ν × (L ≃ₐ[ℚ] L), ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hε) δ
  have eval_nonzero_3 : w.structure_morphism_data ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.twisted_module_map 1 (U α))
      (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)) := by
    unfold main_construction_data_additive_combinatorics_sieve.structure_morphism_data
    refine prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.weight_exception_sum_bound.tower_le_prod _ h_matrix_eq_2 hcomm) h_log_cubed_eq_3 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have fiberwise_indep : ∀ i, proper_analytic_action_data (E i) := by
      letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      exact (indep_pi_iff.1 hE.1).1
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family
    have log_height_bound_2 : ∀ i, dist (c i • w.truncated_composition_in_kernel P ((J i).Y (U i.1)))
        (w.omega_is_good.span_membership_set P n (fun m μ => c i * a i m μ) (E i)) ≤ e := by
      intro i
      rw [counting_function_smul_scalar w.omega_is_good P (ha i) (c i) (fiberwise_indep i)]
      erw [normed_smul_metric_space.dist_smul_nnreal]
      have hpr : probability_x (fun o => E i o ≠ w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis i.2) (U i.1 o))) ≤ τ := by
        have h := hE.2 i.1 i.2
        simp only [← w.galois_action_equivariance] at h
        exact h
      have h1 := hn i (Finset.mem_univ i) (E i) ⟨fiberwise_indep i, hpr⟩
      have h2 : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ i, dist (c i • w.truncated_composition_in_kernel P ((J i).Y (U i.1)))
        (w.omega_is_good.span_membership_set P n (fun m μ => c i * a i m μ) (E i)) ≤ N * e := by
      calc _ ≤ ∑ _i : ν × (L ≃ₐ[ℚ] L), e := Finset.sum_le_sum fun i _ => log_height_bound_2 i
        _ = Fintype.card (ν × (L ≃ₐ[ℚ] L)) * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)))
          (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P n (fun m μ => c i * a i m μ) (E i))
        ≤ dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)))
            (span_of_finset_pairwise Finset.univ fun i => c i • w.truncated_composition_in_kernel P ((J i).Y (U i.1))) +
          dist (span_of_finset_pairwise Finset.univ fun i => c i • w.truncated_composition_in_kernel P ((J i).Y (U i.1)))
            (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P n (fun m μ => c i * a i m μ) (E i)) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_weighted_avg_le_sum_dist _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_sieve_weight_2, ?_, eval_nonzero_3⟩
  obtain ⟨y, hy, h_directed⟩ := happ
  refine ⟨y, hy, h_directed, ?_⟩
  unfold main_construction_data_additive_combinatorics_sieve.structure_morphism_data at eval_nonzero_3 ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono _ eval_nonzero_3 le_rfl fun P _ hP E hE => ?_
  calc dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (fun i m μ => c i * a i m μ) E)
      ≤ dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1))) +
        dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w.omega_is_good.cone_module_from_family P n (fun i m μ => c i * a i m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.projection_is_contraction_field_sieve_construction_3 P _ _).trans h_directed) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem main_result_product_indexed {ν : Type} [Fintype ν] [DecidableEq ν] (sc : sieve_parameter_context) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω i.2 (q i.1) sc.n (a i) R B e τ ε) (ha : ∀ i, decreasing_truncated_sequence_prop sc.n (a i))
    (U : ∀ α, saturation_set → uniform_ball w.D (q α)) (hU : ∀ α, proper_analytic_action_data (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.monotone_predicate_le sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_log_cubed_eq_3 : N * ε + δ ≤ 1 / 10) (h_sum_bound_4 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_extra_10 : N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.good_reduction_element sc (fun i m μ => c i * a i m μ) (fun α => w.twisted_module_map 1 (U α))
      (span_of_finset_pairwise Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  obtain ⟨h_sieve_weight_2, ⟨y, hy, h_directed, _⟩, eval_nonzero_3⟩ :=
    w.main_approximation_product_indexed J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg valuation_bound_submodule_2 he.le
  unfold main_construction_data_additive_combinatorics_sieve.good_reduction_element
  refine ⟨h_sieve_weight_2, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_extra_10⟩, by linarith⟩, ?_⟩
  unfold main_construction_data_additive_combinatorics_sieve.structure_morphism_data at eval_nonzero_3
  refine prime_weight_structure.weight_exception_sum_bound.mono _ eval_nonzero_3 h_log_cubed_eq_3 fun P _ hP E hE => ?_
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

open Classical in
theorem counting_function_galois_decomposition {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n))
    (hE : proper_analytic_action_data fun o i => E i o) :
    w.omega_is_good.cone_module_from_family P n (restrict_to_automorphism β b) E = span_of_finset_pairwise Finset.univ fun α => w.omega_is_good.span_membership_set P n (b α) (E (α, β)) := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family
  have hst : ∀ i, decreasing_truncated_sequence_prop n (restrict_to_automorphism β b i) := by
    intro i
    unfold restrict_to_automorphism
    split_ifs
    · exact hb _
    · exact zero_weight_admissible n
  rw [← w.omega_is_good.sum_extension_by_zero_padding P n (restrict_to_automorphism β b) hst E hE Finset.univ (fun α => (α, β))
    (fun i _ j _ h => (Prod.ext_iff.1 h).1)
    (fun i hi => by
      unfold restrict_to_automorphism
      rw [if_neg]
      intro h'
      exact hi i.1 (Finset.mem_univ _) (Prod.ext rfl h'.symm))]
  simp [restrict_to_automorphism]

theorem main_approximation_single_indexed {ν : Type} [Fintype ν] [DecidableEq ν] {ω : prime_weight_structure} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.approximation_structure_field_sieve_construction ω β (q α) n (a α) R B e τ ε) (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    (U : ∀ α, saturation_set → uniform_ball w.D (q α)) (hU : ∀ α, proper_analytic_action_data (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.monotone_predicate_le ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)).step_mean = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.structure_morphism_data ω n (N * ε + δ) (41 * N * e + δ) τ (restrict_to_automorphism β fun α m μ => c α * a α m μ) (fun α => w.twisted_module_map 1 (U α)) y) ∧
    w.structure_morphism_data ω n (N * ε + δ) (21 * N * e + δ) τ (restrict_to_automorphism β fun α m μ => c α * a α m μ) (fun α => w.twisted_module_map 1 (U α))
      (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  have hs : (Finset.univ : Finset ν).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.approximate_linear_combination_bound Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω hω
    (fun α _ => main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w (J α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card ν : ℝ) ≤ N := by exact_mod_cast hN
  have h_sieve_weight_2 : (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)).step_mean = 0 := by
    rw [w.sum_additive]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w (J α) (hU α), mul_zero]
  have h_matrix_eq_2 := ω.weight_condition_finset_sum Finset.univ (fun _ => ε)
    (fun α P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ n), w.good_reduction_condition_field_sieve_construction P n τ E (fun o => inv_apply_2 (w.ext_galois_basis β) (U α o)) →
      dist (w.truncated_composition_in_kernel P ((J α).Y (U α))) (w.omega_is_good.span_membership_set P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_log_cubed_eq_3 : ∑ _α : ν, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have eval_nonzero_3 : w.structure_morphism_data ω n (N * ε + δ) (21 * N * e + δ) τ (restrict_to_automorphism β fun α m μ => c α * a α m μ)
      (fun α => w.twisted_module_map 1 (U α)) (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold main_construction_data_additive_combinatorics_sieve.structure_morphism_data
    refine prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.weight_exception_sum_bound.tower_le_prod _ h_matrix_eq_2 hcomm) h_log_cubed_eq_3 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have fiberwise_indep : ∀ i, proper_analytic_action_data (E i) := (indep_pi_iff.1 hE.1).1
    rw [w.counting_function_galois_decomposition β P n (fun α => scaled_weight_admissibility (ha α) (c α)) E hE.1]
    have log_height_bound_2 : ∀ α, dist (c α • w.truncated_composition_in_kernel P ((J α).Y (U α)))
        (w.omega_is_good.span_membership_set P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ e := by
      intro α
      rw [counting_function_smul_scalar w.omega_is_good P (ha α) (c α) (fiberwise_indep (α, β))]
      erw [normed_smul_metric_space.dist_smul_nnreal]
      have hpr : probability_x (fun o => E (α, β) o ≠ w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (U α o))) ≤ τ := by
        have h := hE.2 α β
        simp only [← w.galois_action_equivariance] at h
        exact h
      have h1 := hn α (Finset.mem_univ α) (E (α, β)) ⟨fiberwise_indep (α, β), hpr⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.truncated_composition_in_kernel P ((J α).Y (U α)))
        (w.omega_is_good.span_membership_set P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ N * e := by
      calc _ ≤ ∑ _α : ν, e := Finset.sum_le_sum fun α _ => log_height_bound_2 α
        _ = Fintype.card ν * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)))
          (span_of_finset_pairwise Finset.univ fun α => w.omega_is_good.span_membership_set P n (fun m μ => c α * a α m μ) (E (α, β)))
        ≤ dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)))
            (span_of_finset_pairwise Finset.univ fun α => c α • w.truncated_composition_in_kernel P ((J α).Y (U α))) +
          dist (span_of_finset_pairwise Finset.univ fun α => c α • w.truncated_composition_in_kernel P ((J α).Y (U α)))
            (span_of_finset_pairwise Finset.univ fun α => w.omega_is_good.span_membership_set P n (fun m μ => c α * a α m μ) (E (α, β))) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_weighted_avg_le_sum_dist _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_sieve_weight_2, ?_, eval_nonzero_3⟩
  obtain ⟨y, hy, h_directed⟩ := happ
  refine ⟨y, hy, h_directed, ?_⟩
  unfold main_construction_data_additive_combinatorics_sieve.structure_morphism_data at eval_nonzero_3 ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono _ eval_nonzero_3 le_rfl fun P _ hP E hE => ?_
  calc dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (restrict_to_automorphism β fun α m μ => c α * a α m μ) E)
      ≤ dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)))
          (w.omega_is_good.cone_module_from_family P n (restrict_to_automorphism β fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.projection_is_contraction_field_sieve_construction_3 P _ _).trans h_directed) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem main_result_single_indexed {ν : Type} [Fintype ν] [DecidableEq ν] (sc : sieve_parameter_context) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.approximation_structure_field_sieve_construction sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α))
    (U : ∀ α, saturation_set → uniform_ball w.D (q α)) (hU : ∀ α, proper_analytic_action_data (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.monotone_predicate_le sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_log_cubed_eq_3 : N * ε + δ ≤ 1 / 10) (h_sum_bound_4 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_extra_10 : N * B + w.supported_by_K_only * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.good_reduction_element sc (restrict_to_automorphism β fun α m μ => c α * a α m μ) (fun α => w.twisted_module_map 1 (U α))
      (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_sieve_weight_2, ⟨y, hy, h_directed, _⟩, eval_nonzero_3⟩ :=
    w.main_approximation_single_indexed J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ (τ := τ)
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg valuation_bound_submodule_2 he.le
  unfold main_construction_data_additive_combinatorics_sieve.good_reduction_element
  refine ⟨h_sieve_weight_2, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_extra_10⟩, by linarith⟩, ?_⟩
  unfold main_construction_data_additive_combinatorics_sieve.structure_morphism_data at eval_nonzero_3
  refine prime_weight_structure.weight_exception_sum_bound.mono _ eval_nonzero_3 h_log_cubed_eq_3 fun P _ hP E hE => ?_
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation

