module

public import Proofs.spectral_approximation_main
public import Proofs.product_pairwise_distance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.midpoint_norm_and_distance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem midpoint_norm_identity {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (a b : X) :
    inner_product_form a (a ⊞₂ b) + inner_product_form b (a ⊞₂ b) = norm_from_origin (a ⊞₂ b) ^ 2 := by
  have h1 : dist a (a ⊞₂ b) = norm_from_origin b := normed_smul_metric_space.dist_op_right a b
  have h2 : dist b (a ⊞₂ b) = norm_from_origin a := by
    rw [normed_smul_metric_space.op_commutativity a b]
    exact normed_smul_metric_space.dist_op_right b a
  unfold normed_smul_metric_space.inner_product_form
  rw [h1, h2]
  ring

theorem bounded_midpoint_inequality {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (a b c : X) (K ε : ℝ)
    (ha : norm_from_origin a ≤ K) (hb : norm_from_origin b ≤ K) (hc : norm_from_origin c ≤ K) (hd : dist (a ⊞₂ b) c ≤ ε) :
    inner_product_form a a + inner_product_form b b + 2 * inner_product_form a b + inner_product_form c c - 2 * inner_product_form c a - 2 * inner_product_form c b ≤ 8 * K * ε := by
  have fiber_product_construction := midpoint_norm_identity a b
  have hsq := normed_smul_metric_space.norm_sq_expansion a b
  have e1 := abs_le.mp (normed_smul_metric_space.cross_inner_product_approx a (a ⊞₂ b) c)
  have e2 := abs_le.mp (normed_smul_metric_space.cross_inner_product_approx b (a ⊞₂ b) c)
  have hca := normed_smul_metric_space.inner_symm_normed_cone_structure c a
  have hcb := normed_smul_metric_space.inner_symm_normed_cone_structure c b
  have hsa := normed_smul_metric_space.norm_sq_eq_sq_norm a
  have quadratic_form_bound_by_rank := normed_smul_metric_space.norm_sq_eq_sq_norm b
  have eval2_homogeneous_scaling_compatible_embedding_lifting := normed_smul_metric_space.norm_sq_eq_sq_norm c
  have le_add_dup := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 a
  have nb := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 b
  have implies_E := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 c
  have poincare_series_poincare_series_automorphic_2 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (a ⊞₂ b)
  have hε : 0 ≤ ε := le_trans dist_nonneg hd
  have hK : 0 ≤ K := le_trans le_add_dup ha
  have hs : norm_from_origin (a ⊞₂ b) ≤ norm_from_origin a + norm_from_origin b := by
    show dist (a ⊞₂ b) 0 ≤ dist a 0 + dist b 0
    have h := normed_smul_metric_space.op_lipschitz a b 0 0
    rw [normed_smul_metric_space.op_zero_right] at h
    exact h
  have hcs : norm_from_origin c ≤ norm_from_origin (a ⊞₂ b) + ε := by
    show dist c 0 ≤ dist (a ⊞₂ b) 0 + ε
    have h := dist_triangle c (a ⊞₂ b) 0
    rw [dist_comm c (a ⊞₂ b)] at h
    linarith
  have m1 : norm_from_origin a * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul ha hd dist_nonneg hK
  have double_poly_map : norm_from_origin b * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul hb hd dist_nonneg hK
  have p1 : 0 ≤ (ε - (norm_from_origin c - norm_from_origin (a ⊞₂ b))) * (norm_from_origin c + norm_from_origin (a ⊞₂ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ε * (3 * K - (norm_from_origin c + norm_from_origin (a ⊞₂ b))) := mul_nonneg hε (by linarith)
  have two_pow_le_ack_three : 0 ≤ K * ε := mul_nonneg hK hε
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem product_midpoint_dist_bound (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type}
    [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)] (X : ∀ i, product_finite_type → Γ i) (hX : uniform_random_variable (fun o i => X i o))
    (a b c : ν → w.W.M.F) (K ε : ℝ) (ha : ∀ i, is_nonpositive_on_special_set (a i)) (hb : ∀ i, is_nonpositive_on_special_set (b i)) (hc : ∀ i, is_nonpositive_on_special_set (c i))
    (bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ i, stabilizer_of_coloring (X i) (a i)) (hfb : ∀ i, stabilizer_of_coloring (X i) (b i)) (hfc : ∀ i, stabilizer_of_coloring (X i) (c i))
    (hna : ∀ i, norm_from_origin (a i) ≤ K) (hnb : ∀ i, norm_from_origin (b i) ≤ K) (hnc : ∀ i, norm_from_origin (c i) ≤ K)
    (hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ ε) :
    dist (span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c) ^ 2 ≤
      8 * Fintype.card ν * K * ε := by
  have exp_cancel := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX a a ha ha bilinear_form_add_left_pointwise_product_bilinear_shift bilinear_form_add_left_pointwise_product_bilinear_shift
  have h_lin_form_bound := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX b b hb hb hfb hfb
  have intro_hypothesis_4 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX c c hc hc hfc hfc
  have hAB := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX a b ha hb bilinear_form_add_left_pointwise_product_bilinear_shift hfb
  have hCA := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX c a hc ha hfc bilinear_form_add_left_pointwise_product_bilinear_shift
  have hCB := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX c b hc hb hfc hfb
  have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.additive_pairing (span_of_finset_pairwise Finset.univ c) (span_of_finset_pairwise Finset.univ a) (span_of_finset_pairwise Finset.univ b)
  have hsplit := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure (span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c)
  have hn := normed_smul_metric_space.norm_sq_expansion (span_of_finset_pairwise Finset.univ a) (span_of_finset_pairwise Finset.univ b)
  have hsA := normed_smul_metric_space.norm_sq_eq_sq_norm (span_of_finset_pairwise Finset.univ a)
  have hsB := normed_smul_metric_space.norm_sq_eq_sq_norm (span_of_finset_pairwise Finset.univ b)
  have hsC := normed_smul_metric_space.norm_sq_eq_sq_norm (span_of_finset_pairwise Finset.univ c)
  have preservation := normed_smul_metric_space.inner_symm_normed_cone_structure (span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c)
  have log_height_bound : ∑ i, (inner_product_form (a i) (a i) + inner_product_form (b i) (b i) + 2 * inner_product_form (a i) (b i) + inner_product_form (c i) (c i) -
      2 * inner_product_form (c i) (a i) - 2 * inner_product_form (c i) (b i)) ≤ ∑ _i : ν, 8 * K * ε :=
    Finset.sum_le_sum fun i _ => bounded_midpoint_inequality (a i) (b i) (c i) K ε (hna i) (hnb i) (hnc i) (hd i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at log_height_bound
  rw [← exp_cancel, ← h_lin_form_bound, ← intro_hypothesis_4, ← hAB, ← hCA, ← hCB] at log_height_bound
  nlinarith

end spectral_character_approximation.main_structure_spectral_character_approximation.midpoint_norm_and_distance_bounds

end
