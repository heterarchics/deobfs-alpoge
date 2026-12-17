module
public import Proofs.modular_gauss_sum_operations
public import Proofs.reduction_distance_bounds
public import Proofs.reduction_map_monotonicity
public import Proofs.inner_product_boxplus_ops
public import Proofs.inner_product_identities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace distance_and_height_bounds

theorem distance_triangle_inequality_finset {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (t : Finset σ)
    (f : σ → X) (z : X) : ∑ q ∈ t, inner_product_form (f q) z ≤ inner_product_form (span_of_finset_pairwise t f) z := by
  have key : ∀ l : List σ, (l.map fun q => inner_product_form (f q) z).sum ≤ inner_product_form ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := additive_pairing z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [inner_symm_normed_cone_structure z (f q), inner_symm_normed_cone_structure z, inner_symm_normed_cone_structure z] at h
      linarith
  have e : ∑ q ∈ t, inner_product_form (f q) z = (t.toList.map fun q => inner_product_form (f q) z).sum := by
    exact (Finset.sum_map_toList t _).symm
  rw [e]
  exact key t.toList

theorem local_zero_of_section (E : main_structure_spectral_character_approximation L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ}
    [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (h : E.family_independence X) (i : ν) : uniform_random_variable (X i) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp h (f := fun x : (∀ j, vec_mod_q E.w.D (q j)) => x i)
    (entropy_decomposition_determinant.probabilistic_independence_bounds.surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun j => vec_mod_q E.w.D (q j)) i) (Function.surjective_eval i))

theorem height_bound_from_condition_distance_and_height_bounds (E : main_structure_spectral_character_approximation L) (k κ : ℕ) (hE : E.valid_encoding_structure_conditional_midpoint_protocol (k + 2 * κ + 2)) :
    E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ 1 := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have he0 := E.sc.chain_edge_lengths_positive
  have hZT : E.Z ≤ E.sc.T := by
    have h1 : E.Z ≤ E.Z ^ (k + 2 * κ + 2) := le_self_pow₀ (by linarith) (by omega)
    exact le_trans h1 hE.2.1
  have h1 : E.Z ^ (k + 2 * κ) ≤ E.sc.T ^ (k + 2 * κ) := pow_le_pow_left₀ (by linarith) hZT _
  have h2 : E.sc.T ^ (k + 2 * κ + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) hE.1
  have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 2 * κ) := by gcongr
    _ = E.sc.e * E.sc.T ^ (k + 2 * κ + 2) := by ring
    _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := by gcongr
    _ ≤ 1 := h3

theorem pairwise_distance_lower_bound_distance_and_height_bounds : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → bounded_measurable_function L)
      (b : ι' → bounded_measurable_function L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (Y : ∀ j, product_finite_type → vec_mod_q E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      (∀ j, E.parameter_size_constraints_complexity_degree_bounds m (b j) (q' j)) → E.family_independence X → E.family_independence Y →
      -(E.Z ^ k)⁻¹ ≤ inner_product_form (E.product_construction_diophantine_approximation_main_10 a q X) (E.product_construction_diophantine_approximation_main_10 b q' Y) := by
  intro κ k
  refine ⟨k + 2 * κ + 2, ?_⟩
  intro E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_norm_bound_9 hX hY
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hg : ∀ i j, -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form (E.ℛ.sieve_map_definition (a i) (q i) (X i)) (E.ℛ.sieve_map_definition (b j) (q' j) (Y j)) := by
    intro i j
    have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hFa i).2.2.2.1⟩
    have product_valuation_bound_relation_valuation_construction : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (b j) :=
      ⟨(h_norm_bound_9 j).1, (h_norm_bound_9 j).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (h_norm_bound_9 j).2.2.2.1⟩
    exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ hc1 hypotheses_imply_all_satisfying product_valuation_bound_relation_valuation_construction (hFa i).2.2.2.2 (h_norm_bound_9 j).2.2.2.2
      (local_zero_of_section E X hX i) (local_zero_of_section E Y hY j)
  have height_bound_bilinear : ∀ i, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      inner_product_form (E.ℛ.sieve_map_definition (a i) (q i) (X i)) (E.product_construction_diophantine_approximation_main_10 b q' Y) := by
    intro i
    have h := distance_triangle_inequality_finset Finset.univ (fun j => E.ℛ.sieve_map_definition (b j) (q' j) (Y j)) (E.ℛ.sieve_map_definition (a i) (q i) (X i))
    have hs : ∑ _j : ι', -(E.sc.e * E.sc.T ^ 2) ≤
        ∑ j : ι', inner_product_form (E.ℛ.sieve_map_definition (b j) (q' j) (Y j)) (E.ℛ.sieve_map_definition (a i) (q i) (X i)) :=
      Finset.sum_le_sum fun j _ => by rw [inner_symm_normed_cone_structure]; exact hg i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [inner_symm_normed_cone_structure]
    show _ ≤ inner_product_form (span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition (b j) (q' j) (Y j)) _
    linarith
  have cubic_diophantine_bound_for_helper_fn : -((Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
      inner_product_form (E.product_construction_diophantine_approximation_main_10 a q X) (E.product_construction_diophantine_approximation_main_10 b q' Y) := by
    have h := distance_triangle_inequality_finset Finset.univ (fun i => E.ℛ.sieve_map_definition (a i) (q i) (X i)) (E.product_construction_diophantine_approximation_main_10 b q' Y)
    have hs : ∑ _i : ι, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        ∑ i : ι, inner_product_form (E.ℛ.sieve_map_definition (a i) (q i) (X i)) (E.product_construction_diophantine_approximation_main_10 b q' Y) :=
      Finset.sum_le_sum fun i _ => height_bound_bilinear i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    show _ ≤ inner_product_form (span_of_finset_pairwise Finset.univ fun i => E.ℛ.sieve_map_definition (a i) (q i) (X i)) _
    linarith
  have h_j_bound_2 := height_bound_from_condition_distance_and_height_bounds E k κ hE
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.chain_edge_lengths_positive; positivity
  have h_set_eq_2 : 0 < E.Z ^ k := by positivity
  have hcc : (Fintype.card ι : ℝ) * (Fintype.card ι' : ℝ) ≤ E.Z ^ κ * E.Z ^ κ :=
    mul_le_mul hι hι' (by positivity) (by positivity)
  have v_le_bound_expr : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc hε0
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_j_bound_2 h_set_eq_2.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

theorem pairwise_distance_lower_bound_via_S : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → bounded_measurable_function L)
      (b : ι' → bounded_measurable_function L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (Y : ∀ j, product_finite_type → vec_mod_q E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      (∀ j, E.parameter_size_constraints_complexity_degree_bounds m (b j) (q' j)) → E.family_independence X → E.family_independence Y →
      -(E.Z ^ k)⁻¹ ≤ inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q' Y)) := by
  intro κ k
  obtain ⟨c, h⟩ := pairwise_distance_lower_bound_distance_and_height_bounds (L := L) κ k
  refine ⟨c, fun E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_norm_bound_9 hX hY => ?_⟩
  have h1 := h E hE m a b q q' X Y hι hι' hFa h_norm_bound_9 hX hY
  have h2 := additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.integral_monotone_in_distance E.S.res (E.product_construction_diophantine_approximation_main_10 a q X) (E.product_construction_diophantine_approximation_main_10 b q' Y)
  exact le_trans h1 h2

theorem square_difference_bound_distance_and_height_bounds {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem distance_perturbation_lower_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    inner_product_form x y - δ * (norm_from_origin x + 2 * norm_from_origin y + δ) ≤ inner_product_form x y' := by
  have hn : |norm_from_origin y - norm_from_origin y'| ≤ δ := by
    unfold norm_from_origin; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ norm_from_origin x := dist_nonneg
  have hy : 0 ≤ norm_from_origin y := dist_nonneg
  have h1 := square_difference_bound_distance_and_height_bounds hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := square_difference_bound_distance_and_height_bounds (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ norm_from_origin x + norm_from_origin y := by
    unfold norm_from_origin; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (norm_from_origin x + norm_from_origin y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold inner_product_form
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold norm_from_origin at e1 e2 ⊢
  nlinarith [e1, e2]

end distance_and_height_bounds

end spectral_character_approximation.main_structure_spectral_character_approximation

end
