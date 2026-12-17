module

public import Proofs.index_restriction_decomposition
public import Proofs.weight_subadditivity
public import Proofs.cardinality_automorphism_bounds
public import Proofs.operator_norm_and_concentration
public import Proofs.entropy_norm_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.height_bound_constants
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monotone_decreasing_height_bound_constants (E : main_structure_spectral_character_approximation L) {m r r' q : ℕ} (h : E.good_norm_condition m r q) (hr : r' ≤ r) : E.good_norm_condition m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem bounded_by_top (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h : E.good_norm_condition m r q) : (q : ℝ) ≤ E.top := by
  have lo_sq_bound : 0 < E.Υ := pow_pos E.p.1.P.prop.pos _
  rcases h.2.2 with h' | h'
  · exact_mod_cast (Nat.le_mul_of_pos_right q lo_sq_bound).trans h'
  · exact_mod_cast h'.le

open Classical in
theorem le_height_bound_constants (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.fiber_sum f V ≤ E.total_index_sum f := by
  unfold fiber_sum total_index_sum
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def indicator_threshold_def (f : quotient_valid_sections L) : weight_function_type L := fun τ j k => if k < f τ j then 1 else 0

theorem indicator_eq_height_bound_constants (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) : E.weighted_step_function (indicator_threshold_def f) = E.mk_word f := by
  funext τ k μ
  unfold weighted_step_function mk_word indicator_threshold_def
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem finset_sum_norm_triangle {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm _ _).trans (add_le_add le_rfl ih)

theorem existence_of_height_bound_constant_height_bound_constants : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, uniform_random_variable (X i)) →
      norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) ≤ Fintype.card ν * (2 * E.Z ^ 2) := by
  obtain ⟨c₁, h₁⟩ := crt_combining_and_approximation_framework.single_var_weight_sq_bound (L := L)
  obtain ⟨c₂, h₂⟩ := crt_combining_and_approximation_framework.exists_cubic_bound_on_automorphism_distance (L := L)
  refine ⟨c₁ + c₂, fun E hE ν _ _ m a q _ X ha hX => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.sc_T_lower_bound])
  have hi : ∀ i, norm_from_origin (E.ℛ.sieve_map_definition (a i) (q i) (X i)) ≤ 2 * E.Z ^ 2 := by
    intro i
    rw [← spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
    have hsq := h₁ E (hE.mono (by omega)) m (q i) (a i) (X i) (ha i) (hX i)
    have hg := h₂ E (hE.mono (by omega)) m (a i) (ha i).2.2.2.1 (ha i).2.2.1
    have h0 := norm_nonneg_normed_cone_structure_3 (E.eval_S (a i) (q i) (X i))
    have iterate_height_growth : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
  unfold product_construction_diophantine_approximation_main_10
  refine (finset_sum_norm_triangle _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem matrix_linear_combination_truncation (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {r r' : ℕ} (hr : r' ≤ r) {q' : ℕ}
    (W : product_finite_type → vec_mod_q E.w.D q') {q : ι → ℕ} (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (i : ι) (o : product_finite_type)
    (h : E.lift_to_power r W o = E.matrix_transformed_family G r X i o) : E.lift_to_power r' W o = E.matrix_transformed_family G r' X i o := by
  funext d
  have hd := congrArg (ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r'))) (congrFun h d)
  simpa [lift_to_power, matrix_transformed_family, basis_repr_to_zmod, Finset.sum_apply, map_sum, map_zsmul, map_intCast,
    ZMod.cast_mul (pow_dvd_pow E.P hr), ZMod.cast_intCast (pow_dvd_pow E.P hr)] using hd

theorem matrix_combination_congruence (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q q' : ι → ℕ}
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (X' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)) (i : ι) (o : product_finite_type)
    (h : ∀ j, G i j ≠ 0 → E.lift_to_power r (X j) o = E.lift_to_power r (X' j) o) : E.matrix_transformed_family G r X i o = E.matrix_transformed_family G r X' i o := by
  unfold matrix_transformed_family
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G i j = 0
  · simp [hj]
  · rw [h j hj]

theorem unique_nonzero_preimage {μ : Type} [DecidableEq μ] {G : Matrix (Option μ) (Option μ) ℤ} (hG : G = 1 ∨ G = option_matrix μ)
    (i j : Option μ) (h : G i j ≠ 0) : j = i ∨ j = none := by
  rcases hG with rfl | rfl
  · by_contra hc
    push_neg at hc
    exact h (Matrix.one_apply_ne (Ne.symm hc.1))
  · unfold option_matrix at h
    split_ifs at h with h'
    · rcases h' with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.2
    · exact absurd rfl h

theorem matrix_combination_empty_index (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (i : Option Empty) (ω : product_finite_type) :
    E.matrix_transformed_family 1 r (fun _ : Option Empty => X) i ω = E.lift_to_power r X ω := by
  cases i with
  | some e => exact e.elim
  | none =>
    have hd : (default : Option Empty) = none := rfl
    simp [matrix_transformed_family, Fintype.sum_option, hd]

theorem distance_approximation_transitivity (E : main_structure_spectral_character_approximation L) {κ k : ℕ} {N : ℝ} (hN : N ≤ E.Z ^ κ) (x y x' y' : E.S.R.F)
    (hx : dist x x' ≤ (E.Z ^ (k + κ + 4))⁻¹) (hy : dist y y' ≤ (E.Z ^ (k + κ + 4))⁻¹)
    (hnx : norm_from_origin x ≤ N * (2 * E.Z ^ 2)) (hny : norm_from_origin y' ≤ N * (2 * E.Z ^ 2))
    (h : inner_product_form x' y' ≤ (E.Z ^ (k + κ + 4))⁻¹) : inner_product_form x y ≤ (E.Z ^ k)⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  set ε := (E.Z ^ (k + κ + 4))⁻¹
  set C := N * (2 * E.Z ^ 2)
  have e1 : inner_product_form x y ≤ inner_product_form x y' + C * ε := by
    have := abs_le.1 (cross_inner_product_approx x y y')
    nlinarith [norm_nonneg_normed_cone_structure_3 x, dist_nonneg (x := y) (y := y')]
  have e2 : inner_product_form x y' ≤ inner_product_form x' y' + C * ε := by
    have h' := cross_inner_product_approx y' x x'
    rw [inner_symm_normed_cone_structure y' x, inner_symm_normed_cone_structure y' x'] at h'
    have := abs_le.1 h'
    nlinarith [norm_nonneg_normed_cone_structure_3 y', dist_nonneg (x := x) (y := x')]
  have hC : 1 + 2 * C ≤ E.Z ^ κ * E.Z ^ 4 := by
    have h_le_self_pow_2 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    have : C ≤ E.Z ^ κ * (2 * E.Z ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h4 : 1 + 4 * E.Z ^ 2 ≤ E.Z ^ 4 := by
      have hz2 : 10000 ≤ E.Z ^ 2 := by nlinarith
      rw [show E.Z ^ 4 = E.Z ^ 2 * E.Z ^ 2 by ring]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E.Z ^ κ)
    nlinarith
  have hε : ε = (E.Z ^ k)⁻¹ / (E.Z ^ κ * E.Z ^ 4) := by
    simp only [ε]
    rw [pow_add, pow_add]
    ring
  calc inner_product_form x y ≤ inner_product_form x' y' + 2 * C * ε := by linarith
    _ ≤ ε + 2 * C * ε := by linarith
    _ = (E.Z ^ k)⁻¹ * (1 + 2 * C) / (E.Z ^ κ          * E.Z ^ 4) := by rw [hε]; ring
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hC (by        positivity)

theorem error_term_bound_height_bound_constants (E : main_structure_spectral_character_approximation L) (k : ℕ) (hcR : k + 8 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) E.beta_T_bounds.1.2.2.2.1
  have he0 := E.sc.chain_edge_lengths_positive
  have e_z_nonneg : E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ 1 := by
    have h1 : E.Z ^ (k + 6) ≤ E.sc.T ^ (k + 6) := pow_le_pow_left₀ (by linarith) hZT _
    have h2 : E.sc.T ^ (k + 8) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) hcR
    have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 6) := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 8) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := by gcongr
      _ ≤ 1 := h3
  have h_set_eq_2 : (E.Z ^ (k + 3))⁻¹ = E.Z ^ 3 / E.Z ^ (k + 6) := by
    rw [show k + 6 = (k + 3) + 3 by omega, pow_add E.Z (k + 3) 3,
      div_mul_cancel_right₀ (by positivity : E.Z ^ 3 ≠ 0)]
  rw [h_set_eq_2]
  have hpos : 0 < E.Z ^ (k + 6) := by positivity
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ 1 / E.Z ^ (k + 6) := by
    rw [le_div_iff₀ hpos]; linarith [e_z_nonneg]
  calc E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ 1 / E.Z ^ (k + 6) * (E.g.β * E.Z ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by positivity))
    _ = E.g.β * (E.Z ^ 3 / E.Z ^ (k + 6)) := by ring

theorem cardinality_weighted_bound (E : main_structure_spectral_character_approximation L) (k : ℕ) (hβ : 1 ≤ E.g.β) :
    (E.product_of_G.card : ℝ) * (2 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hcard := approximation_existence_and_bounds.card_bound_by_z_squared E
  have h_set_eq_2 : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ k)⁻¹ / E.Z ^ 3 := by rw [pow_add, mul_inv, div_eq_mul_inv]
  rw [h_set_eq_2]
  have h1 : (E.product_of_G.card : ℝ) * 2 ≤ E.Z ^ 3 := by nlinarith
  have transition_matrix_existence : 0 < (E.Z ^ k)⁻¹ := by positivity
  rw [show (E.product_of_G.card : ℝ) * (2 * (E.g.β * ((E.Z ^ k)⁻¹ / E.Z ^ 3))) =
    E.g.β * (E.Z ^ k)⁻¹ * ((E.product_of_G.card : ℝ) * 2 / E.Z ^ 3) by ring]
  have h2 : (E.product_of_G.card : ℝ) * 2 / E.Z ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) transition_matrix_existence.le)) (le_of_eq (mul_one _))

theorem truncated_sum_le_full_value (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds E f A τ j ≤ f τ j := by
  simp only [approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem truncated_sum_vanishes_beyond_bound (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    (hj : E.alg_closure_zmod_p_unitary_approximation_setup ≤ j) : approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds E f A τ j = 0 := by
  simp only [approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds]
  rw [if_neg (fun h => absurd h.1 (by omega))]

end spectral_character_approximation.main_structure_spectral_character_approximation.height_bound_constants

end
