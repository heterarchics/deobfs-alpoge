module

public import Proofs.zmod_tuple_bijections
public import Proofs.collision_bound_perturbation
public import Proofs.sieve_parameter_bounds_4
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.valid_modular_assignment

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation

section sieve_property_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem bijectivity_of_linear_map {κ m N : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (b : ℤ) (x : lifted_state 𝓔 N) : Function.Bijective fun A : ultrametric_germ_davenport (κ := κ) Q => shift_by_integer_modulus b A x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun A A' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [shift_by_integer_modulus] using this

theorem functorial_composition {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' → Γ) (hf : uniform_fiber_cardinality f)
    (t : ℕ → approximation_data_field_sieve_construction w Γ) (n : ℕ) (X : product_finite_type → Γ') :
    (spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.Z_F_property (fun i => matrix_word_data.preimage_2 f hf (t i)) n).Y X =
      (spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.Z_F_property t n).Y (fun o => f (X o)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.Z_F_property (fun i => matrix_word_data.preimage_2 f hf (t i)) n).Y X ⊞₂ (t n).Y (fun o => f (X o)) =
      (spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.Z_F_property t n).Y (fun o => f (X o)) ⊞₂ (t n).Y (fun o => f (X o))
    rw [ih]

def image_element {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (v : option_int_type) (i' : ℕ) (x : lifted_state 𝓔 N) :
    ↥(Finset.univ.image fun x : lifted_state 𝓔 N => filter_truncation v i' (lifted_eval 𝓔 N x)) :=
  ⟨filter_truncation v i' (lifted_eval 𝓔 N x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def add_zmod_contribution {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (v : option_int_type) (i' : ℕ) (b : ℤ) (α : is_norm_on_R2 κ m)
    (θ : ↥(Finset.univ.image fun x : lifted_state 𝓔 N => filter_truncation v i' (lifted_eval 𝓔 N x))) : ℤ :=
  if h : (α.2 : ℕ) ≤ i' then b * θ.1 (α.1, ⟨α.2, h⟩) else 0

theorem main_sieve_bound_sieve_main_bound {sc : sieve_parameter_context} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {q' : is_norm_on_R2 κ m → ℕ} [∀ α, NeZero (q' α)]
    (f : ultrametric_germ_davenport (κ := κ) Q → ∀ α, ZMod (q' α)) (h_u_exists_4 : uniform_fiber_cardinality f)
    (card_eq_fintype : Fintype.card (ultrametric_germ_davenport (κ := κ) Q) = Fintype.card (∀ α, ZMod (q' α)))
    (b : ℤ) (v : option_int_type) (st : is_norm_on_R2 κ m → ℕ → ℝ → ℝ≥0) (index_set_from_subset : ∀ α, w.field_sieve_data sc (q' α) (st α))
    (hinj : ∀ (S : Finset (is_norm_on_R2 κ m)) x, Function.Injective fun A => partial_action_rewrite f (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) S A x)
    {p : ℝ} (hp : p ≤ 1 / 4)
    (h_apply : ∀ (A : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N), uniform_random_variable (shifted_pair A X) → ∀ α,
      probability_x (fun o => lift_vec_to_O (fun o => f (shift_by_integer_modulus b (A o) (X o)) α) o ≠
        lift_vec_to_O (fun o => f (A o) α + ((b * filter_transform v (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_discrepancy_bound : ∀ (A : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N), uniform_random_variable (shifted_pair A X) → ∀ α,
      probability_x (fun o => lift_vec_to_O (fun o => f (A o) α + ((b * filter_transform v (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
        ZMod (q' α))) o ≠ b * filter_transform v (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 + lift_vec_to_O (fun o => f (A o) α) o) ≤
        sc.τ / 4)
    (hrows : ∀ i', ((Finset.univ.image fun x : lifted_state 𝓔 N => filter_truncation v i' (lifted_eval 𝓔 N x)).card : ℝ) ≤
      Real.exp sc.T) :
    Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b)
      (matrix_word_data.preimage_2 f h_u_exists_4 (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul ((m : ℝ≥0) - (α.2 : ℕ)) (index_set_from_subset α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (make_filter_object m v (lifted_eval 𝓔 N))
      (m * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound (2 * p + 2 * sc.τ) sc.T)))) := by
  classical
  set cyclotomic_field_class : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (q' α)) := fun α => (index_set_from_subset α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hKf
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have delta_sum_nonneg : 0 ≤ δ₁ := by
    have := sc.chain_edge_lengths_positive
    have : 0 ≤ entropy_growth_bound (2 * p + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ i' < m, Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) (matrix_word_data.preimage_2 f h_u_exists_4 (truncation_to_index cyclotomic_field_class i'))
      (spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.fiber_indicator_fiber_partition_decomposition 1 fun x => filter_truncation v i' (lifted_eval 𝓔 N x)) (((κ * (m + 1) : ℕ) : ℝ) * δ₁) := by
    intro i' _
    have h := multi_coordinate_perturbation_bound (sc := sc) f h_u_exists_4 card_eq_fintype (shift_by_integer_modulus b) (bijectivity_of_linear_map b)
      (Finset.univ.filter fun α : is_norm_on_R2 κ m => (α.2 : ℕ) ≤ i')
      (fun α => if (α.2 : ℕ) ≤ i' then cyclotomic_field_class α else matrix_word_data.zero_2)
      (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα])
      st index_set_from_subset (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα, hKf]; rfl)
      (fun x => filter_truncation v i' (lifted_eval 𝓔 N x)) (image_element 𝓔 v i')
      (fun x x' => by simp [image_element])
      (by simpa using hrows i') (add_zmod_contribution 𝓔 v i' b) hp (hinj)
      (fun A X h_mul_le_16 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_apply A X h_mul_le_16 α
        simpa [add_zmod_contribution, image_element, hα, filter_truncation] using this)
      (fun A X h_mul_le_16 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_discrepancy_bound A X h_mul_le_16 α
        simpa [add_zmod_contribution, image_element, hα, filter_truncation] using this)
    refine matrix_word_data.le_monotone_in_delta h ?_
    have hc : ((Finset.univ.filter fun α : is_norm_on_R2 κ m => (α.2 : ℕ) ≤ i').card : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    exact mul_le_mul_of_nonneg_right hc delta_sum_nonneg
  have hch := spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.le_composition_bound (bijectivity_of_linear_map b) m valuation_bound_estimate_discriminant_solution_decomposition
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hch
  have hN1 : matrix_word_data.corner_distance_structure (spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.Z_F_property (fun i' => matrix_word_data.preimage_2 f h_u_exists_4 (truncation_to_index cyclotomic_field_class i')) m)
      (matrix_word_data.preimage_2 f h_u_exists_4 (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul ((m : ℝ≥0) - (α.2 : ℕ)) (cyclotomic_field_class α))) 0 := by
    intro X hX
    rw [functorial_composition, dist_comm]
    exact smul_truncation_identity cyclotomic_field_class _ (matrix_word_data.composition_preserves_property_predicate_height_bounds h_u_exists_4 X hX)
  have hN2 : matrix_word_data.corner_distance_structure (spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.Z_F_property (fun i' => spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.fiber_indicator_fiber_partition_decomposition (w := w) 1
      fun x => filter_truncation v i' (lifted_eval 𝓔 N x)) m) (make_filter_object (w := w) m v (lifted_eval 𝓔 N)) 0 := by
    intro X hX
    rw [dist_comm]
    exact spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition.main_decomposition_m (w := w) m v (lifted_eval 𝓔 N) X hX
  have h3 := matrix_word_data.le_approximate_triangle_y (matrix_word_data.le_approximate_triangle hch hN1) hN2
  simpa using h3

end sieve_property_bounds

section Main

theorem existence_of_good_constant_sieve_main_bound : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (pairwise_ord_bounded : ℝ),
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) →
      (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * pairwise_ord_bounded * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.field_sieve_data sc (Q i) (Cone.truncate_at_j n' (𝒥.indicator 1))) (v : option_int_type),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) (filter_construction_from_bijective (κ := κ) J v) (make_filter_object m v (lifted_eval 𝓔 N)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨10, ?_⟩
  intro w sc g hE κ m N _ 𝓔 pairwise_ord_bounded h_lifted_eval_bound h_card_le_m Q _ hF _ b hb n' 𝒥 J v boolean_component_weight
  classical
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  by_cases posDef_trivial_identity : ∀ x α, b * lifted_eval 𝓔 N x α = 0
  · refine ⟨bijectivity_of_linear_map b, fun A X _ => ?_⟩
    have fiber_product_construction : (fun o => shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b (A o) (X o)) = A := by
      funext o α
      simp [shift_by_integer_modulus, posDef_trivial_identity]
    rw [fiber_product_construction, dist_self]
    exact h_kronecker
  push_neg at posDef_trivial_identity
  obtain ⟨x0, α0, kernel_nonzero_2⟩ := posDef_trivial_identity
  have hR1 : 1 ≤ pairwise_ord_bounded := by
    have h1 : lifted_eval 𝓔 N x0 α0 ≠ 0 := fun h => kernel_nonzero_2 (by rw [h, mul_zero])
    have h2 : (1 : ℝ) ≤ |(lifted_eval 𝓔 N x0 α0 : ℝ)| := by
      have : (1 : ℤ) ≤ |lifted_eval 𝓔 N x0 α0| := Int.one_le_abs h1
      exact_mod_cast this
    exact h2.trans (h_lifted_eval_bound x0 α0)
  have h_kappa_ge_one : 1 ≤ κ := Nat.pos_of_ne_zero fun h => by subst h; exact α0.1.elim0
  have h_log_pow_eq : 0 ≤ Real.log pairwise_ord_bounded := Real.log_nonneg hR1
  have h_kappa_bound_3 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
    nlinarith
  obtain ⟨hp, rho_cont_diff, h_sum_bound_3⟩ := algebraic_inequality_for_error (c := 10) le_rfl hE h_kappa_ge_one h_kappa_bound_3
  have rho_bound_2 : 2 / (g.β * sc.T) ^ 10 ≤ sc.τ / 4 := by
    obtain ⟨⟨_, term_dkpmwk⟩, _, _, h_bound_122, _⟩ := hE.beta_T_bounds
    have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
    have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_bound_122
    have beta_in_t : 100 * g.β ≤ (g.β * sc.T) ^ 10 := by
      have h1 : 1 ≤ g.β * sc.T := by nlinarith
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ (g.β * sc.T) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have prime_factor_result : 0 < g.β := by linarith
    have rho_pos : 0 < (g.β * sc.T) ^ 10 := by positivity
    rw [div_le_iff₀ rho_pos]
    have g_nonzero_tau : 0 ≤ sc.τ := sc.tau_positive_2.le
    have h1 : g.β⁻¹ / 4 * (100 * g.β) ≤ sc.τ / 4 * (g.β * sc.T) ^ 10 :=
      mul_le_mul (by linarith) beta_in_t (by positivity) (by positivity)
    have h2 : g.β⁻¹ / 4 * (100 * g.β) = 25 := by field_simp; norm_num
    linarith
  have hrows := fun v boolean_component_weight i' => cardinality_exp_bound hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle 𝓔 hR1 h_lifted_eval_bound h_card_le_m v boolean_component_weight i'
  have h_threshold_6 : 0 ≤ (m : ℝ) / (g.β * sc.T) ^ 10 := by positivity
  refine matrix_word_data.le_monotone_in_delta ?_ h_sum_bound_3
  rcases boolean_component_weight with rfl | rfl | rfl
  · exact main_sieve_bound_sieve_main_bound (zmod_polynomial_update (-1)) (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective (-1))) rfl b (some (-1))
      (fun _ => Cone.truncate_at_j n' (𝒥.indicator 1)) (fun α => J α.2) (injective_composed (-1) b) hp
      (fun A X h_mul_le_16 α => collision_bound_composed_perturbation rho_cont_diff hF (-1) b (by norm_num) h_lifted_eval_bound hb A X h_mul_le_16 α)
      (fun A X h_mul_le_16 α => (collision_bound_term rho_cont_diff hF (-1) b (by norm_num) h_lifted_eval_bound hb A X h_mul_le_16 α).trans rho_bound_2)
      (hrows _ (Or.inl rfl))
  · exact main_sieve_bound_sieve_main_bound (zmod_polynomial_update (-2)) (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective (-2))) rfl b (some (-2))
      (fun _ => Cone.truncate_at_j n' (𝒥.indicator 1)) (fun α => J α.2) (injective_composed (-2) b) hp
      (fun A X h_mul_le_16 α => collision_bound_composed_perturbation rho_cont_diff hF (-2) b (by norm_num) h_lifted_eval_bound hb A X h_mul_le_16 α)
      (fun A X h_mul_le_16 α => (collision_bound_term rho_cont_diff hF (-2) b (by norm_num) h_lifted_eval_bound hb A X h_mul_le_16 α).trans rho_bound_2)
      (hrows _ (Or.inr (Or.inl rfl)))
  · refine main_sieve_bound_sieve_main_bound zmod_tuple_reverse_index (bijective_implies_surjective_on_fintype bijective_index_reversal) (Fintype.card_of_bijective bijective_index_reversal) b none
      (fun _ => Cone.truncate_at_j n' (𝒥.indicator 1)) (fun α => J (Fin.rev α.2)) (injective_sieve_main_bound b) hp
      (fun A X h_mul_le_16 α => ?_)
      (fun A X h_mul_le_16 α => (collision_bound_single_term rho_cont_diff hF b h_lifted_eval_bound hb A X h_mul_le_16 α).trans (le_trans (by
        rw [div_le_div_iff_of_pos_right (by positivity)] <;> norm_num) rho_bound_2))
      (hrows _ (Or.inr (Or.inr rfl)))
    refine le_trans (le_of_eq ?_) h_threshold_6
    unfold probability_x
    rw [show {o | lift_vec_to_O (fun o => zmod_tuple_reverse_index (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b (A o) (X o)) α) o ≠
        lift_vec_to_O (fun o => zmod_tuple_reverse_index (A o) α + ((b * filter_transform none (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
          ZMod (Q (Fin.rev α.2)))) o} = ∅ from
      Set.eq_empty_of_forall_notMem fun o ho => ho (by simp [lift_vec_to_O, zmod_tuple_reverse_index, shift_by_integer_modulus, filter_transform])]
    simp

end Main

end spectral_character_approximation.valid_modular_assignment

namespace spectral_character_approximation.Filter.main_approximation_inequality

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_approximation_bound_main_approximation_inequality : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (pairwise_ord_bounded : ℝ),
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) →
      (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * pairwise_ord_bounded * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.field_sieve_data sc (Q i) (Cone.truncate_at_j n' (𝒥.indicator 1))) (v : option_int_type),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) (filter_construction_from_bijective (κ := κ) J v) (make_filter_object m v (lifted_eval 𝓔 N)) (zmod_equidistribution_main.sieve_decay_power sc 5) :=
  spectral_character_approximation.valid_modular_assignment.existence_of_good_constant_sieve_main_bound

end spectral_character_approximation.Filter.main_approximation_inequality
