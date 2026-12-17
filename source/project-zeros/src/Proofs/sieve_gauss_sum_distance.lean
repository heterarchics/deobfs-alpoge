module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.approximation_transfer_2
public import Proofs.crt_product_filtration
public import Proofs.additivity_distance_bounds
public import Proofs.tower_approx_bound
public import Proofs.approximant_distance_bound_2
public import Proofs.correlation_truncated_bound
public import Proofs.field_distance_crt
public import Proofs.tower_decomposition_identity
public import Proofs.isometry_distance_bounds_2
import Proofs.conditional_expectation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.diameter_width_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem zmod_product_injective_map (q q' : ℕ) [NeZero q] [NeZero q'] :
    uniform_fiber_cardinality (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {p : ZMod q × ZMod q' // p.1 + ((p.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem diameter_bound_via_sieve_constants {sc : sieve_parameter_context} (hT : sieve_condition sc) {dA d D' : ℝ} (h_val_nonneg : dA ≤ 2 * sieve_decay_power sc 2) (moller_character_formula : 0 ≤ d)
    (disc_ne_zero : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 +
      4 * sieve_decay_power sc 2 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2) + 4 * sieve_decay_power sc 2 ^ 2) :
    dA + d ≤ sieve_decay_power sc 3 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  set u : ℝ := sc.T ^ (1 / 5400 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow analytic_approx (by norm_num)
  have hu0 : 0 < u := by linarith
  have house_pow_le_pow_house : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 5400) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
    congr 1
    ring
  have hε : sieve_decay_power sc 2 = (u ^ 600)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold sieve_decay_power
    norm_num
  have h_eps_cubed_le_eps : sieve_decay_power sc 3 = (u ^ 200)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold sieve_decay_power
    norm_num
  have lam_ge_hundred : sc.T ^ (1 / 100 : ℝ) = u ^ 54 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have h_mem_filter : sc.T = u ^ 5400 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ u ^ 73 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (u ^ 73) ^ 74 ≤ 6 ^ 74 := pow_le_pow_left₀ (by positivity) hlt.le 74
    have h2 : u ^ 5400 ≤ (u ^ 73) ^ 74 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : (6 : ℝ) ^ 74 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_indep_family_2 : sc.T < sc.T :=
      calc sc.T = u ^ 5400 := h_mem_filter
        _ ≤ (u ^ 73) ^ 74 := h2
        _ ≤ 6 ^ 74 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := valuation_subring_integral
    exact lt_irrefl _ h_indep_family_2
  have tail_sum_lower_bound_2 : 6 * (u ^ 273)⁻¹ ≤ sieve_decay_power sc 3 := by
    rw [h_eps_cubed_le_eps, show u ^ 273 = u ^ 200 * u ^ 73 by ring, mul_inv]
    have ha : 0 < (u ^ 200)⁻¹ := by positivity
    have hb : u ^ 73 * (u ^ 73)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have corollary_Q : 0 < (u ^ 73)⁻¹ := by positivity
    have h_cayley_continuity : 6 * (u ^ 73)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy corollary_Q.le]
    nlinarith [mul_le_mul_of_nonneg_left h_cayley_continuity ha.le]
  set ε := sieve_decay_power sc 2 with set_eps
  set k : ℝ := (u ^ 273)⁻¹ with hk
  have transition_matrix_existence : 0 < k := by positivity
  have from_membership : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have pow_fiftyfour_ge_one : 1 ≤ u ^ 54 := one_le_pow₀ hu1
  have hs : sc.T ^ (1 / 100 : ℝ) * ε = k ^ 2 := by
    rw [lam_ge_hundred, hε, hk]
    field_simp
  have eps_u_sq_eq_k_sq : ε * u ^ 54 = k ^ 2 := by rw [← hs, lam_ge_hundred, mul_comm]
  have h_eps_bound_7 : ε ≤ k ^ 2 := by
    rw [← eps_u_sq_eq_k_sq]
    exact le_mul_of_one_le_right hε0 pow_fiftyfour_ge_one
  have transfer_prop_a : k ^ 2 ≤ 1 := by nlinarith
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 2 * u ^ 54 := by
    have local_cont_diff_congruence_2 : D' ^ 2 ≤ (u ^ 54) ^ 2 := pow_le_pow_left₀ disc_ne_zero (by rwa [lam_ge_hundred] at hD') 2
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ √((2 * u ^ 54) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hs]
          nlinarith [mul_le_mul pow_fiftyfour_ge_one pow_fiftyfour_ge_one zero_le_one (by linarith)]
      _ = 2 * u ^ 54 := Real.sqrt_sq (by positivity)
  have h4 : 4 * ε * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 8 * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * ε)
    nlinarith [this, eps_u_sq_eq_k_sq]
  have hε2 : ε ^ 2 ≤ k ^ 2 := by nlinarith
  have h_sq_le_5 : d ^ 2 ≤ (4 * k) ^ 2 := by
    have e1 : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [e1]
    linarith [hd, h4, hε2, hs]
  have term_zasiob : d ≤ 4 * k := (pow_le_pow_iff_left₀ moller_character_formula (by positivity) two_ne_zero).mp h_sq_le_5
  have degree_le_x : k ^ 2 ≤ k := by nlinarith
  linarith

theorem main_distance_bound_single {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : sc.T⁻¹ ≤ θ) (h_theta_le_bound_2 : θ ≤ 1) (hT : sieve_condition sc)
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (lie_exp_nilpotent_decomposition : w.field_sieve_data sc Q fun m μ => min (a m μ) θ)
    (h_approx_cond_6 : w.field_sieve_data sc Q fun m μ => a m μ - θ) (h_approx_cond_15 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • a))
    (h_approximation_conditions : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)))
    (approx_condition_2 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ)))
    (h_approx_cond_11 : w.field_sieve_data sc Q₂ fun m μ => min (a m μ) θ)
    {ζ : structure_with_cell_distance_bound w sc q a} {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q fun m μ => min (a m μ) θ}
    {h_shifted_approx_struct : structure_with_cell_distance_bound w sc q' fun m μ => a m μ - θ} {h_seminorm_choice : structure_with_cell_distance_bound w sc q fun m μ => a m μ - θ}
    {h_seminorm_extension : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • a)}
    {h_choose_3 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))}
    {h_seminorm_4 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ))}
    (hζ : approximation_structure_zmod_equidistribution_main ζ) (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2) (h_range_base : approximation_structure_zmod_equidistribution_main h_shifted_approx_struct) (h_semi_norm : approximation_structure_zmod_equidistribution_main h_seminorm_choice) (chosen_seminorm : approximation_structure_zmod_equidistribution_main h_seminorm_extension)
    (h_seminorm_witness : approximation_structure_zmod_equidistribution_main h_choose_3) (h_seminorm_bound : approximation_structure_zmod_equidistribution_main h_seminorm_4) {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'}
    (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (preserves_truncation Z (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2
        (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂
          (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X'))) (h_cell_distance_bound_2.Y Z) ≤
      sieve_decay_power sc 3 := by
  have hU : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V →
      uniform_random_variable fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) :=
    composition_preserves_property_predicate_height_bounds (zmod_product_injective_map q q')
  have hF : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (V o).1 :=
    composition_preserves_property_predicate_height_bounds prod_fst_is_valid
  have hS : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (V o).2 :=
    composition_preserves_property_predicate_height_bounds prod_snd_is_valid
  let sh : ZMod q × ZMod q' → ZMod q := fun p => p.1 + ((p.2.val : ℕ) : ZMod q)
  let y₀ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction θ Prod.snd (ζ.toapproximation_data_field_sieve_construction.preimage_2 sh hU)
  let y₁ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction θ Prod.snd (h_cell_distance_bound_2.toapproximation_data_field_sieve_construction.preimage_2 sh hU)
  let y₂ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := h_seminorm_choice.toapproximation_data_field_sieve_construction.preimage_2 sh hU
  let tensor_compat_var : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction θ Prod.snd (h_cell_distance_bound_2.toapproximation_data_field_sieve_construction.preimage_2 Prod.fst hF)
  let y₂' : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := h_shifted_approx_struct.toapproximation_data_field_sieve_construction.preimage_2 Prod.snd hS
  have hsum : corner_distance_structure y₀ (add y₁ y₂) (2 * sieve_decay_power sc 2) := fun W hW =>
    cross_modular_distance.distance_bound_via_truncated_vectors (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ pair_second_component hq torsion_character_quotient_representation lie_exp_nilpotent_decomposition h_approx_cond_6 h_approx_cond_15
      h_approximation_conditions approx_condition_2 hζ h_zeta_pow h_semi_norm chosen_seminorm h_seminorm_witness h_seminorm_bound hW
  have hg₁ : corner_distance_structure (single_step 1 Prod.fst Prod.snd y₁) tensor_compat_var (sieve_decay_power sc 2) := fun W hW =>
    cross_modular_distance.tower_approximation_distance_bound_crt_filtration_approximation (Z := fun o => (W o).1) (X' := fun o => (W o).2) h_theta_le_bound_2 hT hQ pair_second_component hq lie_exp_nilpotent_decomposition hQ₂
      h_q2_ne_q h_approx_cond_11 h_zeta_pow hW
  have hg₂ : corner_distance_structure (single_step 1 Prod.fst Prod.snd y₂) y₂' (sieve_decay_power sc 2) := fun W hW =>
    cross_modular_distance.distance_bound_for_combined_approximants (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ pair_second_component hq h_approx_cond_6 h_semi_norm h_range_base hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (tensor_compat_var.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 :=
    cross_modular_distance.distance_inequality_truncated_shifted hθ h_theta_le_bound_2 hT hQ pair_second_component hq torsion_character_quotient_representation lie_exp_nilpotent_decomposition h_approx_cond_6 h_approx_cond_15 hQ₂ h_q2_ne_q h_approx_cond_11 h_zeta_pow h_semi_norm h_range_base chosen_seminorm h_subset_4
  have log_height_upper_bound_height_bounds_and_monotonicity : dist (tensor_compat_var.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    cross_modular_distance.field_distance_bound_crt_filtration_approximation h_theta_le_bound_2 hT hQ pair_second_component hq lie_exp_nilpotent_decomposition h_approx_cond_6 h_zeta_pow h_range_base h_subset_4
  have nilpotent_approx_bound : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have h_kronecker : 0 ≤ sieve_decay_power sc 2 := Real.rpow_nonneg nilpotent_approx_bound _
  have hs0 : 0 ≤ sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 := mul_nonneg (Real.rpow_nonneg nilpotent_approx_bound _) h_kronecker
  have hmid := distance_bounds_composed_maps.add_approx_triangle_ineq h_kronecker hs0 hg₁ hg₂ h_subset_4 hd
  have hA := corner_distance_structure.single_step 2 Prod.fst Prod.snd hsum _ h_subset_4
  have h_push_eq : preserves_truncation Z ((add tensor_compat_var y₂').Y fun o => (Z o, X' o)) = h_cell_distance_bound_2.Y Z :=
    cross_modular_distance.tower_decomposition_identity (θ := θ) h_cell_distance_bound_2 h_shifted_approx_struct h_subset_4
  have hnum := diameter_bound_via_sieve_constants hT hA dist_nonneg dist_nonneg log_height_upper_bound_height_bounds_and_monotonicity hmid
  have hlip := sieve_projection_bounds.conditional_expectation_is_contraction Z ((single_step 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o))
    ((add tensor_compat_var y₂').Y fun o => (Z o, X' o))
  rw [h_push_eq] at hlip
  exact hlip.trans ((dist_triangle _ _ _).trans hnum)

end spectral_character_approximation.zmod_equidistribution_main.diameter_width_bounds

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem main_bound_finite_product : ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → sieve_condition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)) (h_cell_distance_bound_2 : ∀ α, structure_with_cell_distance_bound w sc (q α) fun m μ => min (a α m μ) θ)
      (h_shifted_approx_struct : ∀ α, structure_with_cell_distance_bound w sc (q' α) fun m μ => a α m μ - θ)
      (h_seminorm_choice : ∀ α, structure_with_cell_distance_bound w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_cell_distance_bound_2 α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_shifted_approx_struct α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_seminorm_choice α)) →
    ∀ (h_seminorm_extension : ∀ α, structure_with_cell_distance_bound w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_choose_3 : ∀ α, structure_with_cell_distance_bound w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_seminorm_4 : ∀ α, structure_with_cell_distance_bound w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, approximation_structure_zmod_equidistribution_main (h_seminorm_extension α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_choose_3 α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_seminorm_4 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.field_sieve_data sc (Q α) (a α)) ∧ Nonempty (w.field_sieve_data sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.field_sieve_data sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.field_sieve_data sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    corner_distance_structure (push_product_fst_snd θ q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction)
      (sieve_decay_power sc 3 * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hθ h_theta_le_bound_2 hT _ ζ h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice hζ h_zeta_pow h_range_base h_semi_norm h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound
    hq hQ pair_second_component left_kernel_of_one_minus_eps h_shift_le_out Q₂ _ hQ₂ h_q2_ne_q hypothesis_14
  have h_tail_sum_nonneg_3 : 0 ≤ sieve_decay_power sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have log_bound_8 : corner_distance_structure (push_product_fst_snd θ q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction)
      (√(∑ _α : σ, sieve_decay_power sc 3 ^ 2)) := by
    refine cross_modular_distance.dist_bound_implies_approximate_relation θ (e := fun _ => sieve_decay_power sc 3) (fun _ => h_tail_sum_nonneg_3) (fun α Z X' h_subset_4 => ?_)
    obtain ⟨torsion_character_quotient_representation, lie_exp_nilpotent_decomposition, h_approx_cond_6⟩ := left_kernel_of_one_minus_eps α
    obtain ⟨h_approx_cond_15, h_approximation_conditions, approx_condition_2⟩ := h_shift_le_out α
    exact diameter_width_bounds.main_distance_bound_single hθ h_theta_le_bound_2 hT (hq α) (hQ α) (pair_second_component α) (hQ₂ α) (h_q2_ne_q α) torsion_character_quotient_representation.some lie_exp_nilpotent_decomposition.some h_approx_cond_6.some
      h_approx_cond_15.some h_approximation_conditions.some approx_condition_2.some (hypothesis_14 α).some (hζ α) (h_zeta_pow α) (h_range_base α) (h_semi_norm α) (chosen_seminorm α) (h_seminorm_witness α)
      (h_seminorm_bound α) h_subset_4
  intro X hX
  refine (log_bound_8 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq h_tail_sum_nonneg_3]
  ring

end spectral_character_approximation.zmod_equidistribution_main
