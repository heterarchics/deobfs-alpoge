module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_transform_y_functional
public import Proofs.approximation_transfer_2
public import Proofs.additivity_distance_bounds
public import Proofs.tower_approx_bound
public import Proofs.approximant_distance_bound_2
public import Proofs.correlation_truncated_bound
public import Proofs.field_distance_crt
public import Proofs.isometry_distance_bounds_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem property_of_swap (n m : ℕ) [NeZero n] [NeZero m] :
    uniform_fiber_cardinality fun v : ZMod n × ZMod m => v.1 + ((v.2.val : ℕ) : ZMod n) := by
  intro c
  have e : {v : ZMod n × ZMod m // v.1 + ((v.2.val : ℕ) : ZMod n) = c} ≃ ZMod m :=
    { toFun := fun v => v.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, rfl⟩
        apply Subtype.ext
        simp
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem tower_collapse_identity {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (θ : ℝ≥0) (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ)
    {V : product_finite_type → Γ × Δ} (hV : uniform_random_variable V) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (ξ.Y (fun o => (V o).1) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) ⊞₂
                                                      y.Y (fun o => (V o).2) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) =
      ξ.Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) := by
  set A : product_finite_type → Γ := fun o => (V o).1
  set X : product_finite_type → Δ := fun o => (V o).2
  have h : uniform_random_variable (shifted_pair A X) := hV
  obtain ⟨hA, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have real_inequality_convexity : ∀ (ξ₁ : approximation_data_field_sieve_construction w Γ) (y₁ p₁ : approximation_data_field_sieve_construction w Δ),
      ξ₁.Y A ⊞₂ (y₁.Y X ⊞₂ p₁.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ p₁.Y X := fun ξ₁ y₁ p₁ =>
    (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hi (zero_norm_implies_special_property (ξ₁.mean A hA)) (ξ₁.fix A hA) (y₁.fix X hX)
      (p₁.fix X hX)).2
  have zmod4_eval_ring_hom : ∀ (ξ₁ ξ₂ : approximation_data_field_sieve_construction w Γ) (y₁ y₂ : approximation_data_field_sieve_construction w Δ),
      (ξ₁.Y A ⊞₂ ξ₂.Y A) ⊞₂ (y₁.Y X ⊞₂ y₂.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ (ξ₂.Y A ⊞₂ y₂.Y X) := by
    intro ξ₁ ξ₂ y₁ y₂
    have hm : (ξ₁.Y A ⊞₂ ξ₂.Y A).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ₁.mean A hA, ξ₂.mean A hA, add_zero]
    exact ((pythagorean_indep_families (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hi (zero_norm_implies_special_property (ξ₁.mean A hA)) (zero_norm_implies_special_property (ξ₂.mean A hA))
      (zero_norm_implies_special_property hm) (ξ₁.fix A hA) (ξ₂.fix A hA) (y₁.fix X hX) (y₂.fix X hX)).2.2).symm
  have hs := transform_Y_invariant_under_indep_decomp θ (φ := Prod.fst) (ψ := Prod.snd) (fun a b hab => by simpa using hab)
    (approximation_data_field_sieve_construction.box ξ y) V hV hi (ξ.fix A hA) (y.fix X hX) (ξ.mean A hA) (y.mean X hX) rfl
  have hz : ∀ (Γ' : Type) [Fintype Γ'] (U : product_finite_type → Γ'), (zero_2 : approximation_data_field_sieve_construction w Γ').Y U = 0 := fun _ _ _ => rfl
  have e1 : ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ y.Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A =
      (ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ y.Y X) := by
    have a1 := real_inequality_convexity ξ (approximation_data_field_sieve_construction.scaled_cycle θ) y
    have a2 := zmod4_eval_ring_hom ξ (approximation_data_field_sieve_construction.scaled_cycle θ) (add (approximation_data_field_sieve_construction.scaled_cycle θ) y) zero_2
    simp only [hz, normed_smul_metric_space.op_zero_right] at a2
    change ξ.Y A ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ y.Y X) = (ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ⊞₂ y.Y X at a1
    change (ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ y.Y X)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A at a2
    rw [← a1, a2]
  have e2 : (ξ.Y A ⊞₂ y.Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X =
      (ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ y.Y X) := by
    have choice_2_aI1_n1_le_k0_2T := zmod4_eval_ring_hom ξ (approximation_data_field_sieve_construction.scaled_cycle θ) y zero_2
    simp only [hz, normed_smul_metric_space.op_zero_right] at choice_2_aI1_n1_le_k0_2T
    change (ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ⊞₂ y.Y X = (ξ.Y A ⊞₂ y.Y X) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A at choice_2_aI1_n1_le_k0_2T
    have choice_a_n1_bound := real_inequality_convexity (add ξ (approximation_data_field_sieve_construction.scaled_cycle θ)) y (approximation_data_field_sieve_construction.scaled_cycle θ)
    change (ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ⊞₂ (y.Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) =
      ((ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ⊞₂ y.Y X) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X at choice_a_n1_bound
    rw [← choice_2_aI1_n1_le_k0_2T, ← choice_a_n1_bound, normed_smul_metric_space.op_commutativity (y.Y X)]
  change step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (ξ.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ y.Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) = _
  rw [e1, ← e2]
  exact hs

theorem sqrt_bound_by_count (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    2 * sieve_decay_power sc 2 + √(sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 +
      4 * sieve_decay_power sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2) + 4 * sieve_decay_power sc 2 ^ 2) ≤
      sieve_decay_power sc 3 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have e2 : sieve_decay_power sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold sieve_decay_power; norm_num
  have eval_rename_sum_inr_eq_aeval_map : sieve_decay_power sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold sieve_decay_power; norm_num
  set r : ℝ := sc.T ^ (-(91 / 1800 : ℝ)) with hr
  set k : ℝ := sc.T ^ (1 / 100 : ℝ) with hk
  set ε : ℝ := sieve_decay_power sc 2 with hε
  have hr0 : 0 ≤ r := by positivity
  have transition_matrix_existence : 0 ≤ k := by positivity
  have hε0 : 0 ≤ ε := by rw [e2]; positivity
  have eps_over_two_w_le : k * ε = r ^ 2 := by
    rw [e2, hk, hr, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have h_lt_cssup : ε ≤ r := by
    rw [e2, hr]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hsq : √(k ^ 2 + k * ε) ≤ k + r := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [eps_over_two_w_le]
    nlinarith
  have opaque_X_property_from_group_data : k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2 ≤ (4 * r) ^ 2 := by
    have h1 : 4 * ε * √(k ^ 2 + k * ε) ≤ 4 * ε * (k + r) := by gcongr
    have h2 : ε * r ≤ r * r := by gcongr
    nlinarith
  have bounded_integral_power_and_root : √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    exact opaque_X_property_from_group_data
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ sc.T ^ (657 / 48600 : ℝ) := by
    have a1 : (6 : ℝ) ^ (100 : ℕ) ≤ sc.T := by
      refine le_trans ?_ hT
      calc (6 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (100 : ℕ) := by gcongr; norm_num
        _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have a2 : (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    calc (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ := a2
      _ ≤ sc.T ^ ((100 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) a1 (by positivity)
      _ ≤ sc.T ^ (657 / 48600 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h3 : 6 * r ≤ sieve_decay_power sc 3 := by
    have : sieve_decay_power sc 3 = r * sc.T ^ (657 / 48600 : ℝ) := by
      rw [eval_rename_sum_inr_eq_aeval_map, hr, ← Real.rpow_add valuation_subring_integral]; norm_num
    rw [this]
    nlinarith
  calc 2 * ε + √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 2 * r + 4 * r := by gcongr
    _ = 6 * r := by ring
    _ ≤ sieve_decay_power sc 3 := h3

theorem distance_bound_under_tower {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂] {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : sc.T⁻¹ ≤ θ) (h_theta_le_bound_2 : θ ≤ 1) (hT : sieve_condition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (lie_exp_nilpotent_decomposition : w.field_sieve_data sc Q (fun m μ => min (a m μ) θ)) (h_approx_cond_6 : w.field_sieve_data sc Q (fun m μ => a m μ - θ))
    (h_approx_cond_15 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • a)) (h_approximation_conditions : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (approx_condition_2 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_approx_cond_11 : w.field_sieve_data sc Q₂ (fun m μ => min (a m μ) θ))
    {ζ : structure_with_cell_distance_bound w sc q a} {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q (fun m μ => min (a m μ) θ)}
    {h_shifted_approx_struct : structure_with_cell_distance_bound w sc q' (fun m μ => a m μ - θ)} {h_seminorm_choice : structure_with_cell_distance_bound w sc q (fun m μ => a m μ - θ)}
    {h_seminorm_extension : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • a)} {h_choose_3 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_seminorm_4 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))}
    (hζ : approximation_structure_zmod_equidistribution_main ζ) (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2) (h_range_base : approximation_structure_zmod_equidistribution_main h_shifted_approx_struct) (h_semi_norm : approximation_structure_zmod_equidistribution_main h_seminorm_choice) (chosen_seminorm : approximation_structure_zmod_equidistribution_main h_seminorm_extension) (h_seminorm_witness : approximation_structure_zmod_equidistribution_main h_choose_3)
    (h_seminorm_bound : approximation_structure_zmod_equidistribution_main h_seminorm_4) {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ⊞₂
        θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z))
      (h_cell_distance_bound_2.Y Z ⊞₂ h_shifted_approx_struct.Y X') ≤ sieve_decay_power sc 3 := by
  have hm := property_of_swap q q'
  let y₀ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
    perturbed_element_construction θ Prod.snd (preimage_2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm ζ.toapproximation_data_field_sieve_construction)
  let y₁ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
    perturbed_element_construction θ Prod.snd (preimage_2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_cell_distance_bound_2.toapproximation_data_field_sieve_construction)
  let y₂ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
    preimage_2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_seminorm_choice.toapproximation_data_field_sieve_construction
  let tensor_compat_var : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction θ Prod.snd (preimage_2 Prod.fst prod_fst_is_valid h_cell_distance_bound_2.toapproximation_data_field_sieve_construction)
  let y₂' : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := preimage_2 Prod.snd prod_snd_is_valid h_shifted_approx_struct.toapproximation_data_field_sieve_construction
  have hA : corner_distance_structure y₀ (add y₁ y₂) (2 * sieve_decay_power sc 2) := fun V hV =>
    cross_modular_distance.distance_bound_via_truncated_vectors hT hQ pair_second_component hq torsion_character_quotient_representation lie_exp_nilpotent_decomposition h_approx_cond_6 h_approx_cond_15 h_approximation_conditions approx_condition_2 hζ h_zeta_pow h_semi_norm chosen_seminorm h_seminorm_witness h_seminorm_bound
      (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₁ : corner_distance_structure (single_step 1 Prod.fst Prod.snd y₁) tensor_compat_var (sieve_decay_power sc 2) := fun V hV =>
    cross_modular_distance.tower_approximation_distance_bound_crt_filtration_approximation h_theta_le_bound_2 hT hQ pair_second_component hq lie_exp_nilpotent_decomposition hQ₂ h_q2_ne_q h_approx_cond_11 h_zeta_pow (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₂ : corner_distance_structure (single_step 1 Prod.fst Prod.snd y₂) y₂' (sieve_decay_power sc 2) := fun V hV =>
    cross_modular_distance.distance_bound_for_combined_approximants hT hQ pair_second_component hq h_approx_cond_6 h_semi_norm h_range_base (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have valuation_subring_integral : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hε : 0 ≤ sieve_decay_power sc 2 := Real.rpow_nonneg valuation_subring_integral _
  have transition_matrix_existence : 0 ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
  set E : ℝ := 2 * sieve_decay_power sc 2 + √(sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 +
      4 * sieve_decay_power sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2) + 4 * sieve_decay_power sc 2 ^ 2) with hE
  have hC : corner_distance_structure (single_step 2 Prod.fst Prod.snd y₀) (add tensor_compat_var y₂') E := by
    intro V hV
    have hd : dist (y₁.Y V) (y₂.Y V) ^ 2 ≤ dist (tensor_compat_var.Y V) (y₂'.Y V) ^ 2 + sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 :=
      cross_modular_distance.distance_inequality_truncated_shifted hθ h_theta_le_bound_2 hT hQ pair_second_component hq torsion_character_quotient_representation lie_exp_nilpotent_decomposition h_approx_cond_6 h_approx_cond_15 hQ₂ h_q2_ne_q h_approx_cond_11 h_zeta_pow h_semi_norm h_range_base chosen_seminorm
        (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hmid := distance_bounds_composed_maps.add_approx_triangle_ineq hε (mul_nonneg transition_matrix_existence hε) h₁ h₂ hV hd
    have hdl : dist (tensor_compat_var.Y V) (y₂'.Y V) ≤ sc.T ^ (1 / 100 : ℝ) :=
      cross_modular_distance.field_distance_bound_crt_filtration_approximation h_theta_le_bound_2 hT hQ pair_second_component hq lie_exp_nilpotent_decomposition h_approx_cond_6 h_zeta_pow h_range_base (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have h_sq_bound_7 : dist (tensor_compat_var.Y V) (y₂'.Y V) ^ 2 ≤ (sc.T ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
    have hB := corner_distance_structure.single_step 2 Prod.fst Prod.snd hA V hV
    have hsq : dist ((single_step 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add tensor_compat_var y₂').Y V) ^ 2 ≤
        sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 +
          4 * sieve_decay_power sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2) + 4 * sieve_decay_power sc 2 ^ 2 := by
      refine hmid.trans ?_
      gcongr
    calc dist ((single_step 2 Prod.fst Prod.snd y₀).Y V) ((add tensor_compat_var y₂').Y V)
        ≤ dist ((single_step 2 Prod.fst Prod.snd y₀).Y V) ((single_step 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) +
          dist ((single_step 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add tensor_compat_var y₂').Y V) := dist_triangle _ _ _
      _ ≤ E := add_le_add hB ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hF := corner_distance_structure.scale_tower θ (corner_distance_structure.perturbed_element_construction θ Prod.fst hC) (fun o => (Z o, X' o)) h_subset_4
  have key : dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ⊞₂
        θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z))
      ((scale_tower θ (perturbed_element_construction θ Prod.fst (add tensor_compat_var y₂'))).Y (fun o => (Z o, X' o))) ≤ E := hF
  have hreg : (scale_tower θ (perturbed_element_construction θ Prod.fst (add tensor_compat_var y₂'))).Y (fun o => (Z o, X' o)) = h_cell_distance_bound_2.Y Z ⊞₂ h_shifted_approx_struct.Y X' :=
    tower_collapse_identity θ h_cell_distance_bound_2.toapproximation_data_field_sieve_construction h_shifted_approx_struct.toapproximation_data_field_sieve_construction h_subset_4
  rw [hreg] at key
  exact key.trans (sqrt_bound_by_count hT.1)

end spectral_character_approximation.product_sum_tower_bounds
