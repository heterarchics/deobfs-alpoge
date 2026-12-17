import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple)

private theorem loc_zero_for_finite_type_family {𝒜 : Type} (Z : 𝒜 → integer_valued_function) : exists_nonvanishing_homogeneous Z Z 0 := by
  simp [exists_nonvanishing_homogeneous, probabilistic_independence_bounds.probability_x]

private theorem row_extraction_property {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] (α : σ) :
    compatible_weight_transfer (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (has_int_sieve_bilinear_intersection_axioms_2.int α))
      (fun _ : Unit => K.row_at_label σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [eval_2, growth_data_sorting_network_permutation_bounds.row_at_label, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem existence_of_approximate_point_with_bound (h_approx_update : embedding_exists) (bilinear_axioms : approximation_data_implies_structure_sieve_bilinear_intersection_axioms_3) (valuation_shift : all_frame_structures_hold) {A : masking_structure}
    {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ]
    (Z : σ × K.C → integer_valued_function) (z : σ → ℝ) (h_trans_basis_3 : realizes_L Z (K.shifted_value z) 0)
    (hsize : ∀ α, K.size_bound_class (has_int_sieve_bilinear_intersection_axioms_2.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.equivariant_module (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.scaled_lambda 90 * K.lam * K.J)) y ∧
      K.S.almost_every_def (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.ratfunc_eval_and_deriv_pair P Z (K.row_at_label σ) (Pi.single i t) y ((t : ℝ) * K.scaled_lambda 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : realizes_L (fun I => Z (α, I)) (fun I => z α + weight_complement K.x I) 0 :=
    bounded_height_framework_2.E.tree_node_tree_pullback_submodule.restated_encoding_approximation_entropy_2 Z (K.shifted_value z) 0 h_trans_basis_3 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, almost_every, hD⟩, B, hB, hrep⟩ := hK.one (has_int_sieve_bilinear_intersection_axioms_2.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, h_y_exists_2, h_approx_point, h_approx_growth, hdist⟩ := A.approximate_scalar_multiple_existence hfin almost_every.exists_bounded t
  refine ⟨y, ⟨h_y_exists_2, h_approx_point, h_approx_growth.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP theta_in_nonunits => ?_⟩
  have hframe : matrix_nonsingularity_mod_p P (K.row_at_label σ) := ((valuation_shift K).1 σ).frame P
  have h1 : K.S.ratfunc_eval_and_deriv_pair P Z (fun _ : Unit => K.row_at_label σ α) (Pi.single ((), j) 1) y₁ (K.scaled_lambda 90)
      (100 * K.π) := by
    have := (bilinear_axioms K.S P _ _ _ _ _ _ hP (hrep P hP theta_in_nonunits)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (loc_zero_for_finite_type_family _) (row_extraction_property K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (bilinear_axioms K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (bilinear_axioms K.S P _ _ _ _ _ _ hP h2).of_target y ((t : ℝ) * K.scaled_lambda 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (h_approx_update K.S P (K.row_at_label σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE


private theorem bounded_value_range {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hN : K.parameter_constraints_scaled_element_existence) {b : Bool} {z : ℝ}
    (h : K.size_bound_class b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, h_root_subfield, term_zjxdia, hW, inv_decomp_hypotheses, hx⟩ := hN.root_in_subfield
  have left_kernel_of_one_minus_eps := hN.j_positive
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.scaled_power_inequality_parameter_bounds_inequalities left_kernel_of_one_minus_eps.le (by norm_num)
  have h_div_le_self : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self left_kernel_of_one_minus_eps.le (hN.q_pow_ge_one 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.growth_rate_param := by simpa [growth_data_sorting_network_permutation_bounds.size_bound_class] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.bound_value + i * K.L := by
      simpa [growth_data_sorting_network_permutation_bounds.size_bound_class] using h
    have hL := hN.L_pos
    have i_le_k_pow13 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have ik_le_jk_plus_lk : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right i_le_k_pow13 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.q_pow_thirteen_times_l_equals_j, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left left_kernel_of_one_minus_eps.le (hN.q_pow_pos 12) (hN.q_pow_monotone (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have h_div_nonneg_2 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg left_kernel_of_one_minus_eps.le (hN.q_pow_pos 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem K_expansion {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.weighted_sum_sieve_parameters_and_approximation z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [growth_data_sorting_network_permutation_bounds.weighted_sum_sieve_parameters_and_approximation, measure_minkowski_constructions.top_val, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem main_entry_point : prop_k_sieve_bilinear_intersection_axioms := by
  intro h_intro_133 h_approx_update bilinear_axioms h_intro_19 valuation_shift A n K hK σ _ _ _ Z z a h_trans_basis_3 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    existence_of_approximate_point_with_bound h_approx_update bilinear_axioms valuation_shift hK Z z h_trans_basis_3 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with card_def_2
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with r_def
  have h_val_integrality : N ≤ K.Q ^ 16 := by
    rw [card_def_2, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.pair_n_le_m_plus_one
  have h_n_le_k_pow16 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast h_val_integrality
  have h_psi_prop_3 : 1 ≤ K.ρ₁ := hN.card_is_finite.2.1
  have hk : 1 ≤ K.k := (hN.q_pow_ge_one_nat 122).trans hN.nodes.1
  have h_rho_le_k_rho : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have h_reduction_bound : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ h_val_integrality
      _ = K.Q ^ 45 * K.ρ₁ := by rw [r_def]; ring
      _ ≤ K.ρ₀ := hN.card_is_finite.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.q_pow_ge_one_nat 28) h_psi_prop_3
    have hQ := hN.q_lower_bound
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [r_def, this]
    nlinarith
  have left_kernel_of_one_minus_eps := hN.j_positive
  have hL := hN.lam_pos_parameter_bounds_inequalities
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.scaled_lambda 90 * K.lam * K.J
    with h_c_def_4
  have h_equivariant_module : ∀ i, A.equivariant_module R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have h_sum_eq_13 : ∑ i, ((a i : ℝ) * c i + K.S.entropy_bound_m) =
      K.weighted_sum_sieve_parameters_and_approximation z a + (∑ i, (a i : ℝ)) * (K.scaled_lambda 90 * K.lam * K.J) + N * K.S.entropy_bound_m := by
    rw [K_expansion, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [h_c_def_4, mul_add]
    rfl
  have exists_homogeneous_representative : (N : ℝ) * K.S.entropy_bound_m ≤ K.J := by
    calc (N : ℝ) * K.S.entropy_bound_m ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.entropy_bound_m (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (h_n_le_k_pow16.trans (hN.q_pow_monotone (by norm_num)))
            (div_nonneg left_kernel_of_one_minus_eps.le (hN.q_pow_pos 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.q_pow_pos 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have h_sum_bound_18 : (∑ i, (a i : ℝ)) * (K.scaled_lambda 90 * K.lam * K.J) ≤ K.scaled_lambda 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.scaled_lambda 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.scaled_lambda 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.w_pos 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.scaled_lambda 90) * K.lam * K.J := by ring
      _ = K.scaled_lambda 62 * K.lam * K.J := by rw [hN.w_power_shift (by norm_num : 90 = 62 + 28)]
  have h_lambda_shrink : 100 * K.scaled_lambda 62 ≤ K.scaled_lambda 60 := hN.w_strict_shrink (by norm_num)
  have lam_ge_hundred : (100 : ℝ) ≤ K.lam := by
    have := hN.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.group_order_times_T_power_bound
  have scaled_lambda_ge_one : 1 ≤ K.scaled_lambda 60 := hN.w_ge_one_bounded le_rfl
  have scaled_lambda_bound_2 : 100 * K.J ≤ K.scaled_lambda 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.scaled_lambda 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this left_kernel_of_one_minus_eps.le
  have h_sum_sieve : ∑ i, ((a i : ℝ) * c i + K.S.entropy_bound_m) ≤ K.weighted_sum_sieve_parameters_and_approximation z a + K.scaled_lambda 60 * K.lam * K.J := by
    have h1 : 100 * (K.scaled_lambda 62 * K.lam * K.J) ≤ K.scaled_lambda 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right h_lambda_shrink (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [h_sum_eq_13]
    linarith
  have log_height_bound_2 : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.n_le_q
    obtain ⟨norm_nonneg_z, hz2⟩ := bounded_value_range hN (hsize i.1)
    have hκ := K.S.kappa_nonneg
    exact mul_le_mul (mul_le_mul hj hN.sum_lo_sq_times.2 hκ hN.q_positive.le) hz2 norm_nonneg_z (by positivity)
  have weighted_sum_bound : K.weighted_sum_sieve_parameters_and_approximation z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [K_expansion]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (log_height_bound_2 i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.q_positive; positivity)
  have obtain_extra : K.weighted_sum_sieve_parameters_and_approximation z a + K.scaled_lambda 60 * K.lam * K.J ≤ K.D₁ := by
    have slope_eq_lambda : K.scaled_lambda 60 ≤ K.lam := (hN.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have hundred_q_pow_le : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.hundred_q_pow_i_le_q_pow_j (by norm_num)
    have h1 := hN.q_pow_ge_one 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.scaled_lambda 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right slope_eq_lambda (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.card_is_finite.2.2.1
    nlinarith
  have d1_le_d0 : K.D₁ ≤ K.D₀ := by
    have h_d1_nonneg : 0 ≤ K.D₁ := le_trans (by positivity) hN.card_is_finite.2.2.1
    have h_k_le_d : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left h_d1_nonneg h_k_le_d).trans hN.nodes.2.2.1
  have h_sum_le_height : ∑ i, ((a i : ℝ) * c i + K.S.entropy_bound_m) ≤ K.S.data_structure_height_bounds_and_theta_series_approximation := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.q_pow_ge_one 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_ge_one
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.D0_pos.le h1
    linarith [hN.low.2.1]
  have quadratic_fourier_bound : N * R ≤ K.S.quadratic_fourier_condition :=
    (h_reduction_bound.trans h_rho_le_k_rho).trans ((Nat.le_mul_of_pos_left _ (hN.q_pow_ge_one_nat 200)).trans hN.low.1)
  have h_ae_nonsingular : K.S.almost_every_def (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => matrix_nonsingularity_mod_p P (K.row_at_label σ) ∧
      ∀ i, K.S.ratfunc_eval_and_deriv_pair P Z (K.row_at_label σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.scaled_lambda 90 + 2)
        (100 * K.π) := by
    have := (h_intro_133 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (h_intro_133 K.S).mono this le_rfl fun P _ hP =>
      ⟨((valuation_shift K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨h_approx_witness, hxd_2, hxD⟩, h_approximation_5⟩ := h_intro_19 K.S Z (K.row_at_label σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.scaled_lambda 90 + 2) (100 * K.π) _ h_equivariant_module quadratic_fourier_bound h_sum_le_height h_ae_nonsingular
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at h_approximation_5
  have h_sum_bound_4 : ∑ i, ((a i : ℝ) * K.scaled_lambda 90 + 2 + K.S.sqrt_eight_lambda_eta) ≤ K.scaled_lambda 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.scaled_lambda 90 + 2 + K.S.sqrt_eight_lambda_eta) =
        (∑ i, (a i : ℝ)) * K.scaled_lambda 90 + N * (2 + K.S.sqrt_eight_lambda_eta) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← card_def_2]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.scaled_lambda 90 ≤ K.scaled_lambda 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.w_pos 90).le).trans_eq
        (hN.w_power_shift (by norm_num : 90 = 62 + 28))
    have h_q_pow_le_rho : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.q_lower_bound]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ h_psi_prop_3)).trans hN.card_is_finite.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast h_q_pow_le_rho)
    have reduction_coordinate_height_dichotomy := hN.card_is_finite.2.2.2
    have h_pow_le_9 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.q_pow_monotone (by norm_num)
    have pred_trace : 0 ≤ K.S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
    have h_scaled_bound_6 : (N : ℝ) * (2 + K.S.sqrt_eight_lambda_eta) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul h_n_le_k_pow16 (by linarith [hN.measurable_matrix_transpose_bound_by_one]) (by positivity) (hN.q_pow_pos 16).le
    have := hN.w_pos 62
    linarith
  have h_sieve_inequality : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.sieve_constant ≤ K.μ := by
    have hμ := hN.mu_one_nonneg_parameter_bounds_inequalities
    have h_last_bound_2 := hN.sieve_constant.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right h_n_le_k_pow16 (div_nonneg hμ (hN.q_pow_pos 20).le)).trans_eq
        (hN.power_shift_identity K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.scaled_power_inequality_parameter_bounds_inequalities hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.sieve_constant ≤ (K.Q : ℝ) ^ 16 * K.S.sieve_constant := mul_le_mul_of_nonneg_right h_n_le_k_pow16 h_last_bound_2
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.hundred_q_pow_i_le_q_pow_j (by norm_num)
    have h5 := hN.sieve_constant.2.1
    have reduction_coordinate_height_dichotomy : 100 * ((K.Q : ℝ) ^ 16 * K.S.sieve_constant) ≤ (K.Q : ℝ) ^ 20 * K.S.sieve_constant := by
      have := mul_le_mul_of_nonneg_right h4 h_last_bound_2
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := h_approximation_5
  refine ⟨x, ⟨h_approx_witness, hxd_2.mono h_reduction_bound, hxD.trans (h_sum_sieve.trans obtain_extra)⟩,
    ⟨⟨h_approx_witness, hxd_2.mono (by rw [one_mul]; exact h_reduction_bound.trans h_rho_le_k_rho), ?_⟩, B, ?_, fun P hP theta_in_nonunits => ?_⟩,
    hxD.trans h_sum_sieve⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (h_sum_sieve.trans obtain_extra)).trans d1_le_d0
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right h_sieve_inequality (zero_le_one.trans A.dim_ge_one))
  · obtain ⟨hfr, hd⟩ := hq P hP theta_in_nonunits
    refine ⟨hfr, fun E hE => (hd E ?_).trans h_sum_bound_4⟩
    simpa using hE

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
