module

public import Proofs.component_vector_construction
public import Proofs.approximation_independence
public import Proofs.large_param_existence_2
public import Proofs.entropy_bound_number_field
public import Proofs.prime_weight_entropy_bounds
public import Proofs.diophantine_approximation_sieve_2
public import Proofs.ring_hom_split_primes
public import Proofs.galois_approximation_norm
public import Proofs.uniform_fiber_surjectivity
public import Proofs.modular_truncation_map

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

set_option maxHeartbeats 800000 in
theorem deep_analytic_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
    haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
    haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_q.ne_zero⟩
    uniform_random_variable (poincare_section_data R X full_theorem_hypotheses_bundle) ∧ uniform_random_variable (paired_component_map R X full_theorem_hypotheses_bundle) ∧ Real.log (Fintype.card (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q)) ≤ R.Z ∧
      Real.log (Fintype.card ((Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D (Q ^ R.r')) × (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q))) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨linear_bound_coefficient, h_applied_6⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  refine ⟨linear_bound_coefficient, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨n_is_positive_choice_cardinality_bounds, h_pow_five⟩ := h_applied_6 threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have moller_column_decomposition : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have moller_character_formula : (0 : ℝ) ≤ d := by linarith
  obtain ⟨schwarz_lemma_monotonicity, h_e_eq_zero⟩ : ∃ schwarz_lemma_monotonicity : ℝ, schwarz_lemma_monotonicity = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  refine ⟨max n_is_positive_choice_cardinality_bounds 16, fun tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_q.ne_zero⟩
  have h_lower_bound_43 : (16 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_analytic_closure_5⟩ := h_pow_five tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx)
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have lx_nonneg : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have h_log_pos_2 : 0 < Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_pos (by linarith)
  have rank_subset_le : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.c_h_lower_bound R.ch_le_c
  have hT : (100 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have h_continuous_3 : tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have sc_t_le_h : tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.h := le_trans h_continuous_3 tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := by linarith
  have h_mem_t : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_closure_le : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.sc.lo :=
    le_trans h_mem_t (le_trans (le_self_pow₀ (by nlinarith) (by omega)) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound)
  have h_lo_le_one : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo := by linarith
  have ha0 : 0 < tendsto_to_zero_transverse_tendsto.a₀ := by show 0 < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x; exact mul_pos hh hx0
  have h_q0_norm_pos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have h_int_rat_pair : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have fourier_parity : 1 ≤ schwarz_lemma_monotonicity := by
    have ha := R.a_nonneg
    have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
    rw [h_e_eq_zero]; nlinarith
  have hxq : tendsto_to_zero_transverse_tendsto.x ≤ (R.q₀ : ℝ) :=
    calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ schwarz_lemma_monotonicity := Real.rpow_le_rpow_of_exponent_le hx1 fourier_parity
      _ ≤ R.q₀ := by rw [h_e_eq_zero]; exact R.analytic_closure_bound
  have h_log_ge_two_2 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le h_q0_norm_pos]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h_log_pos_6 : 0 ≤ Real.log R.q₀ := by linarith
  have q_prime_eq : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by simp [full_sieve_construction.q']
  have h_q_prime_pos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_one_le_lo_cubed : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := one_le_pow₀ h_lo_le_one
  have approximation_bound_4 : (R.q' : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 ≤ tendsto_to_zero_transverse_tendsto.q := by rw [q_prime_eq]; exact R.q_bound
  have q_norm_bound_2 : (R.q' : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by nlinarith
  have h_log_q_le_q : Real.log R.q' ≤ Real.log tendsto_to_zero_transverse_tendsto.q := Real.log_le_log h_q_prime_pos q_norm_bound_2
  have h_log_inverse_eq : Real.log tendsto_to_zero_transverse_tendsto.q ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
  have hN : (tendsto_to_zero_transverse_tendsto.N : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.N)))
      (t := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.I))) (f := tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (tendsto_to_zero_transverse_tendsto.N : ℝ) = ∑ b : Fin tendsto_to_zero_transverse_tendsto.I,
        (((Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin tendsto_to_zero_transverse_tendsto.I, (((Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, tendsto_to_zero_transverse_tendsto.x := Finset.sum_le_sum fun b _ => tendsto_to_zero_transverse_tendsto.fiber_card_bound_2 b
      _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.chain_module_at_index : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold full_sieve_construction.chain_module_at_index full_sieve_construction.log_q_zero full_sieve_construction.rescaled_eta
    have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.h_m0_pos
    exact grid_count_bound (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans tendsto_to_zero_transverse_tendsto.eta_bound_7 (by norm_num))) h_log_ge_two_2
  have hI0 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := Nat.cast_nonneg _
  have card_bound_10 : (Fintype.card R.irreducible_complex_representation_data : ℝ) + tendsto_to_zero_transverse_tendsto.I ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.irreducible_complex_representation_data = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index := by
      simp [full_sieve_construction.irreducible_complex_representation_data, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have h_finrank_pos : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) = d := by rw [hd, independent_set_frobenius_density.discriminator_card_equals_galois tendsto_to_zero_transverse_tendsto.w.tomasking_structure]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg moller_character_formula (by linarith : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1); linarith
  have h_det_norm_lower_bound : ((Fintype.card R.irreducible_complex_representation_data : ℝ) + tendsto_to_zero_transverse_tendsto.I) * (d * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2)) ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right card_bound_10 (mul_nonneg moller_character_formula (by positivity : (0 : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.irreducible_complex_representation_data := Nat.cast_nonneg _
  have hUp : uniform_random_variable fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o) := h_encard_le
  have b_in_k0 : uniform_random_variable (fun o b => full_theorem_hypotheses_bundle b o) := pair_independent_snd (E := fun o k => X k o) hUp
  have h_proper_analytic : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := fun b => ((indep_pi_iff (E := fun b o => full_theorem_hypotheses_bundle b o)).1 b_in_k0).1 b
  let e : (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') ≃
      (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) tendsto_to_zero_transverse_tendsto.q (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (z.2 (R.index_to_component k))), z.2)
      invFun := fun z => (fun k => z.1 k - basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) tendsto_to_zero_transverse_tendsto.q (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (z.2 (R.index_to_component k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have h_analytic_at_5 : uniform_random_variable (shifted_pair (fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o) (fun o b => full_theorem_hypotheses_bundle b o)) := indep_equiv_map hUp e
  have h_val_bound_6 : uniform_random_variable (fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o) := indep_fst h_analytic_at_5
  refine ⟨h_val_bound_6, ?_, ?_, ?_⟩
  ·
    have hdvd : Q ^ R.r' ∣ R.q' := by unfold full_sieve_construction.q'; exact Dvd.intro _ rfl
    let φ : ZMod R.q' →+ ZMod (Q ^ R.r') := (ZMod.castHom hdvd (ZMod (Q ^ R.r'))).toAddMonoidHom
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod (Q ^ R.r')))
    let f : (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') →+ (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D (Q ^ R.r')) :=
      AddMonoidHom.compLeft (AddMonoidHom.compLeft φ tendsto_to_zero_transverse_tendsto.w.D) (Fin tendsto_to_zero_transverse_tendsto.I)
    have bilinear_form_sub_left : Function.Surjective f := fun y =>
      ⟨fun b j => (hφ (y b j)).choose, funext fun b => funext fun j => (hφ (y b j)).choose_spec⟩
    have h_u_exists_4 : uniform_fiber_cardinality f := spectral_character_approximation.canonical_submodule_pair.box_projection_surjectivity.surjective_add_hom_satisfies f bilinear_form_sub_left
    have theta_series_eq := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.swap h_analytic_at_5
    have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.approximation_mapsto_under_morphisms theta_series_eq h_u_exists_4 (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (Equiv.refl _))
    convert h2 using 1
    funext o
    refine Prod.ext ?_ rfl
    funext b j
    show basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o) j = φ (full_theorem_hypotheses_bundle b o j)
    simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map]
    rw [spectral_character_approximation.main_structure_spectral_character_approximation.modular_truncation_maps.basis_reduction_mod_a]
    simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val]
  ·
    have hc1 : Real.log (Fintype.card (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q)) = R.complexity_bound_independence_sieve_construction := by
      unfold full_sieve_construction.complexity_bound_independence_sieve_construction
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    rw [hc1]; exact h_analytic_closure_5
  ·
    have norm_inv_two_complex_le_one : Real.log (Fintype.card ((Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D (Q ^ R.r')) × (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q))) =
        tendsto_to_zero_transverse_tendsto.I * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D * (R.r' * Real.log Q)) + R.complexity_bound_independence_sieve_construction := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      unfold full_sieve_construction.complexity_bound_independence_sieve_construction
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
      ring
    rw [norm_inv_two_complex_le_one]
    have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast R.prime_q.pos
    have h_one_le_gr : (Q : ℝ) ^ R.r' ≤ R.q' := by
      rw [q_prime_eq]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_int_rat_pair)
    have log_bound_25 : R.r' * Real.log Q ≤ Real.log tendsto_to_zero_transverse_tendsto.q := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) h_one_le_gr).trans h_log_q_le_q
    have log_q_nonneg_2 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := by linarith [tendsto_to_zero_transverse_tendsto.x_sq_log_bound, sq_nonneg tendsto_to_zero_transverse_tendsto.x]
    have h_nonneg_29 : R.complexity_bound_independence_sieve_construction = Fintype.card R.irreducible_complex_representation_data * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log tendsto_to_zero_transverse_tendsto.q) := by
      unfold full_sieve_construction.complexity_bound_independence_sieve_construction; ring
    have hD0 : (0 : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := Nat.cast_nonneg _
    have hsum : tendsto_to_zero_transverse_tendsto.I * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D * (R.r' * Real.log Q)) + R.complexity_bound_independence_sieve_construction ≤
        ((Fintype.card R.irreducible_complex_representation_data : ℝ) + tendsto_to_zero_transverse_tendsto.I) * (d * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2)) := by
      rw [h_nonneg_29, h_finrank_pos]
      have h1 : tendsto_to_zero_transverse_tendsto.I * (d * (R.r' * Real.log Q)) ≤ tendsto_to_zero_transverse_tendsto.I * (d * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_bound_25.trans h_log_inverse_eq) moller_character_formula) hI0
      have h2 : (Fintype.card R.irreducible_complex_representation_data : ℝ) * (d * Real.log tendsto_to_zero_transverse_tendsto.q) ≤ Fintype.card R.irreducible_complex_representation_data * (d * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_inverse_eq moller_character_formula) hP0
      linarith
    refine hsum.trans (h_det_norm_lower_bound.trans ?_)
    obtain ⟨G, hG⟩ : ∃ G : ℕ, G = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
    have wronskian_valuation_bounds_2 : 1 ≤ G := by rw [hG]; exact Fintype.card_pos
    have norm_inv_two_rat_le_one : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
    have h_d_le_q0_pow_g : d ≤ (R.q₀ : ℝ) ^ G := by
      rw [hd, ← hG]
      calc (G : ℝ) ≤ 2 ^ G := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ (R.q₀ : ℝ) ^ G := pow_le_pow_left₀ (by norm_num) norm_inv_two_rat_le_one G
    have h_log_le_q : Real.log R.q₀ ≤ R.q₀ := (Real.log_le_sub_one_of_pos h_q0_norm_pos).trans (by linarith)
    have ring_hom_row_transfer_2 : S ≤ 2 * d * (5 * R.q₀) := by
      have opaque_X_property_from_group_data : tendsto_to_zero_transverse_tendsto.x + 3 * Real.log R.q₀ + 1 ≤ 5 * R.q₀ := by linarith
      rw [hS]; exact mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by linarith)
    have hxa : tendsto_to_zero_transverse_tendsto.x ^ a * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.a_nonneg])
    have q_bracket_ne_zero : 10 * (R.q₀ : ℝ) ^ (G + 1) ≤ (R.q₀ : ℝ) ^ (10 * G) := by
      have z_sub_x_ne_zero : (2 : ℝ) ^ 8 ≤ (R.q₀ : ℝ) ^ (9 * G - 1) :=
        (pow_le_pow_left₀ (by norm_num) norm_inv_two_rat_le_one 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have he : (R.q₀ : ℝ) ^ (10 * G) = (R.q₀ : ℝ) ^ (G + 1) * (R.q₀ : ℝ) ^ (9 * G - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]
      have : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (G + 1) := by positivity
      nlinarith
    have three_component_ne_zero : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ a := Real.rpow_nonneg hx0.le _
    have rpow_nonneg_5 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    have one_point_weighted_sum_probabilistic_independence_bounds := R.z_upper_bound
    rw [← hG] at one_point_weighted_sum_probabilistic_independence_bounds
    calc (tendsto_to_zero_transverse_tendsto.I : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ 2 * S) ≤ tendsto_to_zero_transverse_tendsto.x ^ a * (tendsto_to_zero_transverse_tendsto.x ^ 2 * (2 * d * (5 * R.q₀))) :=
          mul_le_mul tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure (mul_le_mul_of_nonneg_left ring_hom_row_transfer_2 (by positivity)) (by positivity) three_component_ne_zero
      _ = 10 * (d * R.q₀) * (tendsto_to_zero_transverse_tendsto.x ^ a * tendsto_to_zero_transverse_tendsto.x ^ 2) := by ring
      _ ≤ 10 * ((R.q₀ : ℝ) ^ G * R.q₀) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_d_le_q0_pow_g (by linarith)) (by norm_num))
            hxa (by positivity) (by positivity)
      _ = 10 * (R.q₀ : ℝ) ^ (G + 1) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by ring
      _ ≤ (R.q₀ : ℝ) ^ (10 * G) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right q_bracket_ne_zero rpow_nonneg_5
      _ ≤ R.Z := one_point_weighted_sum_probabilistic_independence_bounds

end rational_approximation_existence_2

end spectral_character_approximation
