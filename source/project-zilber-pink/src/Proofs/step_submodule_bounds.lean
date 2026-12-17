module

public import Proofs.matrix_step_invariance
public import Proofs.submodule_map_preimage
public import Proofs.entropy_degree_bounds
public import Proofs.pi_map_submodule_rank
public import Proofs.linear_factor_splits
public import Proofs.indicator_matrix_lattice
public import Proofs.pow_submodule_relation
public import Proofs.submodule_relation_props
public import Proofs.matrix_nonsingular_property
public import Proofs.submodule_rank_bounds
public import Proofs.int_matrix_ring_map

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.adapted_step_submodule_bounds
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem valuation_of_constructed_element (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.sub_module_closure_inductive (sub_infimum E s n e) :=
  matroid_structure_entropy_decomposition_determinant_3.filter_map_iInf fun v => matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ (matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem determinant_power_inverse_product (g : Matrix (Fin 2) (Fin 2) ℚ) (hg : g.det ≠ 0) (e : ℕ) :
    matrix_step_filtration_foundations.left_J_negation g e * matrix_step_filtration_foundations.left_J_negation g⁻¹ e = 1 := by
  rw [← matrix_step_filtration_foundations.mul_anti, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), matrix_step_filtration_foundations.matrix_fn_identity]

theorem submodule_power_bound_adapted_step_submodule_bounds (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (v : Fin k) (a : ℤ) (e : ℕ) {U : A.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℕ))) : matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin e) U ≤ sub_step E v a e := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_eq_pow_of_right_inverse (determinant_power_inverse_product (E.g v) (E.det v) e) U]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ?_
  rw [← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow]
  exact matrix_step_filtration_foundations.pi_map_mono hU

theorem map_scalar_identity {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℤ) :
    matrix_map_int_to_ring ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext i j
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem H_at_least_one (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) : 1 ≤ E.H := by
  by_contra h
  have hH : E.H = 0 := by omega
  have hb := E.bound ⟨0, hk⟩
  rw [hH] at hb
  have hz : E.parameterized_level_map ⟨0, hk⟩ = 0 := by
    ext i j
    have hij : (E.parameterized_level_map ⟨0, hk⟩ i j).natAbs ≤ matrix_max_abs_entry (E.parameterized_level_map ⟨0, hk⟩) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.parameterized_level_map ⟨0, hk⟩ p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    exact Int.natAbs_eq_zero.mp (by omega)
  have h1 := E.one ⟨0, hk⟩
  rw [hz, Matrix.det_zero] at h1
  exact zero_ne_one h1

theorem weight_sum_at_least_one (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : bounded_antitone_word E s W) : 1 ≤ ∑ v, s v :=
  (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))


theorem measure_bound_on_step_submodule (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : bounded_antitone_word E s W) (n : ℤ) :
    finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n (2 * ∑ v, s v + 1))
        (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
  have reduce_polynomial_identity_to_S : ∀ p : (Σ v, Fin (s v)), (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O, finite_strict_complete_distance.rank_direct_sum_additive, matrix_step_filtration_foundations.card_pi_unit_eq_sum]
  have h1 := valuation_degree_upper_bound E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), finite_strict_complete_distance.theta_log_map ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) ≤
      ∑ _p : (Σ v, Fin (s v)), finite_strict_complete_distance.theta_log_map (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => finite_strict_complete_distance.rank_monotone_in_naturals (reduce_polynomial_identity_to_S p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), finite_strict_complete_distance.theta_log_map (W (n - 3)) = (∑ v, s v : ℕ) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem degree_step_difference_bound (d : entropy_structure A) (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : bounded_antitone_word E s W) (n : ℤ) :
    d.deg (sub_infimum E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2))) -
        36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (sub_infimum E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) := by
  have h_iterate_bound_23 := weight_sum_at_least_one hk E hW
  have one_le_h := H_at_least_one hk E
  obtain ⟨isomorphism_data_affine_map_intertwining, hinj, hN, measurable_g⟩ := matrix_injective_step_construction hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  set Z := matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) with one_point_weighted_sum_probabilistic_independence_bounds
  have h_morphism_eval_2 : ∀ p : (Σ v, Fin (s v)), A.sub_module_closure_inductive ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) :=
    fun p => (E.fin p.1).2 _
  have w_omega_bound : A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n (2 * ∑ v, s v + 1)) Z) :=
    matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (valuation_of_constructed_element E s n _) (matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property h_morphism_eval_2)
  have h_monic_eval : A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow]
    exact matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun _ => hW.word _
  have hle : matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n (2 * ∑ v, s v + 1)) Z := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_monotone (le_iInf fun v => submodule_power_bound_adapted_step_submodule_bounds E v _ _ fun i => ?_) ?_
    · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
      have h2 := hW.le v n
      have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℕ)) :=
        (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
      exact h1.trans (h2.trans h3)
    · rw [← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow]
      refine matrix_step_filtration_foundations.pi_map_mono fun p => ?_
      have h2 := hW.le p.1 (n + 1)
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      refine h2.trans ((E.z p.1).anti ?_)
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]
  have hN' : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ isomorphism_data_affine_map_intertwining) (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
    push_cast
    exact hN
  have hN1 : 1 ≤ (2 * E.H) ^ (3 * ∑ v, s v) := Nat.one_le_pow _ _ (by omega)
  have hrel := degree_difference_under_injective_map d w_omega_bound h_monic_eval hle isomorphism_data_affine_map_intertwining hinj hN1 hN'
  rw [measurable_g] at hrel
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have log_cubed_bound_3 : finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_3.g_S_bound isomorphism_data_affine_map_intertwining (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    obtain ⟨s', q, hq, hs'⟩ := injective_mulvec_has_integer_adjugate hinj
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    refine matrix_rank_step_function.rank_map_eq_of_split (s := ((q : ℚ)⁻¹) • matrix_map_int_to_ring ℚ s') ?_ _
    rw [Matrix.smul_mul, ← closed_sub_lattice_presentation.map_matrix_mul_is_mul, hs', map_scalar_identity, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have h_zero_locus_prop : matroid_structure_entropy_decomposition_determinant_3.g_S_bound isomorphism_data_affine_map_intertwining (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1 + ∑ v, s v)) (W (n + 2)) := by
    refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps _ _) ?_
    rw [log_cubed_bound_3, finite_strict_complete_distance.sub_measure_pow_scaling, finite_strict_complete_distance.sub_measure_pow_scaling, hcard, Fintype.card_fin]
  have h_deriv_degree_le : d.deg (matroid_structure_entropy_decomposition_determinant_3.g_S_bound isomorphism_data_affine_map_intertwining (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      d.deg (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [h_zero_locus_prop, ← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow, ← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow,
      d.degree_union_sum fun _ => hW.word _, d.degree_union_sum fun _ => hW.word _]
    simp [Finset.sum_const, hcard]
  have deg_submodule_elimination : d.deg (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n (2 * ∑ v, s v + 1)) Z) =
      d.deg (sub_infimum E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) := by
    rw [d.sum_submodule _ _ (valuation_of_constructed_element E s n _) (matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property h_morphism_eval_2), d.degree_union_sum h_morphism_eval_2]
  have h_log_bound_nonneg : finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n (2 * ∑ v, s v + 1)) Z) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := measure_bound_on_step_submodule hk E hW n
  have log_cubed_bound_5 : finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * finite_strict_complete_distance.theta_log_map (W (n + 2)) := by
    rw [finite_strict_complete_distance.sub_measure_pow_scaling, hcard]
  have log_bound_8 : Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (3 * ∑ v, s v : ℕ) * Real.log (2 * E.H) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * (E.H : ℝ)) :=
    Real.log_nonneg (by have h : (1 : ℝ) ≤ E.H := (by exact_mod_cast one_le_h); linarith)
  have hΔ : 0 ≤ finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2)) :=
    sub_nonneg.2 (finite_strict_complete_distance.rank_monotone_in_naturals (hW.anti (by omega)))
  have filter_eval_clear_denominator : 3 * entropy_bound_m (Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) +
      2 * Fintype.card (Fin (2 * ∑ v, s v + 1 + ∑ v, s v))) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    rw [hcard, Fintype.card_fin]
    have h1 : entropy_bound_m (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ entropy_bound_m (12 * ∑ v, s v) :=
      entropy_bound_m_is_monotone (by omega)
    have h2 : entropy_bound_m (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold entropy_bound_m
      push_cast
      ring_nf
    linarith
  have H_product_rule : (finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n (2 * ∑ v, s v + 1)) Z) -
      finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) *
        Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) ≤
      12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2))) := by
    rw [log_bound_8, log_cubed_bound_5]
    have hsg : (1 : ℝ) ≤ (∑ v, s v : ℕ) := by exact_mod_cast h_iterate_bound_23
    have hl : finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (sub_infimum E s n (2 * ∑ v, s v + 1)) Z) -
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * finite_strict_complete_distance.theta_log_map (W (n + 2)) ≤
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2))) := by
      linarith
    have hc : (0 : ℝ) ≤ ((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by positivity
    calc _ ≤ ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2))) *
          (((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H)) := mul_le_mul_of_nonneg_right hl hc
      _ ≤ _ := by
        have hS : (1 : ℝ) ≤ ∑ v, (s v : ℝ) := by exact_mod_cast h_iterate_bound_23
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ)) (mul_nonneg h_log_nonneg_29 hΔ))
          (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ) - 1), mul_nonneg h_log_nonneg_29 hΔ]
  rw [h_deriv_degree_le, deg_submodule_elimination] at hrel
  have hP := H_product_rule
  have hM := filter_eval_clear_denominator
  linarith

end additive_combinatorics_sieve.adapted_step_submodule_bounds
