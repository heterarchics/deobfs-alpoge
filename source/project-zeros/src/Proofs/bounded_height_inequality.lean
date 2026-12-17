module
public import Proofs.valuation_survival_polynomial
public import Proofs.house_bound_infrastructure
public import Proofs.upper_triangular_power_product
public import Proofs.house_bound_entropy
public import Proofs.evaluation_subspace_coloring
public import Proofs.doubling_inequality_bound
public import Proofs.submodular_gap_bound
public import Proofs.dyadic_partition_bounds
public import Proofs.submodule_valence_bound
public import Proofs.residue_sum_negation
public import Proofs.complete_metric_smul_module

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def bounded_height_inequality (k H : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.matrix_family_structure k) (R : ℕ), E.H ≤ H → E.twisted_all_steps_in_complement (0, 1) → 1 ≤ R → (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R) →
    h.rat_integral_def (E.support_pair (0, 1)) ≤ ∑ v, h.rat_integral_def (E.z v) + C * ∑ v, norm_from_origin (E.z v) ^ 2 + C * R * Real.log (2 * R)

def bounded_height_inequality_number_field (k H lattice_reindexing_linear_maps : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.matrix_family_structure k) (s : 𝓞 L) (R : ℕ), E.H ≤ H → NumberField.house ((s : 𝓞 L) : L) ≤ lattice_reindexing_linear_maps →
    E.twisted_all_steps_in_complement (((s : 𝓞 L) : L), 1) → 1 ≤ R → (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R) →
      h.rat_integral_def (E.support_pair (((s : 𝓞 L) : L), 1)) ≤
        ∑ v, h.rat_integral_def (E.z v) + C * ∑ v, norm_from_origin (E.z v) ^ 2 + C * R * Real.log (2 * R)

theorem cyclic_permutation (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ bounded_height_inequality h k H C := by
  obtain ⟨eval_to_pair_zmod, h_c_le_t, htop⟩ := valence_upper_bound_with_constant h k H
  obtain ⟨algebraic_height_bounds_3, hCs, hsum⟩ := doubling_inequality h k H
  obtain ⟨Cb, range_bdd_above, hbase⟩ := uniform_lower_bound_exists h k H
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * algebraic_height_bounds_3 + 4 * eval_to_pair_zmod + 6 * algebraic_height_bounds_3 + Cb / Real.log 2, by positivity, fun E R hH h₀ hR hz => ?_⟩
  have hfin : ∀ v, h.finite_step_range_condition (E.z v) := E.fin
  set ν := Nat.clog 2 R with hν
  have bound_applied : R ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) R
  have h_r_prime_ge_two : 2 ^ ν ≤ 2 * R := by
    by_cases hR1 : R = 1
    · subst hR1
      simp [hν]
    · have h1 : 2 ^ ν.pred < R := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : ν ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at bound_applied
        omega
      have e : ν = ν.pred + 1 := (Nat.succ_pred_eq_of_ne_zero hpos).symm
      rw [e, pow_succ]
      omega
  have h_coord_3 : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (2 ^ ν) := fun v => (hz v).mono bound_applied
  have hzI : ∀ v, ∃ R' : ℕ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R' := fun v => ⟨R, hz v⟩
  set T : ℕ → Fin k → ℝ := fun i v => ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
    (finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (a : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (1 - (a : ℝ)))) with hT
  set f : ℕ → ℝ := fun i => subspace_measure_difference h E (apply_scalar_to_family h E.z (2 ^ i)) (2 ^ i) with hf
  have reduce_polynomial_identity_to_S : ∀ i, f i - algebraic_height_bounds_3 * (2 : ℝ) ^ i * ∑ v, T i v - algebraic_height_bounds_3 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      f (i + 1) := by
    intro i
    have key := hsum E hH h₀ E.z hfin hzI (2 ^ i) Nat.one_le_two_pow
    rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at key
    have e : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
    rw [e] at key
    exact key
  have hchain : ∀ n, f 0 - ∑ i ∈ Finset.range n,
      (algebraic_height_bounds_3 * (2 : ℝ) ^ i * ∑ v, T i v + algebraic_height_bounds_3 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [reduce_polynomial_identity_to_S n]
  have submodule_morphism_sum : -Cb ≤ f 0 := by
    have := hbase E hH h₀ E.z hfin
    simpa [hf] using this
  have equivariant_data : evaluation_subspace h (apply_scalar_to_family h E.z (2 ^ ν)) (2 ^ ν) = evaluation_subspace h E.z (2 ^ ν) := by
    unfold evaluation_subspace apply_scalar_to_family
    congr 1
    funext p
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    have hp : (p.2 : ℕ) < 2 * 2 ^ ν := p.2.isLt
    have hp' : ((p.2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ν := by exact_mod_cast hp
    have c1 : ¬ (((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ -(((2 ^ ν : ℕ) : ℝ≥0) : ℝ)) := by
      push_cast
      linarith
    have c2 : ((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ (((2 ^ ν : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ _)]
    rw [if_neg c1, if_pos c2]
  have hfν : f ν = h.normalized_degree (full_subspace h E E.z (2 ^ ν)) - h.normalized_degree (evaluation_subspace h E.z (2 ^ ν)) := by
    simp only [hf, subspace_measure_difference, full_subspace, combined_subspace]
    rw [equivariant_data]
  have h_in_ideal_prod := htop E hH h₀ (2 ^ ν) Nat.one_le_two_pow h_coord_3
  have hvb := residue_sum_negation h E.z hfin (2 ^ ν) h_coord_3
  set N : ℝ := ∑ v, norm_from_origin (E.z v) ^ 2 with hN
  have valuation_bound_submodule_2 : 0 ≤ N := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v ≤ 4 * N := by
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v
        = ∑ i ∈ Finset.range ν, ∑ v, (2 : ℝ) ^ i * T i v :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v, ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * T i v := Finset.sum_comm
      _ ≤ ∑ v, 4 * norm_from_origin (E.z v) ^ 2 :=
          Finset.sum_le_sum fun v _ => dyadic_step_function_bound h (E.z v) (hfin v) ν
      _ = 4 * N := by rw [hN, Finset.mul_sum]
  have h_size_bound_5 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_two_pow_bound_2 : ((2 : ℝ) ^ ν) ≤ 2 * R := by exact_mod_cast h_r_prime_ge_two
  have choose_r_prime : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have h_log_two_le_2 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have h_log_height_nonneg_4 : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (by linarith) (by linarith)
  have h_geom_sum : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have h_log_four : Real.log (4 * (2 : ℝ) ^ ν) ≤ 3 * Real.log (2 * R) := by
    calc Real.log (4 * (2 : ℝ) ^ ν) ≤ Real.log (4 * (2 * R)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log (2 * R) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log (2 * R) := by linarith
  have log_prod_sum_le : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      6 * ((R : ℝ) * Real.log (2 * R)) := by
    have h_last_bound_3 : 0 ≤ Real.log (4 * (2 : ℝ) ^ ν) := Real.log_nonneg (by nlinarith)
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.log_le_log (by positivity) ?_
          have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
          linarith
      _ = (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i) * Real.log (4 * (2 : ℝ) ^ ν) := by rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ ν * Real.log (4 * (2 : ℝ) ^ ν) := mul_le_mul_of_nonneg_right h_geom_sum h_last_bound_3
      _ ≤ (2 * R) * (3 * Real.log (2 * R)) := mul_le_mul h_two_pow_bound_2 h_log_four h_last_bound_3 (by linarith)
      _ = 6 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hcast : (((2 ^ ν : ℕ) : ℝ)) = (2 : ℝ) ^ ν := by push_cast; ring
  have h_top_stratum_eq : eval_to_pair_zmod * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * ((2 ^ ν : ℕ) : ℝ)) ≤ 4 * eval_to_pair_zmod * ((R : ℝ) * Real.log (2 * R)) := by
    rw [hcast]
    have hl : Real.log (2 * (2 : ℝ) ^ ν) ≤ 2 * Real.log (2 * R) := by
      calc Real.log (2 * (2 : ℝ) ^ ν) ≤ Real.log (2 * (2 * R)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (2 * R) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * R) := by linarith
    have h_last_bound_3 : 0 ≤ Real.log (2 * (2 : ℝ) ^ ν) := Real.log_nonneg (by linarith)
    calc eval_to_pair_zmod * (2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν) = eval_to_pair_zmod * ((2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν)) := by ring
      _ ≤ eval_to_pair_zmod * ((2 * R) * (2 * Real.log (2 * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_two_pow_bound_2 hl h_last_bound_3 (by linarith)) h_c_le_t
      _ = 4 * eval_to_pair_zmod * ((R : ℝ) * Real.log (2 * R)) := by ring
  have main_result_assembled_ultrametric_germ_davenport : Cb ≤ Cb / Real.log 2 * ((R : ℝ) * Real.log (2 * R)) := by
    have h1 : Real.log 2 ≤ (R : ℝ) * Real.log (2 * R) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ linear_le_tower]
    exact mul_le_mul_of_nonneg_left h1 range_bdd_above
  have hc := hchain ν
  have hsplit : ∑ i ∈ Finset.range ν,
      (algebraic_height_bounds_3 * (2 : ℝ) ^ i * ∑ v, T i v + algebraic_height_bounds_3 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) =
      algebraic_height_bounds_3 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v +
        algebraic_height_bounds_3 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hc
  have t1 := mul_le_mul_of_nonneg_left hnorm hCs
  have t2 := mul_le_mul_of_nonneg_left log_prod_sum_le hCs
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 0 ≤ (4 * eval_to_pair_zmod + 6 * algebraic_height_bounds_3 + Cb / Real.log 2) * N := by positivity
  have symplectic_action_implies_matrix_en : 0 ≤ 4 * algebraic_height_bounds_3 * ((R : ℝ) * Real.log (2 * R)) := by positivity
  rw [hfν] at hc
  rw [hvb] at hc
  nlinarith [h_in_ideal_prod, h_top_stratum_eq, main_result_assembled_ultrametric_germ_davenport, submodule_morphism_sum, hc, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en]

theorem extend_apply_on_image (k H lattice_reindexing_linear_maps : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ bounded_height_inequality_number_field h k H lattice_reindexing_linear_maps C := by
  obtain ⟨C, hC, alg_hom_result⟩ := cyclic_permutation h k (2 * H * (1 + lattice_reindexing_linear_maps))
  refine ⟨C, hC, fun E s R hH hs hoff hR hz => ?_⟩
  set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_gcd_def
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
  set hs' := NumberField.house (s : L)
  have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
  have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have h_gamma_remainder : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
  have h_h_bound : (E.H : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : hs' ≤ lattice_reindexing_linear_maps := hs
  have fourier_parity : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_p_divides : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ ((2 * H * (1 + lattice_reindexing_linear_maps) : ℕ) : ℝ) := by
    intro v i j
    have e : (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) = ((E.parameterized_level_map v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
        ((E.parameterized_level_map v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    rw [e]
    refine (NumberField.house_add_le _ _).trans ?_
    refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
    have h1 := E.bound v i 0
    have h2 := E.bound v i 1
    have g1 := h_gamma_remainder 0 j
    have g2 := h_gamma_remainder 1 j
    have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
    have composite_ceil := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
    have m1 := NumberField.house_nonneg ((E.parameterized_level_map v i 0 : 𝓞 L) : L)
    have double_poly_map := NumberField.house_nonneg ((E.parameterized_level_map v i 1 : 𝓞 L) : L)
    push_cast
    have h_alg_indep_apply : (0 : ℝ) ≤ H := by linarith
    nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 composite_ceil (by linarith),
      mul_le_mul h_h_bound (by linarith : 1 + hs' ≤ 1 + (lattice_reindexing_linear_maps : ℝ)) (by linarith) h_alg_indep_apply]
  have one_le_h : 1 ≤ 2 * H * (1 + lattice_reindexing_linear_maps) := by
    have := E.one_le
    have : 1 ≤ H := le_trans this hH
    nlinarith
  have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
  have h_y_bound_2 : E.twisted_all_steps_in_complement (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
  have key := alg_hom_result (energy_bounds_and_matrix_moves.move h E γ hγ _ one_le_h h_p_divides) R (energy_bounds_and_matrix_moves.move_sets_H E γ hγ _ one_le_h h_p_divides).le
    (energy_bounds_and_matrix_moves.renaming_fixes_sigma_algebra E γ hγ _ one_le_h h_p_divides h_y_bound_2) hR hz
  rw [energy_bounds_and_matrix_moves.move_preserves_at_column_energy_bounds_and_matrix_moves_3 E γ hγ _ one_le_h h_p_divides h_y_bound_2, hcol, energy_bounds_and_matrix_moves.move_preserves_z] at key
  exact key

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
