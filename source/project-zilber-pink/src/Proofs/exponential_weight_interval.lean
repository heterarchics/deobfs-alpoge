module
public import Proofs.norm_coverage_condition
public import Proofs.truncated_sum_lattice
public import Proofs.exponential_weight_compatibility
public import Proofs.galois_twist_approximation
public import Proofs.frobenius_ideal_structure
public import Proofs.projection_module_properties
public import Proofs.prime_ideal_factorization_ring_int

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_exponential_weight_interval_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem seq_monotone (g : Parameters) {i j : ℕ} (h : i ≤ j) : exponential_weight_main_existence_theorem g i ≤ exponential_weight_main_existence_theorem g j := by
  unfold exponential_weight_main_existence_theorem
  apply mul_le_mul_of_nonneg_left _ g.beta_pos_x.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.h_eta_pos_3.le

theorem multiplicative_shift (g : Parameters) (i k : ℕ) : exponential_weight_main_existence_theorem g (i + k) = exponential_weight_main_existence_theorem g i * Real.exp (k * g.η) := by
  unfold exponential_weight_main_existence_theorem
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

def interval_indicator_field_exponential_weight_interval_bounds (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem interval_indicator_transform_identity (g : Parameters) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (trivial_element_of g (interval_indicator_field_exponential_weight_interval_bounds i₀ i₁)).iterative_join = g.interval_indicator_sum i₀ i₁ := by
  funext m μ
  simp only [CoefficientData.iterative_join, trivial_element_of, Parameters.interval_indicator_sum, one_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    have hsub : Finset.Ico i₀ i₁ ⊆ Finset.range g.K := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [interval_indicator_field_exponential_weight_interval_bounds, hi]
    · intro i _ hi
      simp [interval_indicator_field_exponential_weight_interval_bounds, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < interval_indicator_field_exponential_weight_interval_bounds i₀ i₁ i := by
      unfold interval_indicator_field_exponential_weight_interval_bounds
      split_ifs <;> omega
    simp [this]

theorem s_sequence_zero_at_zero (g : Parameters) : (trivial_element_of g fun _ => 0).iterative_join = 0 := by
  funext m μ
  simp [CoefficientData.iterative_join, trivial_element_of]

theorem exists_b_join (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      is_trivial_section (g := g) (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset (Sum.inl : κ → κ ⊕ Unit) σ fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have eta_le_one_2 : g.η ≤ 1 := le_trans g.eta_bound_5 (by norm_num)
  have h_hundred_le := K.h_lower_bound_17
  have hT := sc.sc_T_lower_bound
  have hP2 : (2 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := residue_field_cardinality_field_valuation_galois (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (prime_in_ker p.1.ι)
  have hfd : prime_ideal_conductor p ≤ Fintype.card w.D := by
    rw [w.card_D_eq_finrank]
    exact (absNorm_equals_prime_pow_degree p).2.2
  have hf' : 0 < prime_ideal_conductor p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (prime_ideal_degree p : ℝ) * prime_power_exponent p := by
    rw [hcard]
    unfold prime_power_exponent
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have h_q_plus_one_bound : 1 ≤ prime_power_exponent p := one_le_pow₀ (by linarith)
  have pair_second_component : prime_power_exponent p ≤ r_val :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.valuation_nonneg_pow_valuation_int_part_algebraic_laws
  have h_exp_le_bound : Real.exp (K.iA α₀ * g.η) ≤ r_val := by
    have := K.exp_bound_inequality α₀
    exact le_of_mul_le_mul_left this hβ
  have exp_eta_bound : Real.exp g.η ≤ r_val := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr eta_le_one_2
    have h2 := Real.exp_one_lt_d9
    linarith
  have h_det_norm_lower_bound : g.β * r_val * r_val ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := prime_power_exponent p with hQ
  set iU := threshold_index g a Q with hiU
  have iu_le_gk : iU ≤ g.K := K.threshold_le α₀
  have prob_indep_lo_eq : exponential_weight_main_existence_theorem g (a + 1) = exponential_weight_main_existence_theorem g a * Real.exp g.η := by
    rw [multiplicative_shift]; simp
  have weight_monotone : exponential_weight_main_existence_theorem g a ≤ exponential_weight_main_existence_theorem g (a + 1) := seq_monotone g (Nat.le_succ a)
  have h_poly_coeff_nonneg : 0 < exponential_weight_main_existence_theorem g a := by unfold exponential_weight_main_existence_theorem; positivity
  have h_lo_nonneg_2 : 0 < exponential_weight_main_existence_theorem g (a + 1) := by unfold exponential_weight_main_existence_theorem; positivity
  have htop : exponential_weight_main_existence_theorem g iU ≤ exponential_weight_main_existence_theorem g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold threshold_index; omega
    refine le_trans (seq_monotone g h1) ?_
    rw [multiplicative_shift]
    apply mul_le_mul_of_nonneg_left _ h_poly_coeff_nonneg.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg h_q_plus_one_bound) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨exponential_weight_main_existence_theorem g (a + 1), max (exponential_weight_main_existence_theorem g (a + 1)) (exponential_weight_main_existence_theorem g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold exponential_weight_main_existence_theorem
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [prob_indep_lo_eq]
      calc exponential_weight_main_existence_theorem g a * Real.exp g.η ≤ g.β * r_val * r_val := by
            apply mul_le_mul (K.exp_bound_inequality α₀) exp_eta_bound (Real.exp_pos _).le (by positivity)
        _ ≤ _ := h_det_norm_lower_bound
    · calc exponential_weight_main_existence_theorem g a * Q ≤ g.β * r_val * r_val := by
            apply mul_le_mul (K.exp_bound_inequality α₀) pair_second_component (by linarith) (by positivity)
        _ ≤ _ := h_det_norm_lower_bound
  · rw [div_le_iff₀ h_lo_nonneg_2, hq]
    have analytic_approx_3 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (prime_ideal_degree p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (prime_ideal_degree p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc exponential_weight_main_existence_theorem g a * Q ≤ exponential_weight_main_existence_theorem g (a + 1) * Q := mul_le_mul_of_nonneg_right weight_monotone (by linarith)
        _ ≤ exponential_weight_main_existence_theorem g (a + 1) * ((prime_ideal_degree p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ h_lo_nonneg_2.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then trivial_element_of g (interval_indicator_field_exponential_weight_interval_bounds (a + 1) iU) else trivial_element_of g fun _ => 0,
      fun _ => trivial_element_of g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, if_true]
        rw [Sum.inl_injective.extend_apply, interval_indicator_transform_identity g iu_le_gk]
        rfl
      · simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, h, if_false, s_sequence_zero_at_zero]
    · intro τ'
      simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, s_sequence_zero_at_zero]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [trivial_element_of]
    · intro i
      simp only [if_true, trivial_element_of]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold interval_indicator_field_exponential_weight_interval_bounds; split_ifs <;> omega
      · intro kernel_nonzero
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact kernel_nonzero (by simp [interval_indicator_field_exponential_weight_interval_bounds, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨seq_monotone g hi.1, ?_⟩
        exact le_trans (seq_monotone g hi.2) (le_trans htop (le_max_right _ _))

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_exponential_weight_interval_bounds
