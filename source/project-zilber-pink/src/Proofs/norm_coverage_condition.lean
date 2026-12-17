module
public import Proofs.extended_index_valuation
public import Proofs.truncated_sum_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def prime_power_exponent (p : transcendental_witness L) : ℝ := (prime_ideal_degree p : ℝ) ^ (prime_ideal_conductor p - 1)

structure field_data_structure_main_existence_theorem (w : main_construction_data_additive_combinatorics_sieve L) (c₂ cF : ℕ) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  jacobian_u_bound_exp : w.full_approximation_property_field_sieve_construction c₂ sc g
  c2_le_cf : c₂ ≤ cF
  T_eq : sc.T = r_val ^ 30
  h_lower_bound_17 : 100 ≤ r_val
  eta : r_val⁻¹ ≤ g.η
  bound_le_S : w.supported_by_K_only ^ 10 ≤ r_val
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ prime_ideal_degree p
  supported_by_k_degree : w.supported_by_K_only < (prime_ideal_degree p : ℝ)
  valuation_nonneg_pow_valuation_int_part_algebraic_laws : (prime_ideal_degree p : ℝ) ^ Fintype.card w.D ≤ r_val
  card : (Fintype.card κ : ℝ) ≤ r_val
  log_y_bound : sc.n * Real.log sc.Y ≤ r_val
  iA : κ → ℕ
  threshold_le : ∀ α, threshold_index g (iA α) (prime_power_exponent p) ≤ g.K
  exp_bound_inequality : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * r_val
  scale_params_3 : sieve_parameter_context
  h_params_match : scale_params_3.ω = sc.ω ∧ scale_params_3.n = sc.n ∧ scale_params_3.Y = sc.Y ∧ scale_params_3.T = sc.T ∧ scale_params_3.τ = sc.τ
  U : w.uniform_bound_data scale_params_3 σ κ (fun α => auxiliary_nonneg_function g (iA α) (prime_power_exponent p)) g.β cF
  good : U.good_function_structure_probabilistic_independence_bounds sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  h_gamma_pow : ∃ k : ℕ, Γ = prime_ideal_degree p ^ k
  cubic_bound_8 : (g.β * r_val) ^ 3 ≤ (Γ : ℝ)
  gamma_bound : (Γ : ℝ) ≤ (g.β * r_val) ^ 4

variable {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

def field_data_structure_main_existence_theorem.good_norm_condition (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.scale_params_3.Y ^ K.scale_params_3.n * (g.β * K.scale_params_3.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ r_val

def field_data_structure_main_existence_theorem.weak_norm_condition (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.scale_params_3.Y ^ K.scale_params_3.n * (g.β * K.scale_params_3.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ r_val

theorem field_data_structure_main_existence_theorem.good_implies_weak_norm (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {N : ℕ} (h : K.good_norm_condition N) : K.weak_norm_condition N := by
  obtain ⟨valuation_bound_submodule_2, hdvd, diag_conjugator_low_eigenvalue, nonvanishing_log_representation⟩ := h
  refine ⟨valuation_bound_submodule_2, ?_, nonvanishing_log_representation⟩
  have h_conj_product : K.Γ ≠ 0 := by
    rintro hΓ
    rw [hΓ] at hdvd
    exact valuation_bound_submodule_2 (by simpa using hdvd)
  have h_gamma_exists : (1 : ℝ) ≤ (K.Γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_conj_product
  have h_power_bound_19 : (1 : ℝ) ≤ (K.Γ : ℝ) ^ 4 := one_le_pow₀ h_gamma_exists
  have h_n_inl : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt (K.scale_params_3.Y ^ K.scale_params_3.n * (g.β * K.scale_params_3.T) ^ (cF : ℝ)) 0 with h0 | h0
  · exact h0.trans h_n_inl
  · exact (le_mul_of_one_le_right h0.le h_power_bound_19).trans diag_conjugator_low_eigenvalue

theorem field_data_structure_main_existence_theorem.weak_norm_gives_coverage (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {N : κ → ℕ} (h : ∀ α, K.weak_norm_condition (N α)) :
    K.U.good_sequence_properties N := by
  intro α
  obtain ⟨valuation_bound_submodule_2, diag_conjugator_low_eigenvalue, nonvanishing_log_representation⟩ := h α
  refine ⟨valuation_bound_submodule_2, diag_conjugator_low_eigenvalue, ?_⟩
  have h1 : (1 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_17]
  have t_pow_bound_2 : r_val ≤ r_val ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.h_params_match.2.2.2.1, K.T_eq]
  linarith

def field_data_structure_main_existence_theorem.bounded_family_condition (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {ν : Type} (algebraic_closure_Q_in_C : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, decreasing_truncated_sequence_prop sc.n (a i) ∧ g.consistent_weighting (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.weak_norm_condition (algebraic_closure_Q_in_C γ)

theorem field_data_structure_main_existence_theorem.good_norm_gives_coverage (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) {N : κ → ℕ} (h : ∀ α, K.good_norm_condition (N α)) :
    K.U.good_sequence_properties N :=
  K.weak_norm_gives_coverage fun α => K.good_implies_weak_norm (h α)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
