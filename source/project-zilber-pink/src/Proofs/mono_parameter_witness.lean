module
public import Proofs.height_bounds_constructions
public import Proofs.galois_approximation_props
public import Proofs.bounded_solution_family
public import Proofs.field_galois_height_bound
public import Proofs.field_sieve_invariants
public import Proofs.basis_coordinate_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace parameter_reduction_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

theorem beta_T_lower_bound (jacobian_u_bound_exp : w.full_approximation_property_field_sieve_construction c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans jacobian_u_bound_exp.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (h : c' ≤ c) (beta_in_t : 1 ≤ g.β * sc.T) :
    structured_data w sc g c' σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C :=
  { signed_divisors with
    h_galois_bound_2 := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans beta_in_t) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t h
        have h2 := (signed_divisors.h_galois_bound_2 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (algebraic_closure_Q_in_C γ)], (signed_divisors.h_galois_bound_2 γ).2⟩
    h_galois_bound_3 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.sc_T_lower_bound]) h)
        (Nat.cast_nonneg _)).trans signed_divisors.h_galois_bound_3.1, signed_divisors.h_galois_bound_3.2⟩ }

def mono_finset_transfer (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (h : c' ≤ c) (beta_in_t : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation (mono signed_divisors h beta_in_t) F) : main_construction_data_field_galois_approximation signed_divisors F :=
  { linear_recurrence_and_polynomial_bounds with }

end parameter_reduction_bounds

theorem existence_of_large_enough_witness (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp]
      [DecidableEq hp_decomp] (N : ℕ) [NeZero N] (algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (signed_divisors : structured_data w sc g c σ₀ Unit witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : transcendental_witness L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → signed_divisors.parameter_conditions lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (signed_divisors.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → signed_divisors.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p,
      D.signed_divisors = signed_divisors ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := existence_bounded_solution_family hH
  obtain ⟨c₃, hc₃⟩ := basis_coordinate_bounds.existence_of_threshold_for_approximation_bound (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g jacobian_u_bound_exp σ₀ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ algebraic_closure_Q_in_C _ signed_divisors F hF p lo hi term_sytkvn hlh hhi h_ball_bound_2 C _ _ h_ratio_in_oval c₀ ul unit_in_jacobson_radical_criterion
    hcard twisted_period_cond hinj hneg h_coeff_bound_2
  have h_c_ge_1000 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_leq_c : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_c3_le_c : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have beta_in_t : 1 ≤ g.β * sc.T := parameter_reduction_bounds.beta_T_lower_bound jacobian_u_bound_exp
  let linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation signed_divisors F := parameter_reduction_bounds.mono_finset_transfer signed_divisors h_leq_c beta_in_t
    (hc₁ w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w h_leq_c jacobian_u_bound_exp) σ₀ Unit witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C (parameter_reduction_bounds.mono signed_divisors h_leq_c beta_in_t) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', signed_divisors.τ • ul v ≠ ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (linear_recurrence_and_polynomial_bounds.h_cn_range v').2; omega)
  have h_discrepancy_bound := fun v => hc₃ c h_c3_le_c w sc g jacobian_u_bound_exp σ₀ Unit witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C signed_divisors (ul v) (h_coeff_bound_2 v)
  have add_order_eq_n_2 : ∀ v q, (w.res p).integrated linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing ((p.1.ι (signed_divisors.τ • ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    local_height_bound_field_galois_approximation linear_recurrence_and_polynomial_bounds h_c_ge_1000 jacobian_u_bound_exp p twisted_period_cond ul hinj hoff h_coeff_bound_2 h_discrepancy_bound term_sytkvn hlh hhi h_ball_bound_2 h_ratio_in_oval v q
  exact ⟨⟨signed_divisors, jacobian_u_bound_exp, h_c_ge_1000, F, linear_recurrence_and_polynomial_bounds, lo, hi, term_sytkvn, hlh, hhi, h_ball_bound_2, h_ratio_in_oval, c₀, ul, unit_in_jacobson_radical_criterion, hcard, twisted_period_cond, hinj, hoff,
    h_coeff_bound_2, add_order_eq_n_2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
