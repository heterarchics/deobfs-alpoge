module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_height_bounds
public import Proofs.basis_coordinate_approximation_2
public import Proofs.galois_field_decomposition
public import Proofs.bounded_solution_family

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace monotone_parameter_transfer

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

theorem beta_T_lower_bound (beta_T_bounds : w.full_approximation_property_field_sieve_construction c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans beta_T_bounds.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) (h : c' ≤ c) (beta_in_t : 1 ≤ g.β * sc.T) :
    structured_data w sc g c' σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q :=
  { theta_automorphic_forms with
    h_galois_bound_3 := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans beta_in_t) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t h
        have h2 := (theta_automorphic_forms.h_galois_bound_3 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (reindexed_Q γ)], (theta_automorphic_forms.h_galois_bound_3 γ).2⟩
    h_galois_bound_4 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.sc_T_lower_bound]) h)
        (Nat.cast_nonneg _)).trans theta_automorphic_forms.h_galois_bound_4.1, theta_automorphic_forms.h_galois_bound_4.2⟩ }

def mono_finset_transfer (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) (h : c' ≤ c) (beta_in_t : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation (mono theta_automorphic_forms h beta_in_t) F) : main_construction_data_field_galois_approximation theta_automorphic_forms F :=
  { linear_recurrence_and_polynomial_bounds with }

end monotone_parameter_transfer

theorem main_existence_theorem_lattice_approximation_and_height_bounds (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp]
      [DecidableEq hp_decomp] (N : ℕ) [NeZero N] (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (theta_automorphic_forms : structured_data w sc g c σ₀ Unit witt_vector_root_data hp_decomp N reindexed_Q) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (cp : ext_group_action_structure w.toExt) (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → theta_automorphic_forms.parameter_conditions lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (theta_automorphic_forms.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → theta_automorphic_forms.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S,
      D.theta_automorphic_forms = theta_automorphic_forms ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := existence_bounded_solution_family hH
  obtain ⟨c₃, hc₃⟩ := basis_coordinate_bounds.existence_of_threshold_for_approximation_bound (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g beta_T_bounds σ₀ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ reindexed_Q _ theta_automorphic_forms F hF cp p S lo hi term_rcuemq hlh hhi h_ball_bound_2 C _ _ h_ratio_in_oval c₀ ul
    unit_in_jacobson_radical_criterion hcard twisted_period_cond hinj hneg h_coeff_bound_2
  have h_c_ge_1000 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_leq_c : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_c3_le_c : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have beta_in_t : 1 ≤ g.β * sc.T := monotone_parameter_transfer.beta_T_lower_bound beta_T_bounds
  let linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation theta_automorphic_forms F := monotone_parameter_transfer.mono_finset_transfer theta_automorphic_forms h_leq_c beta_in_t
    (hc₁ w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w h_leq_c beta_T_bounds) σ₀ Unit witt_vector_root_data hp_decomp N reindexed_Q (monotone_parameter_transfer.mono theta_automorphic_forms h_leq_c beta_in_t) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', theta_automorphic_forms.τ • ul v ≠ ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (linear_recurrence_and_polynomial_bounds.h_cn_range v').2; omega)
  have h_discrepancy_bound := fun v => hc₃ c h_c3_le_c w sc g beta_T_bounds σ₀ Unit witt_vector_root_data hp_decomp N reindexed_Q theta_automorphic_forms (ul v) (h_coeff_bound_2 v)
  have add_order_eq_n : ∀ v q, S.res.integrated linear_recurrence_and_polynomial_bounds.D.mk_step_function_data ((p.1.ι (theta_automorphic_forms.τ • ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    single_element_height_bound_lattice_approximation_and_height_bounds linear_recurrence_and_polynomial_bounds h_c_ge_1000 beta_T_bounds S twisted_period_cond ul hinj hoff h_coeff_bound_2 h_discrepancy_bound term_rcuemq hlh hhi h_ball_bound_2 h_ratio_in_oval v q
  exact ⟨⟨theta_automorphic_forms, beta_T_bounds, h_c_ge_1000, F, linear_recurrence_and_polynomial_bounds, lo, hi, term_rcuemq, hlh, hhi, h_ball_bound_2, h_ratio_in_oval, c₀, ul, unit_in_jacobson_radical_criterion, hcard, twisted_period_cond, hinj, hoff,
    h_coeff_bound_2, add_order_eq_n⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end spectral_character_approximation.lattice_approximation_and_height_bounds
