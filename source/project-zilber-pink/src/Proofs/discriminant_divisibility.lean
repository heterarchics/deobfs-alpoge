module
public import Proofs.asymptotic_bound_inequality
public import Proofs.field_construction_data
public import Proofs.tiling_cardinality_bounds
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props
public import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem context_discriminant_divisibility {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA commuting_subalgebra_def : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, saturation_set → uniform_ball w.D (q α)}
    {V : ∀ α, saturation_set → Θ α} {Ps : Finset (transcendental_witness L)} (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps) (p : transcendental_witness L)
    (hp : p ∈ Ps) : prime_ideal_degree p ∣ (U.ctx p hp).Γ := by
  set K := U.ctx p hp
  obtain ⟨k, hk⟩ := K.h_gamma_pow
  have hT : (100 : ℝ) ≤ sc.T := K.h_lower_bound_17
  have hT₂ : (1 : ℝ) ≤ U.sc₂.T := by
    rw [K.T_eq]; exact one_le_pow₀ (by linarith)
  have hβ₁ : g.β⁻¹ ≤ 1 := by
    have h1 := U.inner.2.2.1.2.1
    have h2 := U.inner.2.2.1.2.2
    have h3 : (U.sc₂.T ^ (4 * c₂ + 44))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₂)
    linarith
  have hβ : 1 ≤ g.β := by
    have := g.beta_pos_x
    rwa [inv_le_one₀ this] at hβ₁
  have independent_on_Z : (g.β * sc.T) ^ 3 ≤ (K.Γ : ℝ) := K.cubic_bound_8
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    rw [hk, h0, pow_zero] at independent_on_Z
    have : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
    have : (1 : ℝ) < (g.β * sc.T) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    push_cast at independent_on_Z
    linarith
  · rw [hk]; exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 h0)

open Classical in
theorem existence_large_threshold_bound (hH : uniform_nonempty_property L) : ∃ threshold_nat : ℕ, 10 ≤ threshold_nat ∧ ∀ c₂ : ℕ, threshold_nat ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s → σ = 1 →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, letI := U.lv.h_lv_instance; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      fin_sum_inclusion (w.field_map p (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field)) (res_weighted_sum w p U.lv.doubly_stoch_matrix_field Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨g_prime_witness, -, hg⟩ := lift_concat (L := L) hH
  refine ⟨max 10 g_prime_witness, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have eval_sum_result : 10 ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have alg_elem_in_bot_over_alg_closed : g_prime_witness ≤ c₂ := le_trans (le_max_right _ _) hc₂
  obtain ⟨c₁, h₁⟩ := main_inequality_from_hypothesis (L := L) c₂ cF eval_sum_result
  obtain ⟨c₃, h₃⟩ := card_bound_by_t_pow_four (L := L) c₂ cF eval_sum_result
  obtain ⟨c₄, h₄⟩ := instance_construction_for_bound (L := L) c₂ cF eval_sum_result
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.h_lv_instance
  intro p hp t ht
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_c_sq_bound : c₄ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set K := U.ctx p hp with hK
  have weighted_monomial_function := U.bounded_family_cond p hp
  have hpos : K.U.good_sequence_properties fun α => extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inl α) :=
    K.weak_norm_gives_coverage fun α => weighted_monomial_function.2 (Sum.inl α)
  have h_det_unit : proper_analytic_action_data (fun o γ => U.lv.doubly_stoch_matrix_field γ o) := (indep_pair_iff_probabilistic_independence_bounds_3.1 U.lv.proper_action_data_2).1
  haveI : NeZero K.Γ := ⟨by
    obtain ⟨k, hk⟩ := K.h_gamma_pow
    rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := integer_module_rank_bound (κ → uniform_ball w.D K.Γ) h_det_unit.1
  have hW : proper_analytic_action_data (fun o => ((fun γ => U.lv.doubly_stoch_matrix_field γ o), (fun α => E o α))) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_det_unit, hE, hI.symm⟩
  have hdvd : prime_ideal_degree p ∣ K.Γ := context_discriminant_divisibility U p hp
  have hom : ∀ α, (Fintype.card w.D : ℝ) * K.Γ ≤ U.sc₂.τ * extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inl α) / 4 :=
    fun α => (h₁ c hc1 w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hC U p hp α).2
  have hcard := h₃ c hc3 w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hC U
  have h_red := h₄ c h_c_sq_bound w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hC U
  have key := hg c₂ alg_elem_in_bot_over_alg_closed cF hcF w U.sc₂ (increase_K_by_log_T g sc.T) sc.T σ p κ K (extended_index_type_main_existence_theorem κ Ps sc.n)
    (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S) _ U.lv.Λ le_rfl weighted_monomial_function hcard U.lv.doubly_stoch_matrix_field h_det_unit h_red
    Sum.inl Sum.inl_injective hpos K.Γ (fun α o => E o α) hW hdvd hom 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)
  simpa using key

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
