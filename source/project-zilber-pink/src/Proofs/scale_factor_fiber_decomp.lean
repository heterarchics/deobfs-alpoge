module
public import Proofs.extended_index_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scale_factor_lower_bound (sc : sieve_parameter_context) : 1 ≤ sc.Y := by
  obtain ⟨P, h_weighted_homog_sum⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hle := (sc.scaled_component_has P h_weighted_homog_sum).2
  have : ((P : ℕ) : ℝ) ≤ sc.Y := hle
  linarith

open Classical in
theorem nonvanishing_coefficient_eventually : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, extended_index_modulus (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_bound_114 : sc.T ^ c ≤ g.β := hH.jacobian_u_bound_exp.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans h_bound_114
  have h_t_upper_bound : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have beta_in_t : 1 < g.β * sc.T := by linarith
  have hx : 1 < cubic_parameter g sc.T := one_lt_pow₀ beta_in_t (by norm_num)
  have hP2 : 2 ≤ prime_ideal_degree p := p.1.P.2.two_le
  have hD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := w.ω.index_nonempty
    exact Fintype.card_pos
  have wronskian_vanishing_membership : ((prime_ideal_degree p : ℕ) : ℝ) ≤ sc.T := by
    have h1 := (hH.prime_count_in_range p hp).2.2.1
    have hP1 : (1 : ℝ) ≤ ((prime_ideal_degree p : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ prime_ideal_degree p := by omega
      exact_mod_cast this
    exact (le_self_pow₀ hP1 (by omega)).trans h1
  obtain ⟨h_tensor_bound, h_power_bound_9, -⟩ := power_bound_properties hP2 hx
  have h_gamma_exists : (1 : ℝ) ≤ (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) : ℝ) := by linarith
  have h_power_bound_19 : (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    have h3 : (0 : ℝ) ≤ cubic_parameter g sc.T := by linarith
    have h5 : ((prime_ideal_degree p : ℕ) : ℝ) * cubic_parameter g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 :=
      mul_le_mul (wronskian_vanishing_membership.trans h_t_upper_bound) le_rfl h3 (by linarith)
    have h4 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
    linarith
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  have hle : scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (j.1 + 1) ≤ q α := by
    have hR : ((scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) ≤
        (q α : ℝ) := by
      have e1 : ((scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) =
          (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) := by
        unfold scaled_power_cubed; push_cast; ring
      rw [e1]
      have s1 : (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) ≤
          (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) : ℝ) ^ (3 * sc.n + 4) := pow_le_pow_right₀ h_gamma_exists (by omega)
      have s2 : (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) : ℝ) ^ (3 * sc.n + 4) ≤ ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) :=
        pow_le_pow_left₀ (by linarith) h_power_bound_19 _
      have cancellation_mod_three : ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ beta_in_t.le (by nlinarith)
      have existence_bound_nat_param : (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (scale_factor_lower_bound sc))
      exact s1.trans (s2.trans (cancellation_mod_three.trans (existence_bound_nat_param.trans (hH.side α))))
    exact_mod_cast hR
  exact (truncated_sum_bound_from_weighted_sum hP2 hx sc.n (q α) (j.1 + 1) hle).2.ne'

open Classical in
theorem fiber_decomposition_existence (w : main_construction_data_additive_combinatorics_sieve L) (g : Parameters) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (transcendental_witness L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : extended_index_type_main_existence_theorem κ Ps n, NeZero (extended_index_modulus (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α)
    (h_sieve_params : proper_analytic_action_data (fun o α => (X α o, V α o))) :
    ∃ (tiling_type : Type) (_ : Fintype tiling_type) (_ : DecidableEq tiling_type) (Z : saturation_set → tiling_type)
      (doubly_stoch_matrix_field : ∀ γ : extended_index_type_main_existence_theorem κ Ps n, saturation_set → uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q γ)),
      proper_analytic_action_data (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, doubly_stoch_matrix_field (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : tiling_type → uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q (Sum.inr x)), ∀ o, doubly_stoch_matrix_field (Sum.inr x) o = f (Z o)) ∧
      proper_analytic_action_data (fun o => ((fun γ => doubly_stoch_matrix_field γ o), (fun α => V α o))) := by
  haveI kernel_nonzero : Nonempty (∀ x : Ps × κ × Fin (2 * n + 1), uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q (Sum.inr x))) :=
    ⟨fun _ _ => 0⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, hind⟩ :=
    integer_module_rank_bound (∀ x : Ps × κ × Fin (2 * n + 1), uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q (Sum.inr x))) h_sieve_params.1
  have h_lift_preserves_pair : proper_analytic_action_data (pair_height_add (fun o α => (X α o, V α o)) Z) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_sieve_params, one_point_weighted_sum_probabilistic_independence_bounds, hind.symm⟩
  let doubly_stoch_matrix_field : ∀ γ : extended_index_type_main_existence_theorem κ Ps n, saturation_set → uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q γ) := fun γ =>
    Sum.rec (motive := fun γ => saturation_set → uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q γ)) (fun α => X α)
      (fun x o => Z o x) γ
  let e : ((∀ α, uniform_ball w.D (q α) × Θ α) ×
      (∀ x : Ps × κ × Fin (2 * n + 1), uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q (Sum.inr x)))) ≃
      ((∀ γ : extended_index_type_main_existence_theorem κ Ps n, uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q γ)) × (∀ α, Θ α)) :=
    { toFun := fun r => (fun γ => Sum.rec (motive := fun γ => uniform_ball w.D (extended_index_modulus (Ps := Ps) g T n q γ))
          (fun α => (r.1 α).1) (fun x => r.2 x) γ, fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun r => rfl
      right_inv := fun r => by
        refine Prod.ext ?_ rfl
        funext γ
        rcases γ with α | x <;> rfl }
  refine ⟨_, inferInstance, inferInstance, Z, doubly_stoch_matrix_field, h_lift_preserves_pair, fun α => rfl, fun x => ⟨fun z => z x, fun o => rfl⟩, ?_⟩
  have hu := independent_family_measure.equiv_preserves_valid_config h_lift_preserves_pair e
  have h_sum_elim_eq : (fun o => ((fun γ => doubly_stoch_matrix_field γ o), (fun α => V α o))) =
      fun o => e (pair_height_add (fun o α => (X α o, V α o)) Z o) := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    rcases γ with α | x <;> rfl
  rw [h_sum_elim_eq]
  convert hu using 1

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
