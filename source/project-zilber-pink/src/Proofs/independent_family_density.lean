module
public import Proofs.field_structure_predicates
public import Proofs.field_sieve_construction
public import Proofs.galois_valuation_product
public import Proofs.basis_unit_mod_powers
public import Proofs.galois_twisted_basis_map
public import Proofs.finset_sum_binary_operation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_density_two_bounds {d : ℕ} {P n c cF : ℕ} {Y β T τ r_val Q : ℝ} (hP2 : 2 ≤ P) (h_diag : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (h_hundred_le : 100 ≤ r_val) (hT : T = r_val ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (nonvanishing_log_representation : (d : ℝ) * Real.log Q ≤ r_val) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have h_sc_lower_bound : 100 * r_val ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ r_val := by linarith
    have : r_val ^ 2 ≤ r_val ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have analytic_approx_3 : (1 : ℝ) ≤ T := by nlinarith
  have h_bound_114 : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ analytic_approx_3 hc
    simpa using this.trans hβ
  have beta_ne_zero : 0 < β := by linarith
  have beta_in_t : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le beta_in_t (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h_succ_smul : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have h_strict_witness : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 h_diag n
  have h_q_plus_one_bound : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul h_strict_witness hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have pair_second_component : β * T ≤ Q := by nlinarith
  have q_pos_2 : 0 < Q := by linarith
  have h_log_eq : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le q_pos_2]
    have := Real.exp_one_lt_d9
    nlinarith
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ r_val := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ q_pos_2]
  have h_tau_fixed_2 : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ beta_ne_zero.le
    rwa [inv_mul_cancel₀ beta_ne_zero.ne'] at this
  have g_nonzero_tau : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have commuting_prod_ne_zero : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ r_val * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd commuting_prod_ne_zero
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) commuting_prod_ne_zero
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) commuting_prod_ne_zero) h_tau_fixed_2
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left h_q_plus_one_bound (by linarith)

theorem existence_of_independent_family_galois_orthogonality_approximation : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
      (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.multiplicative_submultiplicative := K.jacobian_u_bound_exp.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨log_height_nonneg_2, quadratic_form_real_part_nonnegativity, term_speccz, norm_eq_self_2, -⟩ := K.h_params_match
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / algebraic_closure_Q_in_C γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ algebraic_closure_Q_in_C γ := by
    intro γ
    obtain ⟨-, hS, nonvanishing_log_representation⟩ := hG.bounded_family_cond.2 γ
    rw [quadratic_form_real_part_nonnegativity, term_speccz, norm_eq_self_2] at hS
    have sieve_card_bound := field_density_two_bounds (d := Fintype.card w.D) (P := (P : ℕ)) (n := sc.n) (c := c) (cF := cF)
      (Y := sc.Y) (β := g.β) (T := sc.T) (τ := sc.τ) (r_val := r_val) (Q := (algebraic_closure_Q_in_C γ : ℝ)) P.prop.two_le
      (sc.scaled_component_has P hP).2 hc (hc.trans hcF) K.h_lower_bound_17 K.T_eq K.jacobian_u_bound_exp.1.2.2.2.1 K.jacobian_u_bound_exp.1.1.2 hS nonvanishing_log_representation
    refine ⟨by push_cast; exact sieve_card_bound.1, ?_⟩
    exact_mod_cast sieve_card_bound.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have h_ratio_le : Indep (fun o γ => X γ o) (fun o α => W α o) := sc_butterfly_convolution.joint_valid_implies_independent hG.proper_analytic_action_13
  have h_covering_prop : Loc (fun o α => W α o) := hG.proper_analytic_action_13.1.comp Prod.snd
  obtain ⟨F, shifted_polynomial_power, affine_theta_formula, h_ae_linear, hpr⟩ := multi_basis_approximation_mod_m (σ := ν) (m := m) (fun _ => w.ext_galois_basis 1)
    (q := algebraic_closure_Q_in_C) (X := X) hG.h_proper_analytic_7 h_covering_prop h_ratio_le (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → uniform_ball w.D m × (w.D → Fin (algebraic_closure_Q_in_C γ / m))) ≃
      (ν → uniform_ball w.D m) × ((γ : ν) → (w.D → Fin (algebraic_closure_Q_in_C γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have zmod_two_2 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config affine_theta_formula e2
  have hF : proper_analytic_action_data fun o (u : ν) => F u o :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.joint_valid_implies_component_valid (E' := fun o (u : ν) => shifted_polynomial_power u o) zmod_two_2
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (basis_evaluation_map (w.ext_galois_basis 1) poly_ring) := w.bijectivity_of_composed_map hSp sc.n
  refine ⟨fun i o => basis_evaluation_map (w.ext_galois_basis 1) poly_ring (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert bijective_basis_map_preserves_surjectivity (w.ext_galois_basis 1) poly_ring hbij hF
  · have hrd : ∀ a, w.gamma_existence_2 P sc.n a = w.ring_hom_map P hSp sc.n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.gamma_existence_2, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.gamma_existence_2 P sc.n (τ' • a) = poly_ring τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, inv_apply_2 (w.ext_galois_basis 1) (X α o) =
        inv_apply_2 (w.ext_galois_basis 1) (F α o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power α o j : ℕ) : ℤ) • w.ext_galois_basis 1 j →
        basis_evaluation_map (w.ext_galois_basis 1) poly_ring (F α o) τ' = w.gamma_existence_2 P sc.n (τ' • w.twisted_module_map 1 (X α) o) := by
      intro o ho
      rw [hg, main_construction_data_additive_combinatorics_sieve.twisted_module_map, ho, map_add, map_zsmul, ring_hom_map_basis_expansion]
      simp only [basis_evaluation_map, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc probability_x (fun o => basis_evaluation_map (w.ext_galois_basis 1) poly_ring (F α o) τ' ≠ w.gamma_existence_2 P sc.n (τ' • w.twisted_module_map 1 (X α) o))
        ≤ probability_x (fun o => inv_apply_2 (w.ext_galois_basis 1) (X α o) ≠
            inv_apply_2 (w.ext_galois_basis 1) (F α o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power α o j : ℕ) : ℤ) • w.ext_galois_basis 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / algebraic_closure_Q_in_C α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono h_ae_linear (fun o o' h => ?_) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
