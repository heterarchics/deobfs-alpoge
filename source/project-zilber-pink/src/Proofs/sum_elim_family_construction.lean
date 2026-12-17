module
public import Proofs.compose_projection_inclusion
public import Proofs.galois_field_decomposition
public import Proofs.mono_parameter_witness
public import Proofs.swap_weight_decomposition
public import Proofs.truncated_sum_lattice
public import Proofs.reduction_distance_bound
public import Proofs.bounded_independent_elements
public import Proofs.exponential_weight_interval
public import Proofs.galois_field_property
public import Proofs.good_reduction_twisted_module

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace equivalence_transform_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev ite_equiv (N : κ → ℕ) (nondegenerate_shift : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => nondegenerate_shift

instance sum_elim_nezero_instance_sum_elimination_family_construction (N : κ → ℕ) [∀ α, NeZero (N α)] (nondegenerate_shift : ℕ) [NeZero nondegenerate_shift] : ∀ γ, NeZero (ite_equiv N nondegenerate_shift γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero nondegenerate_shift)

def lift_ambient_reindex {N : κ → ℕ} {nondegenerate_shift : ℕ} (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball w.D (N α)) (Z : saturation_set → uniform_ball w.D nondegenerate_shift) :
    ∀ γ, saturation_set → uniform_ball w.D (ite_equiv N nondegenerate_shift γ)
  | .inl α => AuxiliaryDataStructure α
  | .inr _ => Z

def sum_elim_product_equiv (N : κ → ℕ) (nondegenerate_shift : ℕ) : ((∀ α, uniform_ball w.D (N α)) × uniform_ball w.D nondegenerate_shift) ≃ ∀ γ, uniform_ball w.D (ite_equiv N nondegenerate_shift γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem field_family_pairing {N : κ → ℕ} [∀ α, NeZero (N α)] {nondegenerate_shift : ℕ} [NeZero nondegenerate_shift] {AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball w.D (N α)}
    {Z : saturation_set → uniform_ball w.D nondegenerate_shift} (h : proper_analytic_action_data fun o => ((fun α => AuxiliaryDataStructure α o), Z o)) : proper_analytic_action_data fun o γ => lift_ambient_reindex AuxiliaryDataStructure Z γ o := by
  have h' := independent_family_measure.equiv_preserves_valid_config h (sum_elim_product_equiv (w := w) N nondegenerate_shift)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end equivalence_transform_data

theorem stability_under_single_index_change (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.good_sequence_properties N)
      (hN' : K.U.good_sequence_properties N'), (∀ α, K.weak_norm_condition (N α)) → (∀ α, K.weak_norm_condition (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball w.D (N α)) (updated_func : ∀ α, saturation_set → uniform_ball w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (updated_func α) (AuxiliaryDataStructure α)) →
    ∀ (nondegenerate_shift : ℕ) [NeZero nondegenerate_shift] (Z : saturation_set → uniform_ball w.D nondegenerate_shift), K.weak_norm_condition nondegenerate_shift → nondegenerate_shift * K.Γ ≤ 2 * N α₀ →
      proper_analytic_action_data (fun o => ((fun α => AuxiliaryDataStructure α o), Z o)) → proper_analytic_action_data (fun o α => updated_func α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      probability_x (fun o => w.twisted_module_map 1 (updated_func α₀) o ≠ w.twisted_module_map 1 (AuxiliaryDataStructure α₀) o + m * w.twisted_module_map 1 Z o) ≤ sc.τ / 4 →
      dist (w.field_map p (K.U.combine_2 N' hN' updated_func)) (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := existence_of_large_enough_witness hH
  refine ⟨c₂, fun c hc cF w sc g r_val σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' AuxiliaryDataStructure updated_func h_decomposition_2 nondegenerate_shift _ Z h_intro_97 theta_nonvanishing hU hU'
    m hm h_house_bound_m hpr => ?_⟩
  let algebraic_closure_Q_in_C : κ ⊕ Unit → ℕ := equivalence_transform_data.ite_equiv N nondegenerate_shift
  let h_sigma_map_2 : κ ⊕ Unit → ℕ := equivalence_transform_data.ite_equiv N' nondegenerate_shift
  let X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ) := equivalence_transform_data.lift_ambient_reindex AuxiliaryDataStructure Z
  let X' : ∀ γ, saturation_set → uniform_ball w.D (h_sigma_map_2 γ) := equivalence_transform_data.lift_ambient_reindex updated_func Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : proper_analytic_action_data fun o γ => X γ o := equivalence_transform_data.field_family_pairing hU
  have h_lo : proper_analytic_action_data fun o α => AuxiliaryDataStructure α o := independent_family_measure.joint_valid_implies_component_valid (E := fun o α => AuxiliaryDataStructure α o) (E' := Z) hU
  have h_det_unit : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.1 hX).1
  have h_comp_data : ∀ γ, proper_analytic_action_data (X' γ) := by
    rintro (α | _)
    · exact (indep_pi_iff.1 hU').1 α
    · exact independent_family_measure.pairwise_indep_proj_right (E := fun o α => AuxiliaryDataStructure α o) (E' := Z) hU
  have h_is_open_t : (100 : ℝ) ≤ r_val := K.h_lower_bound_17
  have analytic_approx_3 : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have h_continuous_4 : sc.T ^ c ≤ g.β := K.jacobian_u_bound_exp.1.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_continuous_4
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.beta_pos_x).le K.jacobian_u_bound_exp.1.1.2
    positivity
  have hQ : (algebraic_closure_Q_in_C y : ℝ) * sc.T ^ c ≤ algebraic_closure_Q_in_C x := by
    show (nondegenerate_shift : ℝ) * sc.T ^ c ≤ N α₀
    have h3 : (100 : ℝ) ^ 3 ≤ r_val ^ 3 := pow_le_pow_left₀ (by norm_num) h_is_open_t 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ one_le_exp_beta
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * r_val ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * r_val) ^ 3 = g.β * (g.β ^ 2 * r_val ^ 3) := by ring
      have := K.cubic_bound_8
      rw [e] at this
      nlinarith [g.beta_pos_x]
    have h := (Nat.cast_le (α := ℝ)).2 theta_nonvanishing
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) nondegenerate_shift, pow_nonneg (le_trans zero_le_one analytic_approx_3) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ r_val ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : r_val ≤ r_val ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.bounded_family_condition algebraic_closure_Q_in_C _ := galois_element_properties.field_construction_satisfies_property K algebraic_closure_Q_in_C (by rintro (α | _); exacts [hS α, h_intro_97])
  have hK' : K.bounded_family_condition h_sigma_map_2 _ := galois_element_properties.field_construction_satisfies_property K h_sigma_map_2 (by rintro (α | _); exacts [hS' α, h_intro_97])
  obtain ⟨lo, hi, hlo, h_bound_66, hhi, log_height_rational_bound, h_shift_result_2⟩ := field_exponential_weight_interval_bounds.exists_b_join K α₀
  obtain ⟨signed_divisors, h_weighted_bound_5⟩ := swap_decomposition_construction.swap_construction K K.c2_le_cf (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.beta_pos_x.le (one_le_pow₀ analytic_approx_3)) (swap_decomposition_construction.ordering_from_gap_condition h_shift_result_2)
    (swap_decomposition_construction.gap_bound_from_condition h_shift_result_2 analytic_approx_3 hlo le_rfl (Or.inr rfl)) (swap_decomposition_construction.equality_away_from_tau h_shift_result_2)
  have h_ball_bound_2 := swap_decomposition_construction.interval_bound_from_condition h_weighted_bound_5 h_shift_result_2
  obtain ⟨C, hCf, h_finrank_bound_5, c₀, ul, unit_in_jacobson_radical_criterion, hcard, -, twisted_period_cond, hinj, hneg, h_coeff_bound_2⟩ := bounded_independent_elements_existence.existence_small_house_elements K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.jacobian_u_bound_exp _ _ _ _ _ signed_divisors {σ • m} (by simp) p lo hi hlo h_bound_66 hhi h_ball_bound_2 C
    (by rw [← hcard]; exact log_height_rational_bound) c₀ ul unit_in_jacobson_radical_criterion hcard twisted_period_cond (by rw [h_weighted_bound_5.1]; exact hinj)
    (by rw [h_weighted_bound_5.1]; exact hneg) h_coeff_bound_2
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) algebraic_closure_Q_in_C Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', h_lambda_nonneg_3, -⟩ := K.good (κ ⊕ Unit) h_sigma_map_2 Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.scaled_y0 X = K.U.combine_2 N hN AuxiliaryDataStructure := hΛ X h_lo
  have e₁ : Λ'.scaled_y0 X' = K.U.combine_2 N' hN' updated_func := h_lambda_nonneg_3 X' hU'
  have hx := swap_decomposition_construction.swap_update_preserves_property K hK hX h_weighted_bound_5 Λ (X x) (h_det_unit x)
  rw [Function.update_eq_self] at hx
  have hx' := field_twisted_module_good_reduction.field_main K hK hX h_weighted_bound_5 hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' h_comp_data
    (by rintro (α | _) h; exacts [h_decomposition_2 α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.signed_divisors.V none o = w.twisted_module_map 1 (AuxiliaryDataStructure α₀) o := fun o => by
    show w.twisted_module_map 1 D.signed_divisors.X o = _
    rw [h_weighted_bound_5.2.2.1]
    rfl
  have h_busemann_retraction : ∀ o, D.signed_divisors.V (some (.inr ())) o = w.twisted_module_map 1 Z o := fun o => by
    show w.twisted_module_map 1 (D.signed_divisors.U (.inr ())) o = _
    rw [h_weighted_bound_5.2.2.2.2.2.1]
    rfl
  have key := dist_bound_local_conditions.dist_bound_via_local_conditions D m (by rw [h_weighted_bound_5.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [h_weighted_bound_5.1]; exact hm) h_house_bound_m (w.twisted_module_map 1 (X x)) (w.twisted_module_map 1 (X' x)) (by exact (h_det_unit x).1.comp fun q => inv_apply_2 (w.ext_galois_basis 1) q)
    (by exact (h_comp_data x).1.comp fun q => inv_apply_2 (w.ext_galois_basis 1) q)
    (by
      have hA : ∀ o, ¬ (w.twisted_module_map 1 (X x) o ≠ D.signed_divisors.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : probability_x (fun o => w.twisted_module_map 1 (X x) o ≠ D.signed_divisors.V none o) = 0 := independent_family_measure.probability_of_false_event hA
      rw [h0]
      exact hτ)
    (by
      refine le_trans (le_of_eq ?_) hpr
      congr 1
      funext o
      rw [hVn, h_busemann_retraction]
      rfl)
    _ _ hx hx'
  rw [e₀, e₁] at key
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
