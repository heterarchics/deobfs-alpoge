module
public import Proofs.compose_projection_inclusion
public import Proofs.galois_field_decomposition
public import Proofs.mono_parameter_witness
public import Proofs.weight_swap_decomposition
public import Proofs.truncated_sum_lattice
public import Proofs.dist_bound_local_conditions
public import Proofs.bounded_independent_elements
public import Proofs.exponential_weight_interval
public import Proofs.galois_field_construction
public import Proofs.good_reduction_element

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace sum_elimination_family_construction

variable {w : main_construction_data_additive_combinatorics_sieve L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev ite_equiv (N : κ → ℕ) (finset_nontrivial : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => finset_nontrivial

instance sum_elim_nat_nezero_sigma_twist_sum_elim (N : κ → ℕ) [∀ α, NeZero (N α)] (finset_nontrivial : ℕ) [NeZero finset_nontrivial] : ∀ γ, NeZero (ite_equiv N finset_nontrivial γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero finset_nontrivial)

def sum_elim_family_construction {N : κ → ℕ} {finset_nontrivial : ℕ} (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (Z : product_finite_type → vec_mod_q w.D finset_nontrivial) :
    ∀ γ, product_finite_type → vec_mod_q w.D (ite_equiv N finset_nontrivial γ)
  | .inl α => AuxiliaryDataStructure α
  | .inr _ => Z

def sum_elim_product_equiv (N : κ → ℕ) (finset_nontrivial : ℕ) : ((∀ α, vec_mod_q w.D (N α)) × vec_mod_q w.D finset_nontrivial) ≃ ∀ γ, vec_mod_q w.D (ite_equiv N finset_nontrivial γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem field_family_pairing {N : κ → ℕ} [∀ α, NeZero (N α)] {finset_nontrivial : ℕ} [NeZero finset_nontrivial] {AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)}
    {Z : product_finite_type → vec_mod_q w.D finset_nontrivial} (h : uniform_random_variable fun o => ((fun α => AuxiliaryDataStructure α o), Z o)) : uniform_random_variable fun o γ => sum_elim_family_construction AuxiliaryDataStructure Z γ o := by
  have h' := independent_family_measure.indep_equiv_map h (sum_elim_product_equiv (w := w) N finset_nontrivial)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end sum_elimination_family_construction

theorem stability_under_single_index_change (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.is_admissible_packing N)
      (hN' : K.U.is_admissible_packing N'), (∀ α, K.weak_norm_condition (N α)) → (∀ α, K.weak_norm_condition (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (updated_func : ∀ α, product_finite_type → vec_mod_q w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (updated_func α) (AuxiliaryDataStructure α)) →
    ∀ (finset_nontrivial : ℕ) [NeZero finset_nontrivial] (Z : product_finite_type → vec_mod_q w.D finset_nontrivial), K.weak_norm_condition finset_nontrivial → finset_nontrivial * K.Γ ≤ 2 * N α₀ →
      uniform_random_variable (fun o => ((fun α => AuxiliaryDataStructure α o), Z o)) → uniform_random_variable (fun o α => updated_func α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      probability_x (fun o => w.twisted_module_map 1 (updated_func α₀) o ≠ w.twisted_module_map 1 (AuxiliaryDataStructure α₀) o + m * w.twisted_module_map 1 Z o) ≤ sc.τ / 4 →
      dist (w.field_map p (K.U.combine_x N' hN' updated_func)) (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := existence_of_large_enough_witness hH
  refine ⟨c₂, fun c hc cF w sc g r_val σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' AuxiliaryDataStructure updated_func h_decomposition finset_nontrivial _ Z h_intro_43 theta_nonvanishing hU hU'
    m hm h_house_bound_m hpr => ?_⟩
  let reindexed_Q : κ ⊕ Unit → ℕ := sum_elimination_family_construction.ite_equiv N finset_nontrivial
  let h_sigma_map_3 : κ ⊕ Unit → ℕ := sum_elimination_family_construction.ite_equiv N' finset_nontrivial
  let X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ) := sum_elimination_family_construction.sum_elim_family_construction AuxiliaryDataStructure Z
  let X' : ∀ γ, product_finite_type → vec_mod_q w.D (h_sigma_map_3 γ) := sum_elimination_family_construction.sum_elim_family_construction updated_func Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : uniform_random_variable fun o γ => X γ o := sum_elimination_family_construction.field_family_pairing hU
  have h_lo : uniform_random_variable fun o α => AuxiliaryDataStructure α o := independent_family_measure.indep_fst (E := fun o α => AuxiliaryDataStructure α o) (E' := Z) hU
  have h_det_unit : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.1 hX).1
  have h_comp_data : ∀ γ, uniform_random_variable (X' γ) := by
    rintro (α | _)
    · exact (indep_pi_iff.1 hU').1 α
    · exact independent_family_measure.pair_independent_snd (E := fun o α => AuxiliaryDataStructure α o) (E' := Z) hU
  have h_is_open_t : (100 : ℝ) ≤ r_val := K.h_lower_bound_25
  have analytic_approx : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have h_continuous_3 : sc.T ^ c ≤ g.β := K.beta_T_bounds.1.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_continuous_3
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.beta_pos_x).le K.beta_T_bounds.1.1.2
    positivity
  have hQ : (reindexed_Q y : ℝ) * sc.T ^ c ≤ reindexed_Q x := by
    show (finset_nontrivial : ℝ) * sc.T ^ c ≤ N α₀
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
    nlinarith [Nat.cast_nonneg (α := ℝ) finset_nontrivial, pow_nonneg (le_trans zero_le_one analytic_approx) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ r_val ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : r_val ≤ r_val ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.bounded_family_condition reindexed_Q _ := galois_element_properties.field_construction_satisfies_property K reindexed_Q (by rintro (α | _); exacts [hS α, h_intro_43])
  have hK' : K.bounded_family_condition h_sigma_map_3 _ := galois_element_properties.field_construction_satisfies_property K h_sigma_map_3 (by rintro (α | _); exacts [hS' α, h_intro_43])
  obtain ⟨lo, hi, hlo, h_bound_70, hhi, log_height_rational_bound, h_shift_result_2⟩ := field_exponential_weight_interval_bounds.exists_b_join K α₀
  obtain ⟨theta_automorphic_forms, h_weighted_bound_4⟩ := swap_decomposition_construction.swap_construction K K.c2_le_cf (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.beta_pos_x.le (one_le_pow₀ analytic_approx)) (swap_decomposition_construction.ordering_from_gap_condition h_shift_result_2)
    (swap_decomposition_construction.gap_bound_from_condition h_shift_result_2 analytic_approx hlo le_rfl (Or.inr rfl)) (swap_decomposition_construction.equality_away_from_tau h_shift_result_2)
  have h_ball_bound_2 := swap_decomposition_construction.interval_bound_from_condition h_weighted_bound_4 h_shift_result_2
  obtain ⟨C, hCf, h_finrank_bound_3, c₀, ul, unit_in_jacobson_radical_criterion, hcard, -, twisted_period_cond, hinj, hneg, h_coeff_bound_2⟩ := bounded_independent_elements_existence.existence_small_house_elements K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.beta_T_bounds _ _ _ _ _ theta_automorphic_forms {σ • m} (by simp) p lo hi hlo h_bound_70 hhi h_ball_bound_2 C
    (by rw [← hcard]; exact log_height_rational_bound) c₀ ul unit_in_jacobson_radical_criterion hcard twisted_period_cond (by rw [h_weighted_bound_4.1]; exact hinj)
    (by rw [h_weighted_bound_4.1]; exact hneg) h_coeff_bound_2
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) reindexed_Q Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', h_lambda_nonneg_2, -⟩ := K.good (κ ⊕ Unit) h_sigma_map_3 Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.def_height_bounds_and_constructions_3 X = K.U.combine_x N hN AuxiliaryDataStructure := hΛ X h_lo
  have e₁ : Λ'.def_height_bounds_and_constructions_3 X' = K.U.combine_x N' hN' updated_func := h_lambda_nonneg_2 X' hU'
  have hx := swap_decomposition_construction.swap_update_preserves_property K hK hX h_weighted_bound_4 Λ (X x) (h_det_unit x)
  rw [Function.update_eq_self] at hx
  have hx' := field_twisted_module_good_reduction.field_main K hK hX h_weighted_bound_4 hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' h_comp_data
    (by rintro (α | _) h; exacts [h_decomposition α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.theta_automorphic_forms.V none o = w.twisted_module_map 1 (AuxiliaryDataStructure α₀) o := fun o => by
    show w.twisted_module_map 1 D.theta_automorphic_forms.X o = _
    rw [h_weighted_bound_4.2.2.1]
    rfl
  have h_busemann_retraction : ∀ o, D.theta_automorphic_forms.V (some (.inr ())) o = w.twisted_module_map 1 Z o := fun o => by
    show w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr ())) o = _
    rw [h_weighted_bound_4.2.2.2.2.2.1]
    rfl
  have key := dist_bound_local_conditions.dist_bound_via_local_conditions D m (by rw [h_weighted_bound_4.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [h_weighted_bound_4.1]; exact hm) h_house_bound_m (w.twisted_module_map 1 (X x)) (w.twisted_module_map 1 (X' x)) (by exact (h_det_unit x).1.comp fun q => lift_vec_to_O (w.basis_poly_term 1) q)
    (by exact (h_comp_data x).1.comp fun q => lift_vec_to_O (w.basis_poly_term 1) q)
    (by
      have hA : ∀ o, ¬ (w.twisted_module_map 1 (X x) o ≠ D.theta_automorphic_forms.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : probability_x (fun o => w.twisted_module_map 1 (X x) o ≠ D.theta_automorphic_forms.V none o) = 0 := independent_family_measure.probability_of_false_event hA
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
