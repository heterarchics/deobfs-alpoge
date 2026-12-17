module

public import Proofs.cone_construction_error_bound
public import Proofs.fiber_count_measure_bounds
public import Proofs.backward_recurrence
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem entropy_triple_existence_with_independence {τ : ℝ} {M : ℕ} [NeZero M] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : saturation_set → ZMod M)
    (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp) (h_norm_le_t : proper_analytic_action_data fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (hV : V none = inv_apply_2 X)
    (v_bound : ∀ a, Loc (V (some (.inl a))) ∧ measurable_wrt (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ measurable_wrt (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (hE : valid_modular_assignment τ E V) (v' : ℤ)
    (h_discrepancy_bound : probability_x (fun ω => inv_apply_2 (coprimality_of_Z_up X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      inv_apply_2 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : saturation_set → σ₀ → ZMod (p ^ n)) (R₁ : saturation_set → σ₁ → ZMod (p ^ n)) (R₂ : saturation_set → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (Z₀ : saturation_set → witt_vector_root_data) (Z₁ : saturation_set → hp_decomp) (Z₂ : saturation_set → ZMod M),
      proper_analytic_action_data (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      proper_analytic_action_data (fun ω α => E'' α ω) ∧
      proper_analytic_action_data (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω ≠
        update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      measurable_wrt (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (pair_height_add T₁ R₁) ∧
      measurable_wrt (pair_height_add T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      measurable_wrt (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (coprimality_of_Z_up X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      measurable_wrt (fun ω => (coprimality_of_Z_up X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have h_sum_elim_eq : ∀ {Γ : Type} {Z : saturation_set → Γ} {V' : saturation_set → ℤ}, measurable_wrt V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => h_sum_elim_eq (v_bound a).2
  choose g₁ hg₁ using fun b' => h_sum_elim_eq (hV₁ b').2
  have g_nonzero_tau : 0 ≤ τ := le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 _) (hE.2 none)
  have neg_low_s : ∀ B C : saturation_set → Prop, probability_x (fun ω => B ω ∨ C ω) ≤ probability_x B + probability_x C :=
    fun B C => entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union fun ω hB hC h => h.elim hB hC
  have product_map_prop : ∀ {A B C D : Type} {Z₁ : saturation_set → A} {Z₂ : saturation_set → B} {Y₁ : saturation_set → C} {Y₂ : saturation_set → D},
      measurable_wrt Z₁ Y₁ → measurable_wrt Z₂ Y₂ → measurable_wrt (pair_height_add Z₁ Z₂) (pair_height_add Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have h_triple_product : ∀ {A B C : Type} {Z₁ : saturation_set → A} {Z₂ : saturation_set → B} {Z₃ : saturation_set → C},
      measurable_wrt Z₁ Z₂ → measurable_wrt Z₂ Z₃ → measurable_wrt Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set is_bounded_element_bounded_integer_matrix_constructions := coprimality_of_Z_up X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have h_field_ext_data : ∀ ω, is_bounded_element_bounded_integer_matrix_constructions ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, coprimality_of_Z_up, hg₁ j ω]
  have h_det_is_unit_3 : proper_analytic_action_data fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω) := by
    let teichmuller_lift_one_teichmuller_lift_aggregation : ZMod M × witt_vector_root_data × hp_decomp ≃ ZMod M × witt_vector_root_data × hp_decomp :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) = fun ω => teichmuller_lift_one_teichmuller_lift_aggregation (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [teichmuller_lift_one_teichmuller_lift_aggregation, h_field_ext_data ω]
    rw [e]
    exact equiv_preserves_valid_config h_norm_le_t teichmuller_lift_one_teichmuller_lift_aggregation
  have h_local_analytic_frac : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.pair_height_add hE.1.1 h_norm_le_t.1
  obtain ⟨R, h_galois_scaling, h_ev_eq_2⟩ :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.integer_module_rank_bound (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) h_local_analytic_frac
  have map_eq_target : measurable_wrt (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [h_field_ext_data, hX, h0, h1]
  have h_evals_vanish : Indep (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) R := Indep.mono h_ev_eq_2.symm map_eq_target (Z_independent_of_itself R)
  have hU : proper_analytic_action_data (pair_height_add (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) R) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_det_is_unit_3, h_galois_scaling, h_evals_vanish⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : saturation_set → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : saturation_set → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : saturation_set → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : proper_analytic_action_data (pair_height_add (pair_height_add is_bounded_element_bounded_integer_matrix_constructions R₂) (pair_height_add (pair_height_add T₀ R₀) (pair_height_add T₁ R₁))) := by
    let eisenstein_e2 : (ZMod M × witt_vector_root_data × hp_decomp) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (witt_vector_root_data × (σ₀ → ZMod (p ^ n))) × (hp_decomp × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact equiv_preserves_valid_config hU eisenstein_e2
  obtain ⟨hP₂, h_prob_indep_12, hi₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prob_indep_12
  obtain ⟨proper_analytic_action_3, h_prob_indep_2, h_independence_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP₂
  obtain ⟨term_chcgzn, h_indep_pair_20, hi₀'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP₀
  obtain ⟨w_hu1_result, h_indep_action_data, h_a_ne_zero_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP₁
  obtain ⟨E₀, h_disjoint_surj_3⟩ : ∃ E₀ : saturation_set → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, h_approx_condition⟩ : ∃ E₁ : saturation_set → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨formal_etale_algebraic_uniqueness, h_etale_field⟩ : ∃ formal_etale_algebraic_uniqueness : saturation_set → ZMod (p ^ n),
      formal_etale_algebraic_uniqueness = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨infinite_place_coefficient_data, h_second_component_11⟩ : ∃ infinite_place_coefficient_data : witt_vector_root_data → σ₀ → ZMod (p ^ n), infinite_place_coefficient_data = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : hp_decomp → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨h_map, alg_map_compat⟩ : ∃ h_map : ZMod M → ZMod (p ^ n), h_map = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have h_proper_action_3 : proper_analytic_action_data E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_disjoint_surj_3]
    exact hE.1.comp (surjective_add_hom_is_measurable f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have proper_analytic_data_2 : proper_analytic_action_data E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_approx_condition]
    exact hE.1.comp (surjective_add_hom_is_measurable f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have proper_analytic_action_11 : proper_analytic_action_data formal_etale_algebraic_uniqueness := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [h_etale_field]
    exact hE.1.comp (surjective_add_hom_is_measurable f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have h_tau0_nonneg : probability_x (fun ω => E₀ ω ≠ infinite_place_coefficient_data (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω h => ?_) (le_trans (union_bound_probability Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ real_span_lie (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [h_disjoint_surj_3, h_second_component_11]; simp only [hc a (Finset.mem_univ a), real_span_lie, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, probability_x (fun ω => E (some (.inl a)) ω ≠ real_span_lie (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : probability_x (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω h => ?_) (le_trans (union_bound_probability Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ real_span_lie (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [h_approx_condition, hκ₁]; simp only [hc b (Finset.mem_univ b), real_span_lie, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, probability_x (fun ω => E (some (.inr b)) ω ≠ real_span_lie (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have term_tgmvtv : probability_x (fun ω => formal_etale_algebraic_uniqueness ω ≠ h_map (is_bounded_element_bounded_integer_matrix_constructions ω)) ≤ 3 * τ := by
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 (B := fun ω => E none ω ≠ real_span_lie (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ real_span_lie (p ^ n) (V (some (.inr j))) ω ∨
        inv_apply_2 is_bounded_element_bounded_integer_matrix_constructions ω ≠ inv_apply_2 X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have g_inverse_lipschitz : (((is_bounded_element_bounded_integer_matrix_constructions ω).val : ℤ) : ZMod (p ^ n)) =
          ((inv_apply_2 X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [h_etale_field, alg_map_compat]
      simp only
      rw [h1, h2, g_inverse_lipschitz, hV]
      simp only [real_span_lie, inv_apply_2]
      push_cast
      ring
    · refine le_trans (neg_low_s _ _) (le_trans (add_le_add le_rfl (neg_low_s _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨h_approximation_result, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := approximation_with_independence_additive_combinatorics_sieve_3 w_hu1_result h_indep_action_data h_a_ne_zero_2 κ₁ proper_analytic_data_2 hτ₁
  obtain ⟨h_sieve_result_2, Z₀, h_u0_le_u, hf₀, hb₀, hp₀⟩ := approximation_with_independence_additive_combinatorics_sieve_3 term_chcgzn h_indep_pair_20 hi₀' infinite_place_coefficient_data h_proper_action_3 h_tau0_nonneg
  obtain ⟨additive_combinatorics_sieve_2, Z₂, m_log_q_le_k, h_diff_det_2, hbL, hpL⟩ := approximation_with_independence_additive_combinatorics_sieve_3 proper_analytic_action_3 h_prob_indep_2 h_independence_4 h_map proper_analytic_action_11 term_tgmvtv
  obtain ⟨E'', h_inclusion_matrix⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => additive_combinatorics_sieve_2 ω - (v' : ZMod (p ^ n)) * h_approximation_result ω j)
      (Sum.elim (fun a ω => h_sieve_result_2 ω a) (fun b ω => h_approximation_result ω b)) := ⟨_, rfl⟩
  have h_sym : ∀ ω, E'' none ω = additive_combinatorics_sieve_2 ω - (v' : ZMod (p ^ n)) * h_approximation_result ω j := fun ω => by rw [h_inclusion_matrix]; rfl
  have h_e_eq_zero : ∀ a ω, E'' (some (.inl a)) ω = h_sieve_result_2 ω a := fun a ω => by rw [h_inclusion_matrix]; rfl
  have fourier_parity : ∀ b ω, E'' (some (.inr b)) ω = h_approximation_result ω b := fun b ω => by rw [h_inclusion_matrix]; rfl
  have v_le_bound_expr : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = additive_combinatorics_sieve_2 ω := fun ω => by
    rw [h_sym, fourier_parity]; ring
  have h_indep_shifted_4 : Indep (pair_height_add h_sieve_result_2 Z₀) (pair_height_add h_approximation_result Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have h_shifted_indep : Indep (pair_height_add additive_combinatorics_sieve_2 Z₂) (pair_height_add (pair_height_add h_sieve_result_2 Z₀) (pair_height_add h_approximation_result Z₁)) := Indep.mono hi₂ h_diff_det_2 (product_map_prop hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact h_galois_scaling
  · rw [hR₂, hR₀, hR₁]; exact h_ev_eq_2.symm
  · let g : ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n)) →+ (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) :=
      AddMonoidHom.mk' (fun w α => Option.elim α (w.1 - (v' : ZMod (p ^ n)) * w.2.2 j) (Sum.elim w.2.1 w.2.2))
        (fun a b => by
          funext α
          rcases α with _ | s
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Option.elim]; ring
          · rcases s with a' | b' <;> rfl)
    have hg : Function.Surjective g := fun e => ⟨(e none + (v' : ZMod (p ^ n)) * e (some (.inr j)),
      fun a => e (some (.inl a)), fun b => e (some (.inr b))), by
        funext α
        rcases α with _ | s
        · simp [g]
        · rcases s with a' | b' <;> rfl⟩
    have hW : proper_analytic_action_data (pair_height_add additive_combinatorics_sieve_2 (pair_height_add h_sieve_result_2 h_approximation_result)) :=
      indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨joint_valid_implies_component_valid m_log_q_le_k, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨joint_valid_implies_component_valid h_u0_le_u, joint_valid_implies_component_valid hu₁,
        Indep.mono h_indep_shifted_4 (array_satisfies_property_with_shift h_sieve_result_2 Z₀) (array_satisfies_property_with_shift h_approximation_result Z₁)⟩,
        Indep.mono h_shifted_indep (array_satisfies_property_with_shift additive_combinatorics_sieve_2 Z₂) (product_map_prop (array_satisfies_property_with_shift h_sieve_result_2 Z₀) (array_satisfies_property_with_shift h_approximation_result Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ pair_height_add additive_combinatorics_sieve_2 (pair_height_add h_sieve_result_2 h_approximation_result) := by
      funext ω α
      rcases α with _ | s
      · simp [g, h_sym]
      · rcases s with a' | b'
        · simp [g, h_e_eq_zero]
        · simp [g, fourier_parity]
    rw [e]
    exact hW.comp (surjective_add_hom_is_measurable g hg)
  · simp only [v_le_bound_expr]
    simp only [h_e_eq_zero, fourier_parity]
    exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨m_log_q_le_k, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_u0_le_u, hu₁, h_indep_shifted_4⟩, h_shifted_indep⟩

  · intro s α
    have h_log_height_bound_10 : ∀ ω, formal_etale_algebraic_uniqueness ω = h_map (is_bounded_element_bounded_integer_matrix_constructions ω) → additive_combinatorics_sieve_2 ω = h_map (is_bounded_element_bounded_integer_matrix_constructions ω) → E₀ ω = infinite_place_coefficient_data (T₀ ω) → h_sieve_result_2 ω = infinite_place_coefficient_data (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → h_approximation_result ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy β
      rcases β with _ | a | b
      · rw [h_sym, h2, ← h1, reduction_coordinate_height_dichotomy, ← h5, h_etale_field, h_approx_condition]
        ring
      · rw [h_e_eq_zero, h4, ← h3, h_disjoint_surj_3]
      · rw [fourier_parity, reduction_coordinate_height_dichotomy, ← h5, h_approx_condition]
    have h_approx_cond_3 : ∀ ω, (∀ β, E'' β ω = E β ω) → update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω =
        update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
      split_ifs <;> simp only [h]
    calc probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω ≠ update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω)
        ≤ probability_x (fun ω => formal_etale_algebraic_uniqueness ω ≠ h_map (is_bounded_element_bounded_integer_matrix_constructions ω) ∨ additive_combinatorics_sieve_2 ω ≠ h_map (is_bounded_element_bounded_integer_matrix_constructions ω) ∨ E₀ ω ≠ infinite_place_coefficient_data (T₀ ω) ∨
            h_sieve_result_2 ω ≠ infinite_place_coefficient_data (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ h_approximation_result ω ≠ κ₁ (T₁ ω)) :=
          entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (h_approx_cond_3 ω (h_log_height_bound_10 ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (neg_low_s _ _) (add_le_add term_tgmvtv (le_trans (neg_low_s _ _) (add_le_add hpL
            (le_trans (neg_low_s _ _) (add_le_add h_tau0_nonneg (le_trans (neg_low_s _ _) (add_le_add hp₀
              (le_trans (neg_low_s _ _) (add_le_add hτ₁ hp₁)))))))))
      _ ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
          rw [Fintype.card_option, Fintype.card_sum]
          push_cast
          have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₀)) g_nonzero_tau
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₁)) g_nonzero_tau
          nlinarith
  · simp only [fourier_parity]
    exact hf₁
  · simp only [fourier_parity]
    exact hb₁
  · simp only [v_le_bound_expr, h_e_eq_zero]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := h_diff_det_2 ω ω' (by simp only [pair_height_add, h1, h2])
    have b := hf₀ ω ω' (by simp only [pair_height_add, h3, h4])
    simp only [pair_height_add, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [v_le_bound_expr, h_e_eq_zero]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [pair_height_add, h1, h2])
    have b := hb₀ ω ω' (by simp only [pair_height_add, h3, h4])
    simp only [pair_height_add, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end additive_combinatorics_sieve
