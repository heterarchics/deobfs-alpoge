module

public import Proofs.cone_error_bound_2
public import Proofs.fiber_measure_approximation
public import Proofs.backward_recurrence
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem entropy_triple_existence_with_independence {τ : ℝ} {M : ℕ} [NeZero M] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : product_finite_type → ZMod M)
    (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp) (h_norm_le_t : uniform_random_variable fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → product_finite_type → ℤ) (hV : V none = lift_vec_to_O X)
    (v_bound_2 : ∀ a, Loc (V (some (.inl a))) ∧ measurable_wrt (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ measurable_wrt (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)) (hE : valid_modular_assignment τ E V) (v' : ℤ)
    (h_discrepancy_bound : probability_x (fun ω => lift_vec_to_O (shift_label X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      lift_vec_to_O X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : product_finite_type → σ₀ → ZMod (p ^ n)) (R₁ : product_finite_type → σ₁ → ZMod (p ^ n)) (R₂ : product_finite_type → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)) (Z₀ : product_finite_type → witt_vector_root_data) (Z₁ : product_finite_type → hp_decomp) (Z₂ : product_finite_type → ZMod M),
      uniform_random_variable (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      uniform_random_variable (fun ω α => E'' α ω) ∧
      uniform_random_variable (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω ≠
        update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      measurable_wrt (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (shifted_pair T₁ R₁) ∧
      measurable_wrt (shifted_pair T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      measurable_wrt (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (shift_label X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      measurable_wrt (fun ω => (shift_label X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have h_sum_elim_eq : ∀ {Γ : Type} {Z : product_finite_type → Γ} {V' : product_finite_type → ℤ}, measurable_wrt V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => h_sum_elim_eq (v_bound_2 a).2
  choose g₁ hg₁ using fun b' => h_sum_elim_eq (hV₁ b').2
  have g_nonzero_tau : 0 ≤ τ := le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.nonneg_modular_update_probability _) (hE.2 none)
  have neg_low_s : ∀ B C : product_finite_type → Prop, probability_x (fun ω => B ω ∨ C ω) ≤ probability_x B + probability_x C :=
    fun B C => entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union fun ω hB hC h => h.elim hB hC
  have product_map_prop : ∀ {A B C D : Type} {Z₁ : product_finite_type → A} {Z₂ : product_finite_type → B} {Y₁ : product_finite_type → C} {Y₂ : product_finite_type → D},
      measurable_wrt Z₁ Y₁ → measurable_wrt Z₂ Y₂ → measurable_wrt (shifted_pair Z₁ Z₂) (shifted_pair Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have h_triple_product : ∀ {A B C : Type} {Z₁ : product_finite_type → A} {Z₂ : product_finite_type → B} {Z₃ : product_finite_type → C},
      measurable_wrt Z₁ Z₂ → measurable_wrt Z₂ Z₃ → measurable_wrt Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set is_bounded_element_bounded_integer_matrix_constructions := shift_label X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have h_field_ext_data : ∀ ω, is_bounded_element_bounded_integer_matrix_constructions ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, shift_label, hg₁ j ω]
  have h_det_is_unit_2 : uniform_random_variable fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω) := by
    let teichmuller_lift_one_teichmuller_lift_aggregation : ZMod M × witt_vector_root_data × hp_decomp ≃ ZMod M × witt_vector_root_data × hp_decomp :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) = fun ω => teichmuller_lift_one_teichmuller_lift_aggregation (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [teichmuller_lift_one_teichmuller_lift_aggregation, h_field_ext_data ω]
    rw [e]
    exact indep_equiv_map h_norm_le_t teichmuller_lift_one_teichmuller_lift_aggregation
  have h_local_analytic_frac : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.shifted_pair hE.1.1 h_norm_le_t.1
  obtain ⟨R, h_galois_scaling, h_ev_eq⟩ :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) h_local_analytic_frac
  have map_eq_target : measurable_wrt (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [h_field_ext_data, hX, h0, h1]
  have h_evals_vanish : Indep (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) R := Indep.mono h_ev_eq.symm map_eq_target (indep_self R)
  have hU : uniform_random_variable (shifted_pair (fun ω => (is_bounded_element_bounded_integer_matrix_constructions ω, T₀ ω, T₁ ω)) R) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_det_is_unit_2, h_galois_scaling, h_evals_vanish⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : product_finite_type → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : product_finite_type → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : product_finite_type → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : uniform_random_variable (shifted_pair (shifted_pair is_bounded_element_bounded_integer_matrix_constructions R₂) (shifted_pair (shifted_pair T₀ R₀) (shifted_pair T₁ R₁))) := by
    let nonvanishing_product_lambda_action_and_filtration : (ZMod M × witt_vector_root_data × hp_decomp) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (witt_vector_root_data × (σ₀ → ZMod (p ^ n))) × (hp_decomp × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact indep_equiv_map hU nonvanishing_product_lambda_action_and_filtration
  obtain ⟨hP₂, h_prob_indep_17, hi₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prob_indep_17
  obtain ⟨proper_analytic_action_7, h_prob_indep_2, h_independence_5⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP₂
  obtain ⟨term_ihdqgn, h_indep_pair_28, hi₀'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP₀
  obtain ⟨w_hu1_result, h_indep_action_data, h_a_ne_zero_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP₁
  obtain ⟨E₀, h_disjoint_surj_4⟩ : ∃ E₀ : product_finite_type → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, h_approx_condition⟩ : ∃ E₁ : product_finite_type → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨formal_etale_algebraic_uniqueness, h_etale_field⟩ : ∃ formal_etale_algebraic_uniqueness : product_finite_type → ZMod (p ^ n),
      formal_etale_algebraic_uniqueness = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ : ∃ infinite_place_coefficient_data : witt_vector_root_data → σ₀ → ZMod (p ^ n), infinite_place_coefficient_data = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : hp_decomp → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨h_map, alg_map_compat⟩ : ∃ h_map : ZMod M → ZMod (p ^ n), h_map = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have h_proper_action_5 : uniform_random_variable E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_disjoint_surj_4]
    exact hE.1.comp (surjective_add_hom_is_measurable f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have proper_analytic_data_12 : uniform_random_variable E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_approx_condition]
    exact hE.1.comp (surjective_add_hom_is_measurable f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have proper_analytic_action_20 : uniform_random_variable formal_etale_algebraic_uniqueness := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [h_etale_field]
    exact hE.1.comp (surjective_add_hom_is_measurable f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have h_tau0_nonneg : probability_x (fun ω => E₀ ω ≠ infinite_place_coefficient_data (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun ω h => ?_) (le_trans (outer_measure_subadditivity_finite_independence_outer_measure Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ slice_by_fixed_q (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [h_disjoint_surj_4, h_second_component_14]; simp only [hc a (Finset.mem_univ a), slice_by_fixed_q, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, probability_x (fun ω => E (some (.inl a)) ω ≠ slice_by_fixed_q (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : probability_x (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun ω h => ?_) (le_trans (outer_measure_subadditivity_finite_independence_outer_measure Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ slice_by_fixed_q (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [h_approx_condition, hκ₁]; simp only [hc b (Finset.mem_univ b), slice_by_fixed_q, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, probability_x (fun ω => E (some (.inr b)) ω ≠ slice_by_fixed_q (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have term_sepirx : probability_x (fun ω => formal_etale_algebraic_uniqueness ω ≠ h_map (is_bounded_element_bounded_integer_matrix_constructions ω)) ≤ 3 * τ := by
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event (B := fun ω => E none ω ≠ slice_by_fixed_q (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ slice_by_fixed_q (p ^ n) (V (some (.inr j))) ω ∨
        lift_vec_to_O is_bounded_element_bounded_integer_matrix_constructions ω ≠ lift_vec_to_O X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have eval_rename_sum_inr_eq_aeval_map : (((is_bounded_element_bounded_integer_matrix_constructions ω).val : ℤ) : ZMod (p ^ n)) =
          ((lift_vec_to_O X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [h_etale_field, alg_map_compat]
      simp only
      rw [h1, h2, eval_rename_sum_inr_eq_aeval_map, hV]
      simp only [slice_by_fixed_q, lift_vec_to_O]
      push_cast
      ring
    · refine le_trans (neg_low_s _ _) (le_trans (add_le_add le_rfl (neg_low_s _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨h_approximation_result, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := approximation_with_independence_additive_combinatorics_sieve_3 w_hu1_result h_indep_action_data h_a_ne_zero_2 κ₁ proper_analytic_data_12 hτ₁
  obtain ⟨h_sieve_result_2, Z₀, h_u0_le_u, hf₀, hb₀, hp₀⟩ := approximation_with_independence_additive_combinatorics_sieve_3 term_ihdqgn h_indep_pair_28 hi₀' infinite_place_coefficient_data h_proper_action_5 h_tau0_nonneg
  obtain ⟨additive_combinatorics_sieve_2, Z₂, m_log_q_le_k, h_diff_det_2, hbL, hpL⟩ := approximation_with_independence_additive_combinatorics_sieve_3 proper_analytic_action_7 h_prob_indep_2 h_independence_5 h_map proper_analytic_action_20 term_sepirx
  obtain ⟨E'', h_inclusion_matrix⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => additive_combinatorics_sieve_2 ω - (v' : ZMod (p ^ n)) * h_approximation_result ω j)
      (Sum.elim (fun a ω => h_sieve_result_2 ω a) (fun b ω => h_approximation_result ω b)) := ⟨_, rfl⟩
  have h_sym : ∀ ω, E'' none ω = additive_combinatorics_sieve_2 ω - (v' : ZMod (p ^ n)) * h_approximation_result ω j := fun ω => by rw [h_inclusion_matrix]; rfl
  have h_e_eq_zero : ∀ a ω, E'' (some (.inl a)) ω = h_sieve_result_2 ω a := fun a ω => by rw [h_inclusion_matrix]; rfl
  have fourier_parity : ∀ b ω, E'' (some (.inr b)) ω = h_approximation_result ω b := fun b ω => by rw [h_inclusion_matrix]; rfl
  have v_le_bound_expr : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = additive_combinatorics_sieve_2 ω := fun ω => by
    rw [h_sym, fourier_parity]; ring
  have h_indep_shifted_9 : Indep (shifted_pair h_sieve_result_2 Z₀) (shifted_pair h_approximation_result Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have h_shifted_indep_2 : Indep (shifted_pair additive_combinatorics_sieve_2 Z₂) (shifted_pair (shifted_pair h_sieve_result_2 Z₀) (shifted_pair h_approximation_result Z₁)) := Indep.mono hi₂ h_diff_det_2 (product_map_prop hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact h_galois_scaling
  · rw [hR₂, hR₀, hR₁]; exact h_ev_eq.symm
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
    have hW : uniform_random_variable (shifted_pair additive_combinatorics_sieve_2 (shifted_pair h_sieve_result_2 h_approximation_result)) :=
      indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨indep_fst m_log_q_le_k, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨indep_fst h_u0_le_u, indep_fst hu₁,
        Indep.mono h_indep_shifted_9 (indep_left h_sieve_result_2 Z₀) (indep_left h_approximation_result Z₁)⟩,
        Indep.mono h_shifted_indep_2 (indep_left additive_combinatorics_sieve_2 Z₂) (product_map_prop (indep_left h_sieve_result_2 Z₀) (indep_left h_approximation_result Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ shifted_pair additive_combinatorics_sieve_2 (shifted_pair h_sieve_result_2 h_approximation_result) := by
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
    exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨m_log_q_le_k, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_u0_le_u, hu₁, h_indep_shifted_9⟩, h_shifted_indep_2⟩

  · intro s α
    have h_log_height_bound_7 : ∀ ω, formal_etale_algebraic_uniqueness ω = h_map (is_bounded_element_bounded_integer_matrix_constructions ω) → additive_combinatorics_sieve_2 ω = h_map (is_bounded_element_bounded_integer_matrix_constructions ω) → E₀ ω = infinite_place_coefficient_data (T₀ ω) → h_sieve_result_2 ω = infinite_place_coefficient_data (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → h_approximation_result ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy β
      rcases β with _ | a | b
      · rw [h_sym, h2, ← h1, reduction_coordinate_height_dichotomy, ← h5, h_etale_field, h_approx_condition]
        ring
      · rw [h_e_eq_zero, h4, ← h3, h_disjoint_surj_4]
      · rw [fourier_parity, reduction_coordinate_height_dichotomy, ← h5, h_approx_condition]
    have h_approx_cond_14 : ∀ ω, (∀ β, E'' β ω = E β ω) → update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω =
        update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
      split_ifs <;> simp only [h]
    calc probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω ≠ update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω)
        ≤ probability_x (fun ω => formal_etale_algebraic_uniqueness ω ≠ h_map (is_bounded_element_bounded_integer_matrix_constructions ω) ∨ additive_combinatorics_sieve_2 ω ≠ h_map (is_bounded_element_bounded_integer_matrix_constructions ω) ∨ E₀ ω ≠ infinite_place_coefficient_data (T₀ ω) ∨
            h_sieve_result_2 ω ≠ infinite_place_coefficient_data (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ h_approximation_result ω ≠ κ₁ (T₁ ω)) :=
          entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (h_approx_cond_14 ω (h_log_height_bound_7 ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (neg_low_s _ _) (add_le_add term_sepirx (le_trans (neg_low_s _ _) (add_le_add hpL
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
    have a := h_diff_det_2 ω ω' (by simp only [shifted_pair, h1, h2])
    have b := hf₀ ω ω' (by simp only [shifted_pair, h3, h4])
    simp only [shifted_pair, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [v_le_bound_expr, h_e_eq_zero]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [shifted_pair, h1, h2])
    have b := hb₀ ω ω' (by simp only [shifted_pair, h3, h4])
    simp only [shifted_pair, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end additive_combinatorics_sieve
