module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.product_sieve_decomposition
public import Proofs.independence_measure_action
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.fiber_cardinality_and_sieve_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem le_act_congr_y {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ}
    {δ : ℝ} (h : Le act ξ y δ) (hy : y.Y = y'.Y) : Le act ξ y' δ :=
  ⟨h.1, fun A X h_mul_le_16 => by rw [← hy]; exact h.2 A X h_mul_le_16⟩

theorem mod_reduction_identity {σ : Type} {P q Q : ℕ} [NeZero q] [NeZero Q] (a : σ → ZMod P) (X : σ → ZMod q)
    (B : σ → ZMod Q) (h_mem_3 : q ≤ Q) (h : ∀ α, (B α).val + (X α).val < Q) :
    (fun α => zmod_shift_add a (zmod_shift_add B X) α - (((B α).val : ℕ) : ZMod P)) = zmod_shift_add a X := by
  funext α
  have hX : (X α).val < Q := lt_of_lt_of_le (ZMod.val_lt (X α)) h_mem_3
  have boolean_component_weight : ((((X α).val : ℕ) : ZMod Q)).val = (X α).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  have hsum : (B α + (((X α).val : ℕ) : ZMod Q)).val = (B α).val + (X α).val := by
    rw [ZMod.val_add_of_lt (by rw [boolean_component_weight]; exact h α), boolean_component_weight]
  simp only [zmod_shift_add]
  rw [hsum]
  push_cast
  ring

theorem property_of_swap {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] :
    uniform_fiber_cardinality (fun V : (σ → ZMod q) × (σ → ZMod Q) => (zmod_shift_add V.2 V.1 : σ → ZMod Q)) := by
  intro c
  let e : {V : (σ → ZMod q) × (σ → ZMod Q) // zmod_shift_add V.2 V.1 = c} ≃ (σ → ZMod q) :=
    { toFun := fun V => V.1.1
      invFun := fun X => ⟨(X, fun α => c α - (((X α).val : ℕ) : ZMod Q)), by
        funext α
        simp [zmod_shift_add]⟩
      left_inv := by
        rintro ⟨⟨X, B⟩, hV⟩
        subst hV
        exact Subtype.ext (Prod.ext rfl (funext fun α => by simp [zmod_shift_add]))
      right_inv := fun X => rfl }
  have hc : Nat.card {V : (σ → ZMod q) × (σ → ZMod Q) // zmod_shift_add V.2 V.1 = c} = Fintype.card (σ → ZMod q) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc, Fintype.card_prod]

theorem fiber_card_product_formula {σ : Type} [Fintype σ] [DecidableEq σ] {Q : ℕ} [NeZero Q] (α : σ)
    (T : Finset (ZMod Q)) :
    (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q = T.card * Fintype.card (σ → ZMod Q) := by
  have h_set_eq_singleton : (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) =
      Fintype.piFinset (fun β => if β = α then T else Finset.univ) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hB β
      split_ifs with hβ
      · subst hβ
        exact hB
      · exact Finset.mem_univ _
    · intro hB
      simpa using hB α
  rw [h_set_eq_singleton, Fintype.card_piFinset, Fintype.card_pi,
    Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have h1 : ∏ x ∈ ({α}ᶜ : Finset σ), (if x = α then T else Finset.univ).card =
      ∏ x ∈ ({α}ᶜ : Finset σ), Fintype.card (ZMod Q) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    simp [hβα]
  rw [h1]
  simp only [ZMod.card, eq_self_iff_true, ↓reduceIte]
  ring

theorem zmod_shift_bound {Q q : ℕ} [NeZero Q] (h_mem_3 : q ≤ Q) :
    (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card ≤ q := by
  calc (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card
      = ((Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).image ZMod.val).card :=
        (Finset.card_image_of_injective _ (ZMod.val_injective Q)).symm
    _ ≤ (Finset.Ico (Q - q) Q).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨hb, ZMod.val_lt b⟩
    _ = q := by
        rw [Nat.card_Ico]
        omega

theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] (h_mem_3 : q ≤ Q) :
    (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card * Q ≤
      Fintype.card σ * q * Fintype.card ((σ → ZMod q) × (σ → ZMod Q)) := by
  set T : Finset (ZMod Q) := Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val with hT
  have hsub : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val) ⊆
      Finset.univ.biUnion fun α => (Finset.univ : Finset (σ → ZMod q)) ×ˢ
        (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
    obtain ⟨α, hα⟩ := hV
    have hlt := ZMod.val_lt (V.1 α)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, hT]
    exact ⟨α, by omega⟩
  have hcard : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card ≤
      ∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.card_product, Finset.card_univ]
  have key : ∀ α, (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q ≤ q * Fintype.card (σ → ZMod Q) := by
    intro α
    rw [fiber_card_product_formula]
    exact Nat.mul_le_mul_right _ (zmod_shift_bound h_mem_3)
  calc _ ≤ (∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ α : σ, Fintype.card (σ → ZMod q) * ((Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ ∑ _α : σ, Fintype.card (σ → ZMod q) * (q * Fintype.card (σ → ZMod Q)) :=
        Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (key α)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
        ring

open Classical in
theorem action_agreement_bound {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act act' : Γ → Δ → Γ) (option_condition : Finset Δ)
    (h : ∀ a d, d ∉ option_condition → act' a d = act a d) :
    (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card ≤ Fintype.card Γ * option_condition.card := by
  calc (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card
      ≤ ((Finset.univ : Finset Γ) ×ˢ option_condition).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        by_contra hd
        exact hp (h p.1 p.2 hd)
    _ = Fintype.card Γ * option_condition.card := by rw [Finset.card_product, Finset.card_univ]

theorem sieve_coefficient_inequality_fiber_cardinality_and_sieve_bounds {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : 2 * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have hsplit : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ ((80 : ℝ) / 243) * zmod_equidistribution_main.sieve_decay_power sc 1 := by
    simp only [zmod_equidistribution_main.sieve_decay_power]
    rw [← Real.rpow_add valuation_subring_integral]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ≤ sc.T ^ ((80 : ℝ) / 243) := by
    have house_pow_le_pow_house : (sc.T ^ ((80 : ℝ) / 243)) ^ (243 : ℕ) = sc.T ^ (80 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le, ← Real.rpow_natCast]
      norm_num
    have h_det_norm_lower_bound : (2 : ℝ) ^ (243 : ℕ) ≤ sc.T ^ (80 : ℕ) :=
      le_trans (le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 243)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 243 ≤ 5000))) hT.1) (le_self_pow₀ analytic_approx (by norm_num))
    rw [← house_pow_le_pow_house] at h_det_norm_lower_bound
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_det_norm_lower_bound
  have he : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
    simp only [zmod_equidistribution_main.sieve_decay_power]
    positivity
  rw [hsplit]
  nlinarith

end spectral_character_approximation.main_sieve_estimate.fiber_cardinality_and_sieve_bounds

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_error_bound_statement_main_sieve_estimate : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η Θ : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ} {σ : Type}
    [Fintype σ] [DecidableEq σ] {Q Q₂ q₂ : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q₂] {g : σ → grid_function_type}
    {ξ : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : σ => Q)} {δ δ' S Λ e : ℝ},
    canonical_submodule_pair.filter_condition_structure c Θ sc h η (Fintype.card σ) → canonical_submodule_pair.zeta_root_condition w sc h η m k₀ k₁ lo U zc → (∀ α, (g α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) →
    zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ → lo ≤ Real.log Q₂ → Real.log Q₂ ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ e → 0 ≤ Λ →
    (∀ J : ∀ α, w.field_sieve_data sc Q₂ ((g α).iterative_join h η), Le zmod_shift_add ξ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) δ) →
    Le (fun a d => zmod_shift_add a (-d)) ξ (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : σ => Q₂)) δ' → valuation_ordering_property ξ S Λ e →
    ∀ ζ : ∀ α, structure_with_cell_distance_bound w sc q₂ ((g α).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add ξ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
        (δ + δ' + C * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (Fintype.card σ * sc.T ^ (-10 : ℝ)) S) +
          C * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card σ))

theorem main_error_bound_proof : main_error_bound_statement_main_sieve_estimate := by
  refine ⟨0, 1, ?_⟩
  intro w sc h η Θ m k₀ k₁ lo U zc σ _ _ Q Q₂ q₂ _ _ _ g ξ δ δ' S Λ e h_infimum_bound_2 hSup hg _ h_mem_3 hlo hLU hUT _ _ left_kernel_of_one_minus_eps hP
    hM ζ hζ
  have hT := h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hσ := h_infimum_bound_2.size_le_t_pow
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have neg_pow_eq_inv_2 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le]
    norm_cast
  have norm_inv_two_rat_le_one : q₂ ≤ Q₂ := by
    have hle : (q₂ : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) h_mem_3
    exact_mod_cast hle
  have pair_second_component : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLU.trans hUT
  let J : ∀ α, w.field_sieve_data sc Q₂ ((g α).iterative_join h η) := fun α =>
    Classical.choice ((hSup (g α) (hg α)).1 Q₂ hlo hLU)
  let R := product_structure_qprime_q 1 (fun _ : σ => q₂) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
  have hf : uniform_fiber_cardinality (fun V : (canonical_submodule_pair.Box fun _ : σ => q₂) × (canonical_submodule_pair.Box fun _ : σ => Q₂) =>
      (zmod_shift_add V.2 V.1 : canonical_submodule_pair.Box fun _ : σ => Q₂)) := fiber_cardinality_and_sieve_bounds.property_of_swap
  have h1 := fiber_cardinality_and_sieve_bounds.le_act_congr_y (y' := R)
    (le_monotone_under_add_right (le_map_index (left_kernel_of_one_minus_eps J) hf)
      (matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : σ => Q₂)))) rfl
  have h_kernel_bound_2 : ∀ Z : product_finite_type → canonical_submodule_pair.Box (fun _ : σ => Q₂),
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Equiv.neg (canonical_submodule_pair.Box fun _ : σ => Q₂)) (Z o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z := by
    intro Z
    refine W_eq_of_mutual_equiv (fun o o' h_support_finite_8 => ?_) (fun o o' h_support_finite_8 => ?_)
    · rw [h_support_finite_8]
    · exact (Equiv.neg (canonical_submodule_pair.Box fun _ : σ => Q₂)).injective h_support_finite_8
  have h2 := fiber_cardinality_and_sieve_bounds.le_act_congr_y (y' := R)
    (le_monotone_under_add_right (le_map_index (le_map_index hP (matrix_word_data.equiv_is_valid (Equiv.neg (canonical_submodule_pair.Box fun _ : σ => Q₂))))
      (matrix_word_data.prod_snd_is_valid (Φ := canonical_submodule_pair.Box fun _ : σ => q₂)))
      (matrix_word_data.preimage_2 _ hf (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))) (by
        funext V
        simp only [R, matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, matrix_word_data.preimage_2, approximation_data_field_sieve_construction.preimage_2, approximation_data_field_sieve_construction.scaled_cycle, product_structure_qprime_q, h_kernel_bound_2]
        exact normed_smul_metric_space.op_commutativity _ _)
  let back : (canonical_submodule_pair.Box fun _ : σ => Q) → (canonical_submodule_pair.Box fun _ : σ => q₂) × (canonical_submodule_pair.Box fun _ : σ => Q₂) →
      canonical_submodule_pair.Box fun _ : σ => Q := fun a V α => a α - (((V.2 α).val : ℕ) : ZMod Q)
  have h2' := le_inverse_action (act' := back) h2
    (fun a V => by funext α; simp [back, zmod_shift_add])
    (fun a V => by funext α; simp [back, zmod_shift_add])
  have h3 := le_compose h1 h2'
  set option_condition : Finset ((σ → ZMod q₂) × (σ → ZMod Q₂)) :=
    Finset.univ.filter fun V => ∃ α, Q₂ ≤ (V.2 α).val + (V.1 α).val with ht_result
  have h_factorization_6 := fiber_cardinality_and_sieve_bounds.action_agreement_bound (Γ := canonical_submodule_pair.Box fun _ : σ => Q)
    (fun a V => back (zmod_shift_add a (zmod_shift_add V.2 V.1)) V) (fun a V => zmod_shift_add a V.1) option_condition
    (fun a V hV => by
      simp only [ht_result, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hV
      exact (fiber_cardinality_and_sieve_bounds.mod_reduction_identity a V.1 V.2 norm_inv_two_rat_le_one hV).symm)
  have hM' : (Fintype.card σ : ℝ) ≤ sc.T ^ 10 := by
    calc (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hσ
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 10 := le_self_pow₀ analytic_approx (by norm_num)
  have hτ1 : (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    rw [neg_pow_eq_inv_2, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hM'
  have h_discrepancy_bound := fiber_cardinality_and_sieve_bounds.zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (σ := σ) norm_inv_two_rat_le_one
  have h_log_height_nonneg_2 : (0 : ℝ) < Q₂ := by exact_mod_cast NeZero.pos Q₂
  have h_valuation_le : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * Q₂ := by
    rw [neg_pow_eq_inv_2, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_mem_3
  have h_option_le_factorial : (option_condition.card : ℝ) ≤
      Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
    have hw : (option_condition.card : ℝ) * Q₂ ≤ Fintype.card σ * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
      exact_mod_cast h_discrepancy_bound
    refine le_of_mul_le_mul_right (hw.trans ?_) h_log_height_nonneg_2
    calc (Fintype.card σ : ℝ) * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))
        ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) * Q₂) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
          gcongr
      _ = _ := by ring
  have h4 := le_approximate_action h3 (act' := fun (a : canonical_submodule_pair.Box fun _ : σ => Q)
      (V : (canonical_submodule_pair.Box fun _ : σ => q₂) × (canonical_submodule_pair.Box fun _ : σ => Q₂)) => zmod_shift_add a V.1)
    (τ := (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ))
    (fun V => ⟨fun a b hab => funext fun α => by simpa [zmod_shift_add] using congrFun hab α,
      fun b => ⟨fun α => b α - (((V.1 α).val : ℕ) : ZMod Q), funext fun α => by simp [zmod_shift_add]⟩⟩)
    (by positivity) hτ1 (by
      refine le_trans (Nat.cast_le.2 h_factorization_6) ?_
      rw [Nat.cast_mul]
      calc (Fintype.card (canonical_submodule_pair.Box fun _ : σ => Q) : ℝ) * option_condition.card
          ≤ Fintype.card (canonical_submodule_pair.Box fun _ : σ => Q) *
              (Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))) := by
            gcongr
        _ = _ := by ring) hM
  have h5 := le_snd_projection (fst_projection_fn := zmod_shift_add) (fun a p => rfl) h4
  have reduction_coordinate_height_dichotomy := le_approximate_triangle_y h5 (zmod_equidistribution_main.large_sieve_bound (qs := fun _ : σ => q₂) (Qs := fun _ : σ => Q₂)
    (as := fun α => (g α).iterative_join h η) (fun _ => h_mem_3) (fun _ => pair_second_component) hT hσ J hζ)
  refine le_monotone_in_delta reduction_coordinate_height_dichotomy ?_
  have h_sum_bound_3 := mul_le_mul_of_nonneg_right (fiber_cardinality_and_sieve_bounds.sieve_coefficient_inequality_fiber_cardinality_and_sieve_bounds hT)
    (Real.sqrt_nonneg (Fintype.card σ : ℝ))
  linarith

end spectral_character_approximation.main_sieve_estimate
