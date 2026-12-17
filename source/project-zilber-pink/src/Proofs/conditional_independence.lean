module
public import Proofs.sum_elim_family_construction
public import Proofs.frobenius_ideal_structure
public import Proofs.number_field_diophantine_house
public import Proofs.carry_probability_bounds
public import Proofs.vector_family_update
public import Proofs.zmod_crt_bijection
public import Proofs.ring_hom_kernel_lift_construction
public import Proofs.house_bound_representation
public import Proofs.scaling_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.conditional_independence_swap
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

theorem measurable_map_cone {Γ Δ : Type} {Y : saturation_set → Δ} {Z : saturation_set → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    measurable_wrt Y Z := by
  intro ω ω' hz
  rw [h, h, hz]

theorem pairwise_indep_symm {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {X : saturation_set → A} {Y : saturation_set → B} {Z : saturation_set → C}
    (h : proper_analytic_action_data (pair_height_add (pair_height_add X Y) Z)) : proper_analytic_action_data (pair_height_add (pair_height_add X Z) Y) :=
  independent_family_measure.equiv_preserves_valid_config h
    ((Equiv.prodAssoc A B C).trans
      ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm))

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.conditional_independence_swap

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field
open additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.conditional_independence_swap

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_update_distance_bound (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.good_sequence_properties N), (∀ α, K.good_norm_condition (N α)) →
    ∀ AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball w.D (N α), proper_analytic_action_data (fun o α => AuxiliaryDataStructure α o) →
    ∀ {Δ : Type} (W : saturation_set → Δ), Loc W →
      Indep (compose_projection_inclusion p (AuxiliaryDataStructure α₀)) (fun o => (W o, fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o)) →
    ∃ L₀ : saturation_set → uniform_ball w.D (N α₀), proper_analytic_action_data L₀ ∧ compose_projection_inclusion p L₀ = compose_projection_inclusion p (AuxiliaryDataStructure α₀) ∧
      Indep L₀ (fun o => (W o, fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o)) ∧
      dist (w.field_map p (K.U.combine_2 N hN (Function.update AuxiliaryDataStructure α₀ L₀))) (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, preservation⟩ := stability_under_single_index_change hH
  refine ⟨max cm 1, fun c hc cF w sc g r_val σ p κ _ _ K α₀ N _ hN depth_bound_hypothesis AuxiliaryDataStructure h_decomposition_2 Δ W hW hE => ?_⟩
  have mv := preservation c (le_trans (le_max_left _ _) hc) cF w sc g r_val σ p κ K α₀
  have hY : 1 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  obtain ⟨N₁, ρ, hsN, h_s_dvd_n1, h_lt_rho, h_gamma_exists, omega1_relation, h_rep_property, h_divides, h_main_hyp_2, h_last_cond, h_lower_bound_9, obtain_tuple_elem, h_obtain_fourteenth, h_last_bound_6, h_last_component_29, hls, l_pi_bounds⟩ :=
    number_field_diophantine_approximation_bound K (le_trans (le_max_right _ _) hc) (depth_bound_hypothesis α₀) hY
  haveI : NeZero N₁ := ⟨h_main_hyp_2.1⟩
  haveI : NeZero ρ := ⟨h_last_cond.1⟩
  haveI : NeZero (N α₀ / K.Γ ^ 2) := ⟨h_lower_bound_9.1⟩
  haveI : NeZero (N₁ / K.Γ ^ 2) := ⟨Nat.pos_iff_ne_zero.1 h_rep_property⟩
  haveI theta_nonvanishing : ∀ α, NeZero (Function.update N α₀ N₁ α) := update_preserves_nezero N α₀ N₁
  have hS0 : ∀ α, K.weak_norm_condition (N α) := fun α => K.good_implies_weak_norm (depth_bound_hypothesis α)
  have hS1 : ∀ α, K.weak_norm_condition (Function.update N α₀ N₁ α) := by
    intro α
    by_cases h : α = α₀
    · subst h; rw [Function.update_self]; exact h_main_hyp_2
    · rw [Function.update_of_ne h]; exact hS0 α
  have hA1 : K.U.good_sequence_properties (Function.update N α₀ N₁) := K.weak_norm_gives_coverage hS1
  have hoff : ∀ α, α ≠ α₀ → N α = Function.update N α₀ N₁ α := fun α h => (Function.update_of_ne h _ _).symm
  have hsplit := indep_split_by_predicate α₀ h_decomposition_2
  obtain ⟨h_lo, hOu, effective_transfer_hyp⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hsplit
  obtain ⟨R₁, h_indep_action_data, surjective_exists⟩ := integer_module_rank_bound (uniform_ball w.D (N₁ / K.Γ ^ 2)) h_decomposition_2.1
  have indep_shifted_2 : Indep R₁ (pair_height_add (AuxiliaryDataStructure α₀) (proper_subtree AuxiliaryDataStructure α₀)) :=
    surjective_exists.mono (independent_family_measure.Z_independent_of_itself _) (measurable_map_cone (fun t => (t α₀, fun α : {α // α ≠ α₀} => t α))
      fun _ => rfl)
  have hasc := indep_shifted_2.shift_associativity effective_transfer_hyp
  have h_indep_27 : Indep (AuxiliaryDataStructure α₀) R₁ :=
    (indep_shifted_2.mono (independent_family_measure.Z_independent_of_itself _) (independent_family_measure.array_satisfies_property_with_shift _ _)).symm
  have indep_shifted_pair_2 : Indep (pair_height_add (AuxiliaryDataStructure α₀) R₁) (proper_subtree AuxiliaryDataStructure α₀) :=
    hasc.1.mono (measurable_map_cone (fun t => (t.2, t.1)) fun _ => rfl) (independent_family_measure.Z_independent_of_itself _)
  set X₁ : saturation_set → uniform_ball w.D N₁ := fun ω => field_combine_mod (K.Γ ^ 2) (N₁ := N₁) (AuxiliaryDataStructure α₀ ω) (R₁ ω) with hX₁
  set vanishing_on_ideal : saturation_set → uniform_ball w.D (N α₀ / K.Γ ^ 2) := fun ω => field_residual_div (K.Γ ^ 2) (N₁ := N₁) (AuxiliaryDataStructure α₀ ω) (R₁ ω) with hz_property
  obtain ⟨h_field_indep, field_indep_preserved⟩ := field_indep_preservation_with_external hsN h_s_dvd_n1 h_lo h_indep_action_data h_indep_27 indep_shifted_pair_2
  set T1 := update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X₁ with analytic_approx_3
  have proper_analytic_4 : proper_analytic_action_data fun o => ((fun α => T1 α o), vanishing_on_ideal o) :=
    independence_with_replaced_index AuxiliaryDataStructure α₀ (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_field_indep, hOu, field_indep_preserved⟩)
  have iota_sum_eq_j_pow : p.1.ι (σ • (((K.Γ ^ 2 : ℕ) : 𝓞 L))) = 0 := by
    obtain ⟨k, hk⟩ := K.h_gamma_pow
    have from_membership : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have h0 : p.1.ι (((p.1.P : ℕ) : 𝓞 L)) = 0 := RingHom.mem_ker.1 (prime_in_ker p.1.ι)
    have hP0 : (p.1.P : ℕ) ≠ 0 := p.1.P.2.ne_zero
    rw [K.frob, hk]
    simp only [prime_ideal_degree]
    rw [← pow_mul, Nat.cast_pow, map_pow, h0]
    simp [from_membership, hP0]
  have h_twisted_map_bound : probability_x (fun o => w.twisted_module_map 1 (AuxiliaryDataStructure α₀) o ≠ w.twisted_module_map 1 (T1 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.twisted_module_map 1 vanishing_on_ideal o) ≤
      sc.τ / 4 := by
    have e := coord_update_at_index_eq (w.ext_galois_basis 1) AuxiliaryDataStructure α₀ X₁
    have hp := independent_pair_counting_bound (w.ext_galois_basis 1) hsN h_s_dvd_n1 h_lo h_indep_action_data h_indep_27
    refine le_trans (le_of_eq ?_) (hp.trans h_last_bound_6)
    congr 1
    funext o
    rw [show w.twisted_module_map 1 (T1 α₀) o = inv_apply_2 (w.ext_galois_basis 1) (X₁ o) from congrFun e o]
  have dA := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T1 AuxiliaryDataStructure
    (fun α h => (update_family_off_index_heq AuxiliaryDataStructure α₀ X₁ h).symm) (N α₀ / K.Γ ^ 2) vanishing_on_ideal h_lower_bound_9 (by rw [Function.update_self]; exact obtain_tuple_elem)
    proper_analytic_4 h_decomposition_2 _ iota_sum_eq_j_pow hls h_twisted_map_bound
  obtain ⟨π, h_pi_in_stabilizer, h_irred_factor, eval_replicate_x⟩ := exists_eval_eq_repeated w.tomasking_structure w.entropy_admissible.short w.entropy_admissible.h_m0_pos_2 w.entropy_admissible.supported_by_k_only p
    (by simpa [prime_ideal_degree] using K.supported_by_k_degree)
  have hπ' : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    obtain ⟨k, hk⟩ := K.h_gamma_pow
    have from_membership : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have := eval_replicate_x (k * 2) (by omega)
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact this
  have shifted_pair_loc : Loc (pair_height_add W (pair_height_add (fun o α => AuxiliaryDataStructure α o) R₁)) := hW.pair_height_add (h_decomposition_2.1.pair_height_add h_indep_action_data.1)
  obtain ⟨is_regular_zero, surjective_2, h_surjective_3⟩ := integer_module_rank_bound (uniform_ball w.D ρ × uniform_ball w.D (N α₀ / K.Γ ^ 2)) shifted_pair_loc
  set R : saturation_set → uniform_ball w.D ρ := fun ω => (is_regular_zero ω).1 with hR
  set Z' : saturation_set → uniform_ball w.D (N α₀ / K.Γ ^ 2) := fun ω => (is_regular_zero ω).2 with hZ'
  have proper_analytic_action_9 : proper_analytic_action_data (pair_height_add R Z') := surjective_2
  obtain ⟨h_galois_scaling, h_indep_pair_iff_2, h_indep_pair_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 proper_analytic_action_9
  have h_indep_shifted : Indep R (pair_height_add W (pair_height_add (fun o α => AuxiliaryDataStructure α o) R₁)) :=
    h_surjective_3.mono (measurable_map_cone (fun t => t.1) fun _ => rfl) (independent_family_measure.Z_independent_of_itself _)
  have h_indep_shifted_pair_2 : Indep (pair_height_add (pair_height_add W (pair_height_add (fun o α => AuxiliaryDataStructure α o) R₁)) R) Z' :=
    ((show Indep (pair_height_add W (pair_height_add (fun o α => AuxiliaryDataStructure α o) R₁)) (pair_height_add R Z') from h_surjective_3.symm).shift_associativity h_indep_pair_bound_2).1
  set X₂ : saturation_set → uniform_ball w.D N₁ := fun ω => add_basis_repr_to_zmod (w.ext_galois_basis 1) (X₁ ω) (π * inv_apply_2 (w.ext_galois_basis 1) (R ω)) with hX₂
  have h_indep_subtree : Indep X₁ (proper_subtree AuxiliaryDataStructure α₀) := field_indep_preserved.mono (independent_family_measure.array_satisfies_property_with_shift _ _) (independent_family_measure.Z_independent_of_itself _)
  have q_rewrite : proper_analytic_action_data (pair_height_add X₁ (proper_subtree AuxiliaryDataStructure α₀)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨independent_family_measure.joint_valid_implies_component_valid h_field_indep, hOu, h_indep_subtree⟩
  have hQR : Indep (pair_height_add X₁ (proper_subtree AuxiliaryDataStructure α₀)) R :=
    (h_indep_shifted.mono (independent_family_measure.Z_independent_of_itself _)
      (measurable_map_cone (fun b => (field_combine_mod (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2,
        fun α : {α // α ≠ α₀} => b.2.1 α)) fun _ => rfl)).symm
  have h_shifted_action : proper_analytic_action_data (pair_height_add X₂ (proper_subtree AuxiliaryDataStructure α₀)) :=
    (Indep.apply_equiv_x q_rewrite hQR fun r => Equiv.prodCongr
      (Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis 1) N₁ (π * inv_apply_2 (w.ext_galois_basis 1) r))) (Equiv.refl _)).1
  have proper_analytic_data_4 : proper_analytic_action_data fun o => ((fun α => T1 α o), R o) :=
    independence_with_replaced_index AuxiliaryDataStructure α₀ (pairwise_indep_symm (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨q_rewrite, h_galois_scaling, hQR⟩))
  set iterated_tower_bounds := update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X₂ with iterated_tower_bounds_3
  have h_proper_analytic_13 : proper_analytic_action_data fun o α => iterated_tower_bounds α o := independence_with_restricted_family AuxiliaryDataStructure α₀ h_shifted_action
  have sigma_pi_zero : p.1.ι (σ • π) = 0 := by
    rw [K.frob, RingHom.mem_ker.1 h_pi_in_stabilizer]
    exact zero_pow p.1.P.2.ne_zero
  have h_log_house_bound_4 : Real.log (1 + NumberField.house (π : L)) ≤ sc.T ^ 2 := by
    refine le_trans (Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) ?_) l_pi_bounds
    have : NumberField.house (π : L) ≤ w.supported_by_K_only * (prime_ideal_degree p : ℕ) := by simpa [prime_ideal_degree] using h_irred_factor
    linarith
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have hB : ∀ ω j, |(((w.ext_galois_basis 1).repr (π * inv_apply_2 (w.ext_galois_basis 1) (R ω)) j : ℤ) : ℝ)| ≤
      w.supported_by_K_only * ((w.supported_by_K_only * (prime_ideal_degree p : ℕ)) * (w.supported_by_K_only * Fintype.card w.D * ρ)) := by
    intro ω j
    have h1 := (w.entropy_admissible.house 1 (π * inv_apply_2 (w.ext_galois_basis 1) (R ω))).1 j
    have h2 : NumberField.house (((π * inv_apply_2 (w.ext_galois_basis 1) (R ω) : 𝓞 L)) : L) ≤
        NumberField.house (π : L) * NumberField.house ((inv_apply_2 (w.ext_galois_basis 1) (R ω) : 𝓞 L) : L) := by
      push_cast
      exact NumberField.house_mul_le _ _
    have h3 := main_construction_data_additive_combinatorics_sieve.house_bound_by_card_times_q w 1 (R ω)
    have h_log_norm_eq : NumberField.house (π : L) ≤ w.supported_by_K_only * (prime_ideal_degree p : ℕ) := by simpa [prime_ideal_degree] using h_irred_factor
    have h4 : NumberField.house (π : L) * NumberField.house ((inv_apply_2 (w.ext_galois_basis 1) (R ω) : 𝓞 L) : L) ≤
        (w.supported_by_K_only * (prime_ideal_degree p : ℕ)) * (w.supported_by_K_only * Fintype.card w.D * ρ) :=
      mul_le_mul h_log_norm_eq h3 (NumberField.house_nonneg _) (by positivity)
    calc _ ≤ w.supported_by_K_only * NumberField.house (((π * inv_apply_2 (w.ext_galois_basis 1) (R ω) : 𝓞 L)) : L) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h4) supported_by_k_3
  have h_indep_lift : Indep X₁ fun ω => π * inv_apply_2 (w.ext_galois_basis 1) (R ω) :=
    h_indep_shifted.symm.mono (measurable_map_cone (fun b => field_combine_mod (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2) fun _ => rfl)
      (measurable_map_cone (fun r => π * inv_apply_2 (w.ext_galois_basis 1) r) fun _ => rfl)
  have prob_mismatch_bound : probability_x (fun o => w.twisted_module_map 1 (iterated_tower_bounds α₀) o ≠ w.twisted_module_map 1 (T1 α₀) o + π * w.twisted_module_map 1 R o) ≤ sc.τ / 4 := by
    have e1 := coord_update_at_index_eq (w.ext_galois_basis 1) AuxiliaryDataStructure α₀ X₁
    have e2 := coord_update_at_index_eq (w.ext_galois_basis 1) AuxiliaryDataStructure α₀ X₂
    have hp := family_update_independence.lift_carry_failure_bound (w.ext_galois_basis 1) (independent_family_measure.joint_valid_implies_component_valid h_field_indep) h_indep_lift hB
    refine le_trans (le_of_eq ?_) (hp.trans h_last_component_29)
    congr 1
    funext o
    rw [show w.twisted_module_map 1 (T1 α₀) o = inv_apply_2 (w.ext_galois_basis 1) (X₁ o) from congrFun e1 o,
      show w.twisted_module_map 1 (iterated_tower_bounds α₀) o = inv_apply_2 (w.ext_galois_basis 1) (X₂ o) from congrFun e2 o]
  have d_a_param := mv (Function.update N α₀ N₁) (Function.update N α₀ N₁) hA1 hA1 hS1 hS1 (fun α _ => rfl) T1 iterated_tower_bounds
    (fun α h => (update_family_off_index_heq AuxiliaryDataStructure α₀ X₂ h).trans (update_family_off_index_heq AuxiliaryDataStructure α₀ X₁ h).symm) ρ R h_last_cond
    (by rw [Function.update_self]; exact h_obtain_fourteenth) proper_analytic_data_4 h_proper_analytic_13 π sigma_pi_zero h_log_house_bound_4 prob_mismatch_bound
  have hNM : N α₀ = K.Γ ^ 2 * (N α₀ / K.Γ ^ 2) := (Nat.mul_div_cancel' hsN).symm
  have hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) = (((AuxiliaryDataStructure α₀ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) :=
    fun ω j => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (field_combine_mod_s_eq hsN h_s_dvd_n1 _ _ j)
  set L₀ : saturation_set → uniform_ball w.D (N α₀) := fun ω => combine_lift_construction (w.ext_galois_basis 1) π (K.Γ ^ 2) (N α₀) (X₁ ω) (R ω) (Z' ω) with l_nonneg
  have hi : Indep (fun ω => (R ω, Z' ω))
      (fun ω => ((W ω, fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α ω), AuxiliaryDataStructure α₀ ω, X₁ ω)) :=
    h_surjective_3.mono (measurable_map_cone (fun t => (t.1, t.2)) fun _ => rfl)
      (measurable_map_cone (fun b => ((b.1, fun α : {α // α ≠ α₀} => b.2.1 α), b.2.1 α₀,
        field_combine_mod (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2)) fun _ => rfl)
  obtain ⟨h_indep_pair_12, lift_independence_2⟩ := combined_lift_independence p.1.ι (w.ext_galois_basis 1) hπ' hNM h_s_dvd_n1 h_lt_rho h_lo hX proper_analytic_action_9 hE.2.1 hi hE
  have h_proper_action_10 : proper_analytic_action_data (pair_height_add L₀ (proper_subtree AuxiliaryDataStructure α₀)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_indep_pair_12, hOu, lift_independence_2.mono (independent_family_measure.Z_independent_of_itself _) (independent_family_measure.Z_satisfies_property_with_shift W _)⟩
  have h_cubic := linear_update_preserves_property AuxiliaryDataStructure α₀ h_proper_action_10
  have indep_shifted : Indep (pair_height_add X₂ (proper_subtree AuxiliaryDataStructure α₀)) Z' :=
    h_indep_shifted_pair_2.mono (measurable_map_cone (fun v => (add_basis_repr_to_zmod (w.ext_galois_basis 1) (field_combine_mod (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2)
      (π * inv_apply_2 (w.ext_galois_basis 1) v.2), fun α : {α // α ≠ α₀} => v.1.2.1 α)) fun _ => rfl) (independent_family_measure.Z_independent_of_itself _)
  have h_proper_analytic_action_9 : proper_analytic_action_data fun o => ((fun α => iterated_tower_bounds α o), Z' o) :=
    independence_with_replaced_index AuxiliaryDataStructure α₀ (pairwise_indep_symm (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_shifted_action, h_indep_pair_iff_2, indep_shifted⟩))
  have h_eq_case : Indep Z' fun ω => (X₁ ω, R ω) :=
    (h_indep_shifted_pair_2.mono (measurable_map_cone (fun v => (field_combine_mod (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2, v.2)) fun _ => rfl)
      (independent_family_measure.Z_independent_of_itself _)).symm
  have h_prob_diff_bound : probability_x (fun o => w.twisted_module_map 1 (Function.update AuxiliaryDataStructure α₀ L₀ α₀) o ≠
      w.twisted_module_map 1 (iterated_tower_bounds α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.twisted_module_map 1 Z' o) ≤ sc.τ / 4 := by
    have e2 := coord_update_at_index_eq (w.ext_galois_basis 1) AuxiliaryDataStructure α₀ X₂
    have hp := lift_disagreement_bound (w.ext_galois_basis 1) π hNM h_s_dvd_n1 h_indep_pair_iff_2 h_eq_case
    refine le_trans (le_of_eq ?_) (hp.trans h_last_bound_6)
    congr 1
    funext o
    rw [Function.update_self, show w.twisted_module_map 1 (iterated_tower_bounds α₀) o = inv_apply_2 (w.ext_galois_basis 1) (X₂ o) from congrFun e2 o]
  have discriminant_of_z := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff iterated_tower_bounds (Function.update AuxiliaryDataStructure α₀ L₀)
    (fun α h => by rw [Function.update_of_ne h]; exact (update_family_off_index_heq AuxiliaryDataStructure α₀ X₂ h).symm) (N α₀ / K.Γ ^ 2) Z' h_lower_bound_9
    (by rw [Function.update_self]; exact obtain_tuple_elem) h_proper_analytic_action_9 h_cubic _ iota_sum_eq_j_pow hls h_prob_diff_bound
  refine ⟨L₀, h_indep_pair_12, ?_, lift_independence_2, ?_⟩
  · funext o
    exact combine_lift_preserves_image p.1.ι (w.ext_galois_basis 1) hπ' hNM h_s_dvd_n1 (hX o) (R o) (Z' o)
  · have t1 := dist_triangle (w.field_map p (K.U.combine_2 N hN (Function.update AuxiliaryDataStructure α₀ L₀)))
      (w.field_map p (K.U.combine_2 (Function.update N α₀ N₁) hA1 iterated_tower_bounds)) (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure))
    have t2 := dist_triangle (w.field_map p (K.U.combine_2 (Function.update N α₀ N₁) hA1 iterated_tower_bounds))
      (w.field_map p (K.U.combine_2 (Function.update N α₀ N₁) hA1 T1)) (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure))
    rw [dist_comm] at dA
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
