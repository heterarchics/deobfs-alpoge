import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds
import Proofs.permutation_action_renaming

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.probabilistic_independence_bounds
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.scale_params (canonical_choice)

namespace extension_with_disjoint_dependence

private theorem norm_scaled_by_sqrt_two {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    kernel_induced_distance S (sum_elim_coeff a a) 0 = √2 * kernel_induced_distance S a 0 := by
  unfold kernel_induced_distance atom_collection
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_elim_coeff, vandermonde_moment_matrix]
  ring

private theorem loc_zero_for_finite_type_family {τ : Type} [Fintype τ] (Z : τ → integer_valued_function) : twisted_all_steps_in_complement Z Z 0 := by
  simp [twisted_all_steps_in_complement, probabilistic_independence_bounds.probability_x]

private theorem property_closed_under_pairing {A : masking_structure} {𝒜 𝒜' σ σ' : Type} (P : A.pair_type_of_A_F) (w : σ → 𝒜 → A.computable_with_exp_bound)
    (w' : σ' → 𝒜' → A.computable_with_exp_bound) (hw : matrix_nonsingularity_mod_p P w) (hw' : matrix_nonsingularity_mod_p P w') : matrix_nonsingularity_mod_p P (sum_elim_weight w w') := by
  unfold matrix_nonsingularity_mod_p base_change_fiber_data at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ))
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, sum_elim_weight]

private theorem sum_inr_decomposition {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => bilinear_extension_sum w α ∘ Sum.inr) =
      sum_elim_weight (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl

private theorem inr_compose_eq {A : masking_structure} {𝒮 𝒜 σ : Type} (P : A.pair_type_of_A_F) (w : σ → 𝒮 ⊕ 𝒜 → A.computable_with_exp_bound)
    (h : matrix_nonsingularity_mod_p P fun α => w α ∘ Sum.inr) : matrix_nonsingularity_mod_p P fun α => bilinear_extension_sum w α ∘ Sum.inr := by
  rw [sum_inr_decomposition]
  exact property_closed_under_pairing P _ _ h h

private theorem of_inr_implies_full {A : masking_structure} {𝒮 𝒜 σ : Type} (P : A.pair_type_of_A_F) (w : σ → 𝒮 ⊕ 𝒜 → A.computable_with_exp_bound)
    (h : matrix_nonsingularity_mod_p P fun α => w α ∘ Sum.inr) : matrix_nonsingularity_mod_p P (bilinear_extension_sum w) := by
  have h2 := inr_compose_eq P w h
  unfold matrix_nonsingularity_mod_p base_change_fiber_data at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ)) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2

private theorem inl_elim {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    compatible_weight_transfer (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (bilinear_extension_sum w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [submodule_2, Fintype.sum_sum_type, bilinear_extension_sum]

private theorem inr_elim {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    compatible_weight_transfer (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (bilinear_extension_sum w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [submodule_2, Fintype.sum_sum_type, bilinear_extension_sum]

end extension_with_disjoint_dependence

theorem instance_main_estimates_and_descent_5 : prop_n_main_estimates_and_descent := by
  intro embedding_bounds_implies_sieve_2 transfer embedding_exists_alias_2 approx_implies_alias key_implies_structure_holds A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    morphism_evaluation_at_points complex_structure_sq zero_set_exists h_depends_on_3 h_extra_hypothesis_7 hy hc
  obtain ⟨good_seq_witness, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, h_indep_transform, h_axiom_component, -, -, h_axiom_2, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  obtain ⟨V, I'', h_membership_3, hV⟩ := h_indep_transform (I₀ ∪ I) z
  have not_indep_x : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    rintro (s | α)
    · exact (zero_set_exists s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (h_depends_on_3 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_trans_basis : transcendence_basis_structure (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := h_axiom_component (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV h_membership_3 (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) not_indep_x morphism_evaluation_at_points (fun _ => le_rfl)
      (by simp [probability_x])
    have h2 : transcendence_basis_structure (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : transcendence_basis_structure Z z 0 := hComp _ _ _ morphism_evaluation_at_points Function.Embedding.inr
  obtain ⟨g, h_aeval_eq_20, hoff⟩ := h_axiom_2 Z V (I ∪ I'') 0
    (fun α => (h_depends_on_3 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have ideal_comap_eq_4 : Disjoint I₀ (I ∪ I'') :=
    Finset.disjoint_union_right.2 ⟨complex_structure_sq, h_membership_3.mono_left Finset.subset_union_left⟩
  have h_weyl_norm : is_fixed_by_group_element I₀ g :=
    probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_20 ideal_comap_eq_4.symm (probabilistic_independence_bounds.independent_family_measure.reindex_depends_on I₀)
  have transition_matrix_existence : ∀ s, loc_rename g (Z₀ s) = Z₀ s := fun s => probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_20 ideal_comap_eq_4.symm (zero_set_exists s)
  have depends_on_union : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    rintro (α | α)
    · exact (h_depends_on_3 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have local_transfer : ∀ {τ : Type} [Fintype τ] (X : τ → integer_valued_function), transformed_process 1 X = X :=
    fun X => funext fun _ => probabilistic_independence_bounds.kernel_distance_bounds.action_one_id _
  have hQ : c ≤ K.Q ^ 200 := by
    have h_div_le_self : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)
    omega
  have f_is_additive := key_implies_structure_holds K hK
  have h_good_seq_witness : K.good_sequence_condition_witness_weighted_valuation c (g • y) := (f_is_additive.mv g y good_seq_witness.1).2.2.1 c good_seq_witness
  have ht := transfer K.S y (g • y) (f_is_additive.low c y good_seq_witness hQ) (f_is_additive.low c (g • y) h_good_seq_witness hQ)
  refine ⟨g, V, I ∪ I'', h_weyl_norm, ideal_comap_eq_4, depends_on_union, fun P => extension_with_disjoint_dependence.inr_compose_eq P w (h_extra_hypothesis_7 P), h_trans_basis, ⟨?_, ?_⟩,
    extension_with_disjoint_dependence.norm_scaled_by_sqrt_two K.S a⟩
  · have h := f_is_additive.box c c y (g • y) good_seq_witness h_good_seq_witness (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (embedding_bounds_implies_sieve_2 K.S).mono ((embedding_bounds_implies_sieve_2 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.twelve_times_sum_over_eta_le_mu, hK.mu_one_nonneg_parameter_bounds_inequalities]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := extension_with_disjoint_dependence.of_inr_implies_full P w (h_extra_hypothesis_7 P)
      have mk := approx_implies_alias K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.approx_with_error_bound P (Sum.elim Z₀ (Sum.elim Z V)) (bilinear_extension_sum w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : canonical_choice (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 morphism_evaluation_at_points.1
          (by rw [local_transfer, happ]; exact extension_with_disjoint_dependence.loc_zero_for_finite_type_family _) (extension_with_disjoint_dependence.inl_elim w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.approx_with_error_bound P (Sum.elim Z₀ (Sum.elim Z V)) (bilinear_extension_sum w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have h_y_bound_2 : twisted_all_steps_in_complement (transformed_process g (Sum.elim Z₀ Z))
            (canonical_choice (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have homogeneous_form_eval_diophantine_approximation_main_2 : (fun ω => ∃ β, transformed_process g (Sum.elim Z₀ Z) β ω ≠
              canonical_choice (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, transformed_process g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (transition_matrix_existence s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold twisted_all_steps_in_complement
          rw [homogeneous_form_eval_diophantine_approximation_main_2]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 morphism_evaluation_at_points.1 h_y_bound_2 (extension_with_disjoint_dependence.inr_elim w)
        simpa only [sub_zero] using this
      have hL : K.S.approx_with_error_bound P (Sum.elim Z₀ (Sum.elim Z V)) (bilinear_extension_sum w)
          (sum_elim_coeff a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((embedding_exists_alias_2 K.S P (bilinear_extension_sum w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.approx_with_error_bound P (Sum.elim Z₀ (Sum.elim Z V)) (bilinear_extension_sum w)
          (sum_elim_coeff (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((embedding_exists_alias_2 K.S P (bilinear_extension_sum w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (approx_implies_alias K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.sqrt_eight_lambda_eta hR' hd
      have hw : sum_elim_coeff a (0 : σ × Fin n → ℝ≥0) + sum_elim_coeff 0 a = sum_elim_coeff a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [sum_elim_coeff]
      rw [hw] at hsum
      exact (approx_implies_alias K.S P _ _ _ _ _ _ hP hsum).of_target _ _ _
        (by rw [dist_self]; linarith [hK.measurable_matrix_transpose_bound_by_one]) le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
