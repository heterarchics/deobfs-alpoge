module
public import Proofs.injective_map_field_extension
public import Proofs.bounded_dependence_approximation
public import Proofs.subgroup_galois_existence
public import Proofs.algebraic_independence_degree
public import Proofs.homogenize_vandermonde
public import Proofs.height_bound_aeval_compose
public import Proofs.homogeneous_poly_eval
public import Proofs.derivation_dependence_chart
public import Proofs.homogeneous_vanishing_group
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem aeval_composition_law_homogeneous_vanishing_and_relations {S : number_field_setup} {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R]
    [IsScalarTower S.k S.E R] (int_to_rat_coe : Fin (S.r + 1) → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (u : Fin (S.r + 1) → R) :
    aeval u (aeval (Sum.elim X fun i => C (int_to_rat_coe i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E R (int_to_rat_coe i)) P := by
  rw [← AlgHom.restrictScalars_apply S.k, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

theorem iterated_bound_preservation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {S : number_field_setup} {g M : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) (h_vec_mul_zero_2 : g ≤ M) {q : S.G.pointed_stalk_hom S.E} {root_group_element : Fin (S.r + 1) → S.E} (hq : q.compatibility_condition_extension_data_boundedness root_group_element)
    (hxq : ∀ l, bounded_algebraic_dependence M fun _ : Unit => root_group_element l) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : e o = 1)
    (h0 : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e) (l : Fin (S.r + 1)) : bounded_algebraic_dependence (G^[2] M) fun _ : Unit => e l := by
  classical
  obtain ⟨_, ⟨-, ⟨μ, hμ0, mu_factor, mu_property_x⟩, -⟩, hL⟩ := hS
  obtain ⟨j, l', hj⟩ := S.G.complete S.E q q root_group_element root_group_element hq hq
  have hz : (q - q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim root_group_element root_group_element) (S.G.law j l) := S.G.sound S.E q q root_group_element root_group_element hq hq j l' hj
  rw [sub_self] at hz
  obtain ⟨u, hu, h_u_fourth_bound⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h0 hz
  choose qq hqb h_approx_2 using hL
  set W : Option (Fin (S.r + 1)) → S.E := fun p => Option.elim p (algebraMap S.k S.E θ) root_group_element with h_span
  have complex_sign_to_zmod2 : ∀ l, aeval (Sum.elim root_group_element root_group_element) (S.G.law j l) =
      aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) := by
    intro l
    rw [aeval_law_eq_polynomial_eval S (h_approx_2 j l), aeval_rename]
    refine congrArg (fun f => aeval f (qq j l)) (funext fun p => ?_)
    rcases p with _ | (i | i) <;> rfl
  have hW : ∀ p, bounded_algebraic_dependence M fun _ : Unit => W p := by
    rintro (_ | i)
    · refine ⟨μ, hμ0, mu_factor.mono h_vec_mul_zero_2, ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [mu_property_x, map_zero] at h1
      exact h1
    · exact hxq i
  have hB : ∀ l, bounded_height_number_field_structure M (rename (Option.map (Sum.elim id id)) (qq j l)) := fun l =>
    ((bounded_poly_closure_properties_holds _ (Option (Fin (S.r + 1))) g g (qq j l) (qq j l)).2.2.2.2.2.2.2.2.2.1 (hqb j l) _).mono h_vec_mul_zero_2
  have hlo : aeval (Sum.elim root_group_element root_group_element) (S.G.law j o) = u := by
    have := congrFun h_u_fourth_bound o
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_one] at this
    exact this
  have slope_eq_lambda : e l = aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) /
      aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) := by
    rw [← complex_sign_to_zmod2, ← complex_sign_to_zmod2, hlo]
    have := congrFun h_u_fourth_bound l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hu]
  have hB0 : aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) ≠ 0 := by rw [← complex_sign_to_zmod2, hlo]; exact hu
  rw [slope_eq_lambda]
  exact iterated_growth_rational_vandermonde hG hT W hW (hB l) (hB o) hB0

theorem existence_of_extension_field_with_structure {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (all_evals_vanish : affine_linear_polynomial G) (h_holomorphic_inv : polynomial_root_transfer_derivation_height_main G)
    (h_param_scheme : polynomial_characterization_of_relation G) (S : number_field_setup) {g : ℕ} {θ : S.k} (hA : S.good_element_transcendence_setup g θ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.pointed_stalk_hom L} {h_proof_var : Fin (S.r + 1)}
    {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))} (hδ : S.good_tuple_condition_transcendence_setup g δ h_proof_var b T)
    {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hH : S.frobenius_twisted_vector δ = H) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E}
    (he : S.ω.base_point_condition o e) (h0 : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω) (_ : IsScalarTower S.k S.E Ω)
      (Z Φ : S.G.pointed_stalk_hom Ω) (ζ : Fin (S.r + 1) → Ω) (n N : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
      (V : Finset S.E), Z.compatibility_condition_extension_data_boundedness ζ ∧ ζ o = 1 ∧ S.frobenius_twisted_vector Z = Set.univ ∧ 0 < n ∧ n ≤ G^[5] g ∧
      bounded_finset_derivation_height_main (G^[3 * n + 30] g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      (∀ l, eval e (f l) = e l) ∧ Φ.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (f l)) ∧
      S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (Φ - n • Z) ∧
      ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Z = Z + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hS : S.setup_satisfies_conditions g θ := hA.1
  have hr : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  obtain ⟨K₀, _, _, _, _, Z, orthogonal_pair_l, ζ, T₀, morphism_evaluation_at_points, h_mem_z, hgen⟩ := surj_units_and_elements S hA
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  set mapped_hom := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z with h_mapped_hom
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  have h_e_on_witt_generators : mapped_hom.compatibility_condition_extension_data_boundedness ξ := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) morphism_evaluation_at_points.2.1
  have h_frobenius_univ : S.frobenius_twisted_vector mapped_hom = Set.univ := by
    have h := S.degree_invariant_under_map (IsScalarTower.toAlgHom S.E K₀ Ω) Z
    rw [h_mem_z] at h
    exact h
  obtain ⟨n, Ψ, o', y, quadratic_form_real_part_nonnegativity, cont_diff_composed, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hinv, hy, h_psi_y, unique_derivation_implies_homogeneous_irreducibility⟩ := main_existence_theorem hG hT h_holomorphic_inv S hS morphism_evaluation_at_points h_mem_z hδ hH Ω
  set m₁ := G^[3 * n + 10] g with hm₁
  have h_represent : g ≤ m₁ := hG.le_iterate_self _ g
  have hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ hσ
    refine hinv σ 0 H.zero_mem ?_
    rw [map_zero, add_zero]
    have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_e_on_witt_generators
    have h2 : (fun l => ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) (ξ l)) = ξ := funext fun l => hσ l
    rw [h2] at h1
    exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h1 h_e_on_witt_generators
  obtain ⟨κ, _, c, d, A, -, hc, prod_in_weight_submodule, h_remaining_6, h_existence_3⟩ := main_parametrization_theorem_bounded_dependence_approximation hG hT h_param_scheme S h_represent hr morphism_evaluation_at_points Ω hy h_psi_y unique_derivation_implies_homogeneous_irreducibility hfix
  set a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => aeval (Sum.elim X fun i => C (c i)) (A l)
    with ha
  have h_analytic_at_zero : Ψ.compatibility_condition_extension_data_boundedness fun l => aeval ξ (a l) := by simpa only [ha, aeval_nested_composition] using h_existence_3
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, aeval ξ (a l₀) ≠ 0 := by
    by_contra h
    exact h_analytic_at_zero.ne_zero_of_equiv (funext fun l => not_not.1 fun h' => h ⟨l, h'⟩)
  set m₂ := G^[6] m₁ with hm₂
  have h_obtained_11 : g ≤ m₂ := h_represent.trans (hG.le_iterate_self 6 m₁)
  have hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) (A l₀) ≠ 0 := by
    intro k_nonneg
    apply hl₀
    rw [ha, aeval_nested_composition]
    have h1 : (Sum.elim ξ fun i => algebraMap S.E Ω (c i)) =
        algebraMap K₀ Ω ∘ Sum.elim ζ fun i => algebraMap S.E K₀ (c i) := by
      funext s
      rcases s with i | i
      · rfl
      · simp [IsScalarTower.algebraMap_apply S.E K₀ Ω]
    rw [h1, aeval_algebraMap_apply, k_nonneg, map_zero]
  obtain ⟨q, root_group_element, -, hq, h_approx_bound, approx_existence⟩ := main_approximation_existence_bounded_dependence_approximation hG hT all_evals_vanish S h_obtained_11 (hr.trans h_obtained_11) morphism_evaluation_at_points c hc (A l₀) (prod_in_weight_submodule l₀) hF0
  have eval_ne_zero_4 : eval root_group_element (a l₀) ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    change aeval root_group_element (aeval (Sum.elim X fun i => C (c i)) (A l₀) : MvPolynomial (Fin (S.r + 1)) S.E) ≠ 0
    rw [aeval_nested_composition]
    simpa using approx_existence
  have h_z_nonneg : mapped_hom.structure_equivalence_under_substitution S.E (0 : S.G.pointed_stalk_hom S.E) := by
    have : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector mapped_hom := by rw [h_frobenius_univ]; trivial
    exact this
  have he1 : e o = 1 := he.2.1
  have h_inr_eq_one : ξ o ≠ 0 := gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution.ne_zero_of_equiv h_z_nonneg h_e_on_witt_generators h0 (by rw [he1]; exact one_ne_zero)
  set single_index_element : Fin (S.r + 1) → Ω := (ξ o)⁻¹ • ξ with h_eval_at_points
  have h_compat_smul : mapped_hom.compatibility_condition_extension_data_boundedness single_index_element := h_e_on_witt_generators.smul (inv_ne_zero h_inr_eq_one)
  have h_single_index_eq_one : single_index_element o = 1 := by simp [h_eval_at_points, h_inr_eq_one]
  have h_compat_bounded_4 : Ψ.compatibility_condition_extension_data_boundedness fun l => aeval single_index_element (a l) := by
    have h1 : (fun l => aeval single_index_element (a l)) = ((ξ o)⁻¹ ^ d) • fun l => aeval ξ (a l) := by
      funext l
      rw [h_eval_at_points, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (h_remaining_6 l)]
      rfl
    rw [h1]
    exact h_analytic_at_zero.smul (pow_ne_zero _ (inv_ne_zero h_inr_eq_one))
  obtain ⟨j₀, i₀, sieve_bound⟩ := S.G.complete S.E (0 : S.G.pointed_stalk_hom S.E) q e root_group_element h0 hq
  set int_to_rat_coe : Fin (S.r + 1) → S.E := fun i => aeval (Sum.elim e root_group_element) (S.G.law j₀ i) with cq_ne_zero
  have h_boundedness_4 : (0 - q).compatibility_condition_extension_data_boundedness int_to_rat_coe := S.G.sound S.E (0 : S.G.pointed_stalk_hom S.E) q e root_group_element h0 hq j₀ i₀ sieve_bound
  obtain ⟨j₁, i₁, hj₁⟩ := S.G.complete S.E (0 : S.G.pointed_stalk_hom S.E) (0 - q) e int_to_rat_coe h0 h_boundedness_4
  set w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun l => aeval (Sum.elim X fun i => C (int_to_rat_coe i)) (S.G.law j₁ l) with hw
  have hwe : ∀ l, eval e (w l) = aeval (Sum.elim e int_to_rat_coe) (S.G.law j₁ l) := fun l => by
    have h := aeval_composition_law_homogeneous_vanishing_and_relations (R := S.E) int_to_rat_coe (S.G.law j₁ l) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have h_approx_2 : q.compatibility_condition_extension_data_boundedness fun l => eval e (w l) := by
    have h1 : (0 - (0 - q)).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim e int_to_rat_coe) (S.G.law j₁ l) :=
      S.G.sound S.E (0 : S.G.pointed_stalk_hom S.E) (0 - q) e int_to_rat_coe h0 h_boundedness_4 j₁ i₁ hj₁
    rw [sub_sub_cancel] at h1
    simpa only [hwe] using h1
  obtain ⟨u₀, h_u0_le_u, hwx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hq h_approx_2
  obtain ⟨h_shift_result_3, q_map_sigma_eq⟩ := automorphism_shift_by_constant S morphism_evaluation_at_points.1 morphism_evaluation_at_points.2.1 hgen h_mem_z Ω q
  have zeta_pos_x : (S.G.map S.homogeneous ((h_shift_result_3 : Ω →ₐ[S.E] Ω).restrictScalars S.k) mapped_hom).compatibility_condition_extension_data_boundedness
      fun l => aeval single_index_element (w l) := by
    rw [q_map_sigma_eq]
    have kernel_nonzero : aeval single_index_element (w i₁) ≠ 0 := fun h' =>
      hj₁ (by rw [← hwe i₁]; exact chart_compatible_derivations.eval_zero_of_aeval_zero S h_compat_smul h0 h_single_index_eq_one he1 h_z_nonneg h')
    have hc' : (S.const Ω (0 - q)).compatibility_condition_extension_data_boundedness fun i => algebraMap S.E Ω (int_to_rat_coe i) :=
      S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_boundedness_4
    have h1 : (mapped_hom - S.const Ω (0 - q)).compatibility_condition_extension_data_boundedness
        fun l => aeval (Sum.elim single_index_element fun i => algebraMap S.E Ω (int_to_rat_coe i)) (S.G.law j₁ l) :=
      S.G.sound Ω mapped_hom _ single_index_element _ h_compat_smul hc' j₁ i₁ (by rw [← aeval_composition_law_homogeneous_vanishing_and_relations]; exact kernel_nonzero)
    have h2 : mapped_hom - S.const Ω (0 - q) = mapped_hom + S.const Ω q := by rw [map_sub, map_zero]; abel
    rw [h2] at h1
    simpa only [hw, aeval_composition_law_homogeneous_vanishing_and_relations] using h1
  have h_next_bound := chart_compatible_derivations.map_homogeneous_bind_compatibility S h_compat_smul (h_shift_result_3 : Ω →ₐ[S.E] Ω) zeta_pos_x h_remaining_6 h_compat_bounded_4
  obtain ⟨J₀, j0_commutes_with_y, -, h_subgroup_pair⟩ := chart_compatible_derivations.existence_of_additive_subgroup_pair S h_compat_smul h_single_index_eq_one h0 he1 h_z_nonneg
  have h_v_ne_zero_2 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [eval_bind_smul_homogeneous hwx (h_remaining_6 l₀)]
    exact mul_ne_zero (pow_ne_zero _ h_u0_le_u) eval_ne_zero_4
  obtain ⟨term_neg_bound, h_neg_term, result_2⟩ := j0_commutes_with_y _ _ h_next_bound l₀ (hΛ l₀) h_v_ne_zero_2
  set v : Fin (S.r + 1) → S.E := fun m => eval e (bind₁ w (a m)) with boolean_component_weight
  obtain ⟨j₂, i₂, hj₂⟩ := S.G.complete S.E term_neg_bound term_neg_bound v v h_neg_term h_neg_term
  have z_decomposition : (term_neg_bound - term_neg_bound).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim v v) (S.G.law j₂ l) :=
    S.G.sound S.E term_neg_bound term_neg_bound v v h_neg_term h_neg_term j₂ i₂ hj₂
  rw [sub_self] at z_decomposition
  obtain ⟨μ₀, hμ₀, mu_exp_bound⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h0 z_decomposition
  have hv' : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e int_to_rat_coe) (S.G.law j₁ l')) c) (A m) := by
    intro m
    have h1 : v m = aeval (fun i => eval e (w i)) (a m) := by
      rw [boolean_component_weight]
      exact (aeval_bind₁ e w (a m))
    rw [h1, ha]
    simp only
    rw [aeval_nested_composition]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact hwe i
    · simp
  set W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E :=
    fun p => Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim root_group_element e)) with hW
  obtain ⟨U, b_in_k0, h_mul_vec_zero, compose_group_laws⟩ := compose_group_laws_with_degree_bound S hS h_obtained_11 (by omega) c A prod_in_weight_submodule j₀ j₁ j₂ root_group_element e int_to_rat_coe v
    (fun _ => rfl) hv' W (fun _ => rfl)
  have hinner : ∀ (R : Type) [Field R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (x : Fin (S.r + 1) → R), (fun m => aeval (Sum.elim (fun l' => aeval (Sum.elim x fun i => algebraMap S.E R (int_to_rat_coe i))
        (S.G.law j₁ l')) fun i => algebraMap S.E R (c i)) (A m)) = fun m => aeval x (bind₁ w (a m)) := by
    intro R _ _ _ _ x
    funext m
    rw [aeval_bind₁, ha]
    simp only
    rw [aeval_nested_composition]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact (aeval_composition_law_homogeneous_vanishing_and_relations int_to_rat_coe _ x).symm
    · rfl
  have h_analytic_at_5 : ∀ l, aeval (Sum.elim e W) (U l) = μ₀ * e l := by
    intro l
    have h1 := compose_group_laws S.E e l
    rw [hinner S.E e] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 := congrFun mu_exp_bound l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact h1
  obtain ⟨sequence_property_preservation, h_preservation_3, h_preservation⟩ := h_mul_vec_zero o
  have h_aeval_det : aeval W sequence_property_preservation = μ₀ := by rw [h_preservation, h_analytic_at_5 o, he1, mul_one]
  set M := G^[8] m₂ with hM
  have h_m2_mul_eq_one : m₂ ≤ M := hG.le_iterate_self 8 m₂
  have alg_dep_bounded : ∀ l, bounded_algebraic_dependence M fun _ : Unit => e l := by
    intro l
    have h := iterated_bound_preservation hG hT hS (h_obtained_11.trans (hG.le_iterate_self 6 m₂)) hq h_approx_bound he1 h0 l
    rw [← Function.iterate_add_apply] at h
    exact h
  have hWs : ∀ p, bounded_algebraic_dependence M fun _ : Unit => W p := by
    rintro (_ | (i | (i | i)))
    · obtain ⟨_, ⟨-, ⟨μ, hμ0, mu_factor, mu_property_x⟩, -⟩, -⟩ := hS
      refine ⟨μ, hμ0, mu_factor.mono (h_obtained_11.trans h_m2_mul_eq_one), ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [mu_property_x, map_zero] at h1
      exact h1
    · exact (hc i).mono h_m2_mul_eq_one
    · exact (h_approx_bound i).mono (hG.lift_iterate_monotone (by norm_num) le_rfl)
    · exact alg_dep_bounded i
  have conjunction_of_hyp : 5 * m₂ ^ 4 ≤ M := by
    have h1 : m₂ ≤ G^[1] m₂ + 2 := by have := hG.le_iterate_self 1 m₂; omega
    have h2 : 4 ≤ G^[1] m₂ + 2 := by have := hG.grows_at_least_b_plus_two m₂; simp only [Function.iterate_one]; omega
    have h3 : m₂ ^ 4 ≤ G^[2] m₂ := hG.iterate_grow_power_bound h1 h2
    have h4 : 5 ≤ G^[2] m₂ := le_trans (by norm_num) (hG.thousand_le_double_iterate m₂)
    exact (hG.entropy_subadditive h4 h3).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have hrM : S.r + 1 ≤ M := hr.trans (h_obtained_11.trans h_m2_mul_eq_one)
  obtain ⟨N, f, V₀, v_bound, h_f_property, hfh, forall_i⟩ := schwarz_lemma_main_bounded_dependence_approximation hG hT W hWs U (fun l => (b_in_k0 l).mono conjunction_of_hyp) hrM
    (h_preservation_3.mono conjunction_of_hyp) (by rw [h_aeval_det]; exact hμ₀) o
  have hfe : ∀ l, eval e (f l) = e l := by
    intro l
    have h := forall_i S.E e he1 l
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : eval e (f l) = (aeval W sequence_property_preservation)⁻¹ * aeval (Sum.elim e W) (U l) := h
    rw [h', h_aeval_det, h_analytic_at_5 l, inv_mul_cancel_left₀ hμ₀]
  set Φ := S.G.map S.homogeneous ((h_shift_result_3 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - S.const Ω term_neg_bound with hΦ
  have h_compat_extension : (S.const Ω term_neg_bound).compatibility_condition_extension_data_boundedness fun m => algebraMap S.E Ω (v m) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_neg_term
  have h_aeval_eq_9 : ∀ l, aeval (Sum.elim single_index_element fun p => algebraMap S.E Ω (W p)) (U l) =
      aeval (Sum.elim (fun m => aeval single_index_element (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
    intro l
    have h := compose_group_laws Ω single_index_element l
    rw [hinner Ω single_index_element] at h
    exact h
  have hUo : aeval (Sum.elim single_index_element fun p => algebraMap S.E Ω (W p)) (U o) ≠ 0 := by
    intro h'
    have h'' : aeval single_index_element (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) = 0 := by
      rw [aeval_nested_composition]
      exact h'
    have h2 := chart_compatible_derivations.eval_zero_of_aeval_zero S h_compat_smul h0 h_single_index_eq_one he1 h_z_nonneg h''
    have h3 : eval e (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) =
        aeval (Sum.elim e W) (U o) := by
      have := aeval_nested_composition (K := S.E) W (U o) e
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [h3, h_analytic_at_5 o, he1, mul_one] at h2
    exact hμ₀ h2
  have prop_2 : Φ.compatibility_condition_extension_data_boundedness fun l =>
      aeval (Sum.elim (fun m => aeval single_index_element (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) :=
    S.G.sound Ω _ _ _ _ h_next_bound h_compat_extension j₂ o (by rw [← h_aeval_eq_9]; exact hUo)
  have h_factor_four : Φ.compatibility_condition_extension_data_boundedness fun l => aeval single_index_element (f l) := by
    have h1 : (fun l => aeval single_index_element (f l)) = (algebraMap S.E Ω μ₀)⁻¹ • fun l =>
        aeval (Sum.elim (fun m => aeval single_index_element (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
      funext l
      rw [forall_i Ω single_index_element h_single_index_eq_one l, h_aeval_det, map_inv₀, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact h_aeval_eq_9 l
    rw [h1]
    exact prop_2.smul (inv_ne_zero ((map_ne_zero _).2 hμ₀))
  have h_homog_preserved := homogeneous_membership_preserved_under_alg_equiv S (H : Set (S.G.pointed_stalk_hom S.E)) (h_shift_result_3 : Ω →ₐ[S.E] Ω) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_map_eq_6 : S.G.map S.homogeneous ((h_shift_result_3 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • mapped_hom - Ψ) =
      n • mapped_hom + n • S.const Ω q - S.G.map S.homogeneous ((h_shift_result_3 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ := by
    rw [map_sub, map_nsmul, q_map_sigma_eq, smul_add]
  set X₁ := S.G.map S.homogeneous ((h_shift_result_3 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - n • mapped_hom - n • S.const Ω q with hX₁
  have h_vanishing_setup_2 : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) X₁ := by
    have h1 := galois_valuation_approximation_2.homogeneous_vanishing_group_elements.relation_sub_closed S H
      (const_in_relation_set S (H : Set (S.G.pointed_stalk_hom S.E)) (K := Ω) H.zero_mem) h_homog_preserved
    have h2 : S.const Ω 0 - S.G.map S.homogeneous ((h_shift_result_3 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • mapped_hom - Ψ) = X₁ := by
      rw [h_map_eq_6, map_zero, hX₁]
      abel
    rwa [h2] at h1
  have divisibility_prop := pair_in_ideal_from_vanishing j0_commutes_with_y h_compat_smul h0 (hΛ o) he1
  have h_extra_54 := const_pair_in_ideal j0_commutes_with_y q
  have hJX : (X₁, term_neg_bound - n • q) ∈ J₀ := by
    have := J₀.sub_mem (J₀.sub_mem result_2 (J₀.nsmul_mem divisibility_prop n)) (J₀.nsmul_mem h_extra_54 n)
    simpa [Prod.smul_mk, Prod.mk_sub_mk, hX₁] using this
  have hmem : term_neg_bound - n • q ∈ H := divisibility_implies_add_subgroup_membership hH h_vanishing_setup_2 (h_subgroup_pair _ _ hJX)
  have vanishing_condition : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (Φ - n • mapped_hom) := by
    have h1 := galois_valuation_approximation_2.homogeneous_vanishing_group_elements.relation_sub_closed S H h_vanishing_setup_2
      (const_in_relation_set S (H : Set (S.G.pointed_stalk_hom S.E)) (K := Ω) hmem)
    have h2 : X₁ - S.const Ω (term_neg_bound - n • q) = Φ - n • mapped_hom := by
      rw [hX₁, hΦ, map_sub, map_nsmul]
      abel
    rwa [h2] at h1
  have hinv' : ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω,
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) mapped_hom = mapped_hom + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
    intro s hs
    obtain ⟨σs, bounded_dependence_10⟩ := automorphism_shift_by_constant S morphism_evaluation_at_points.1 morphism_evaluation_at_points.2.1 hgen h_mem_z Ω s
    refine ⟨σs, bounded_dependence_10, ?_⟩
    have map_restrict_eq_sub_const : S.G.map S.homogeneous ((h_shift_result_3.symm : Ω →ₐ[S.E] Ω).restrictScalars S.k) mapped_hom = mapped_hom - S.const Ω q := by
      have h := chart_compatible_derivations.symm_then_equiv_is_id S h_shift_result_3 mapped_hom
      rw [q_map_sigma_eq, map_add, chart_compatible_derivations.const_fixed_by_equiv] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((h_shift_result_3.trans (σs.trans h_shift_result_3.symm) : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k) mapped_hom = mapped_hom + S.const Ω s := by
      rw [chart_compatible_derivations.equiv_action_composition, q_map_sigma_eq, chart_compatible_derivations.equiv_action_composition, map_add, bounded_dependence_10, chart_compatible_derivations.const_fixed_by_equiv, map_add,
        map_add, map_restrict_eq_sub_const, chart_compatible_derivations.const_fixed_by_equiv, chart_compatible_derivations.const_fixed_by_equiv]
      abel
    have h := hinv _ s hs hconj
    simp only [chart_compatible_derivations.equiv_action_composition] at h
    have h' := congrArg (S.G.map S.homogeneous ((h_shift_result_3 : Ω →ₐ[S.E] Ω).restrictScalars S.k)) h
    rw [chart_compatible_derivations.map_map_symm_eq_id] at h'
    rw [hΦ, map_sub, h', chart_compatible_derivations.const_fixed_by_equiv]
  have h_diff_on_entries : bounded_finset_derivation_height_main M (Finset.univ.image e) := by
    refine ⟨(Finset.card_image_le.trans (by simp)).trans hrM, fun t ht => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact alg_dep_bounded l
  have deriv_u_eq_one := v_bound.stab_union h_diff_on_entries
  have hbound : G^[3] M + M ≤ G^[3 * n + 30] g := by
    have h1 : G^[3] M + M ≤ G^[4] M := hG.c_plus_8_le_C le_rfl (hG.le_iterate_self 3 M)
    have h2 : G^[4] M = G^[4 + (8 + (6 + (3 * n + 10)))] g := by
      simp only [hM, hm₂, hm₁, Function.iterate_add_apply]
    rw [h2] at h1
    exact h1.trans (hG.lift_iterate_monotone (by omega) le_rfl)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, mapped_hom, Φ, single_index_element, n, N, f,
    V₀ ∪ Finset.univ.image e, h_compat_smul, h_single_index_eq_one, h_frobenius_univ, quadratic_form_real_part_nonnegativity, cont_diff_composed, deriv_u_eq_one.mono hbound, fun l =>
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)),
        fun α => Finset.mem_union_left _ (h_f_property l α)⟩, hfh, hfe, h_factor_four, vanishing_condition, hinv'⟩

end valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
