module
public import Proofs.ramification_galois_descent
public import Proofs.derivation_specialization
public import Proofs.derivation_automorphism_extension
public import Proofs.aeval_homogeneous_eval

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace chart_compatible_derivations
variable (S : number_field_setup) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem eval_bind_smul_homogeneous {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hF]

variable {S}
variable {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E} {J : AddSubgroup (S.G.pointed_stalk_hom K₀ × S.G.pointed_stalk_hom S.E)}

private theorem const_pair_in_ideal
    (left_kernel_of_one_minus_eps : ∀ (Q : S.G.pointed_stalk_hom K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.pointed_stalk_hom S.E, q.compatibility_condition_extension_data_boundedness (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.pointed_stalk_hom S.E) :
    (S.const K₀ c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.representative_satisfies_nonvanishing_condition (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)
  have hc : (S.const K₀ c).compatibility_condition_extension_data_boundedness fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)
  obtain ⟨q, hq, h_mem_15⟩ := left_kernel_of_one_minus_eps _ _ hc b hb (by simpa using hcb)
  have hq' : q.compatibility_condition_extension_data_boundedness c.1.rep := by simpa using hq
  rwa [gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext hq' (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)] at h_mem_15

private theorem pair_in_ideal_from_vanishing
    (left_kernel_of_one_minus_eps : ∀ (Q : S.G.pointed_stalk_hom K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.compatibility_condition_extension_data_boundedness (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.pointed_stalk_hom S.E, q.compatibility_condition_extension_data_boundedness (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.pointed_stalk_hom K₀} {p : S.G.pointed_stalk_hom S.E} (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ) (hp : p.compatibility_condition_extension_data_boundedness x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_mem_15⟩ := left_kernel_of_one_minus_eps Z (fun l => X l) (by simpa using morphism_evaluation_at_points) o hΛ (by simp [hxo])
  have hq' : q.compatibility_condition_extension_data_boundedness x := by simpa using hq
  rwa [gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext hq' hp] at h_mem_15

end chart_compatible_derivations

open chart_compatible_derivations in
theorem main_galois_implication_result : chart_compatible_derivations := by
  intro _ _ SL hat_predicate AC S K _ _ _ _ P _ S₀ G₀ h_regulator_bound hG₀ o e he h0
  classical
  obtain ⟨universal_product_expansion_holds, _, _, _, _, Y, hY, norm_imag_bound⟩ := h_regulator_bound.2.2.2
  have stabilizer_eq_s0 : S.stabilizer_subgroup_transcendence_setup Y = S₀ := span_eq_of_map_eq S norm_imag_bound
  have h_le_y_prime : S.structure_equivalence_section_bundle_quotient Y Y := AC S universal_product_expansion_holds universal_product_expansion_holds Y Y hY (by
    rw [stabilizer_eq_s0, ← norm_imag_bound]
    exact (S.equivalence_iff Y Y).2 fun q d _ h => h)
  obtain ⟨K₀, _, _, _, _, Z, morphism_evaluation_at_points, h_last_component_8⟩ := hG₀.2.2.2
  have stabilizer_eq_g0 : S.stabilizer_subgroup_transcendence_setup Z = G₀ := span_eq_of_map_eq S h_last_component_8
  obtain ⟨m, hm, subgroup_index_finite⟩ := number_field_setup.admissible_pair_transcendence_setup.subgroup_index_finite_torsion S hG₀
  have s_le_g : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_regulator_bound.2.2.1 m hm s hs
    exact subgroup_index_finite s' (AddSubgroup.mem_top s')
  have h_s_le_stab : S₀ ≤ S.stabilizer_subgroup_transcendence_setup Z := stabilizer_eq_g0 ▸ s_le_g
  have hloc : ∀ p, p ∈ G₀ → Z.structure_equivalence_under_substitution S.E p := fun p hp => by
    have : p ∈ S.frobenius_twisted_vector Z := by rw [h_last_component_8]; exact hp
    exact this
  have h_z_nonneg : Z.structure_equivalence_under_substitution S.E (0 : S.G.pointed_stalk_hom S.E) := hloc 0 G₀.zero_mem
  have he1 : e o = 1 := he.2.1
  have hro : Z.1.rep o ≠ 0 := gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution.ne_zero_of_equiv h_z_nonneg (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation Z) h0
    (by rw [he1]; exact one_ne_zero)
  set ζ : Fin (S.r + 1) → K₀ := fun l => Z.1.rep l / Z.1.rep o with h_zeta_def
  have hζ : Z.compatibility_condition_extension_data_boundedness ζ := by
    have := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation Z).smul (inv_ne_zero hro)
    convert this using 1
    funext l
    simp [h_zeta_def, div_eq_inv_mul]
  have h_eval_at_points : ζ o = 1 := div_self hro
  have hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := number_field_setup.is_denominator.adjoin_theta_is_top S morphism_evaluation_at_points hζ h_eval_at_points
  obtain ⟨n, Ψ, hn, h_existence_3, h_existence, h_psi_3, h_last_cond, h_main_existence, h_approx_growth⟩ := main_existence_theorem S SL Y hY h_le_y_prime Z morphism_evaluation_at_points
  have hInv : ∀ s ∈ S₀, ∀ f : K₀ ≃ₐ[S.E] K₀,
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s →
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ :=
    fun s hs f hf => automorphism_fixes_invariant_element S Y hY h_le_y_prime S₀ norm_imag_bound h_regulator_bound.2.2.1 Z morphism_evaluation_at_points h_s_le_stab Ψ h_last_cond h_main_existence h_approx_growth hs f hf
  obtain ⟨d, a, ha, h_analytic_at_zero⟩ := homogeneous_representative_exists S hgen h_eval_at_points Ψ
  obtain ⟨l₀, l0_nonvanishing, hl₀⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.representative_satisfies_nonvanishing_condition h_analytic_at_zero
  obtain ⟨g₀, hg₀, x₀, hx₀, -, h_nonvanish⟩ := nonvanishing_aeval_implies_nonvanishing_eval S hζ h_eval_at_points (ha l₀) hl₀
  have g0_in_g0 : g₀ ∈ G₀ := by rw [h_last_component_8] at hg₀; exact hg₀
  obtain ⟨τ, hτ⟩ := number_field_setup.is_denominator.exists_aut_translating S morphism_evaluation_at_points
  set σ : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨g₀, by rw [stabilizer_eq_g0]; exact g0_in_g0⟩)
  have map_homogeneous_eq : S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ g₀ := hτ _
  obtain ⟨J₀, j0_commutes_with_y, h_subgroup_pair_2, h_subgroup_pair⟩ := existence_of_additive_subgroup_pair S hζ h_eval_at_points h0 he1 h_z_nonneg
  obtain ⟨w, aeval_eq_3, hw0⟩ := add_constant_preserves_compatibility S hζ h_eval_at_points h0 he1 h_z_nonneg g₀
  have h_compat_4 := map_homogeneous_bind_compatibility S hζ (σ : K₀ →ₐ[S.E] K₀) (by rw [map_homogeneous_eq]; exact aeval_eq_3) ha h_analytic_at_zero
  rw [zero_add] at hw0
  obtain ⟨u, hu, h_tendsto_sum⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hx₀ hw0
  have h_measure_bound : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [eval_bind_smul_homogeneous S h_tendsto_sum (ha l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu) h_nonvanish
  obtain ⟨term_neg_bound, -, result_2⟩ := j0_commutes_with_y _ _ h_compat_4 l₀ l0_nonvanishing h_measure_bound
  set Φ := S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ - S.const K₀ term_neg_bound with mobius_periodicity_diff
  have phi_zero : (Φ, (0 : S.G.pointed_stalk_hom S.E)) ∈ J₀ := by
    have := J₀.sub_mem result_2 (const_pair_in_ideal j0_commutes_with_y term_neg_bound)
    rwa [Prod.mk_sub_mk, sub_self] at this
  have pair_in_j0 : (Z, (0 : S.G.pointed_stalk_hom S.E)) ∈ J₀ := pair_in_ideal_from_vanishing j0_commutes_with_y hζ h0 he.1 he1
  obtain ⟨f', h_f_exists_2, h_f'_prop⟩ := h_subgroup_pair_2 _ _ phi_zero
  obtain ⟨c, hc, hce⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h0 h_f'_prop
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (f' l).totalDegree ≤ N :=
    ⟨Finset.univ.sup fun l => (f' l).totalDegree, fun l => Finset.le_sup (f := fun l => (f' l).totalDegree) (Finset.mem_univ l)⟩
  choose F hF h_homogeneous_component using fun l => exists_homogeneous_component_matching_at_coordinate (f' l) o N (hN l)
  set f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => C c⁻¹ * F l with hf_def
  have hfh : ∀ l, (f l).IsHomogeneous N := fun l => (hF l).C_mul _
  have aeval_ratio_eq : ∀ l, aeval ζ (f l) = algebraMap S.E K₀ c⁻¹ * aeval ζ (f' l) := fun l => by
    simp only [hf_def, map_mul, aeval_C, h_homogeneous_component l K₀ ζ h_eval_at_points]
  have hfe : ∀ l, eval e (f l) = e l := fun l => by
    have h1 := h_homogeneous_component l S.E e he1
    have h2 := congrFun hce l
    change eval e (F l) = eval e (f' l) at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [hf_def, eval_mul, eval_C, h1, h2, inv_mul_cancel_left₀ hc]
  have h_factor_four : Φ.compatibility_condition_extension_data_boundedness fun l => aeval ζ (f l) := by
    have := h_f_exists_2.smul (u := algebraMap S.E K₀ c⁻¹) (by simpa using hc)
    convert this using 1
    funext l
    simp [aeval_ratio_eq l]
  have h_phi_decomp : Φ - n • Z = S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (Ψ - n • Z) +
      S.const K₀ (n • g₀) - S.const K₀ term_neg_bound := by
    rw [mobius_periodicity_diff, map_sub, map_nsmul, map_homogeneous_eq, map_nsmul (S.const K₀), smul_add]
    abel
  have section_bundle_quotient_2 : S.structure_equivalence_section_bundle_quotient Y (Φ - n • Z) := by
    rw [h_phi_decomp, derivation_dependence_iff_all_derivations S]
    intro D
    have h1 := (derivation_dependence_iff_all_derivations S).1 (equiv_preserves_relation_chart_compatible_derivations S h_existence_3 σ) D
    exact (h1.add (derivation_condition_closure.const _)).sub_2 (derivation_condition_closure.const _)
  have h_delta_nonneg : (Φ - n • Z).structure_equivalence_under_substitution S.E (0 : S.G.pointed_stalk_hom S.E) := by
    have := J₀.sub_mem phi_zero (J₀.nsmul_mem pair_in_j0 n)
    rw [Prod.smul_mk, nsmul_zero, Prod.mk_sub_mk, sub_zero] at this
    exact h_subgroup_pair _ _ this
  have subst_equiv_mem_s0 : ∀ q : S.G.pointed_stalk_hom S.E, (Φ - n • Z).structure_equivalence_under_substitution S.E q → q ∈ S₀ := fun q hq => by
    have h := hat_predicate S universal_product_expansion_holds K₀ Y (Φ - n • Z) hY section_bundle_quotient_2 q hq 0 h_delta_nonneg
    rw [sub_zero, stabilizer_eq_s0] at h
    exact h
  have hΦinv : ∀ s (hs : s ∈ S₀), S.G.map S.homogeneous
      (((τ (.ofAdd ⟨s, h_s_le_stab hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Φ = Φ := by
    intro s hs
    set mat_seq : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨s, h_s_le_stab hs⟩)
    have h_tendsto_4 : S.G.map S.homogeneous ((mat_seq : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s := hτ _
    have h_map_homogeneous_eq : S.G.map S.homogeneous ((σ.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z - S.const K₀ g₀ := by
      have h := symm_then_equiv_is_id S σ Z
      rw [map_homogeneous_eq, map_add, const_fixed_by_equiv] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((σ.trans (mat_seq.trans σ.symm) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := by
      simp only [equiv_action_composition, map_homogeneous_eq, map_add, h_tendsto_4, h_map_homogeneous_eq, map_sub, const_fixed_by_equiv]
      abel
    have h := hInv s hs _ hconj
    simp only [equiv_action_composition] at h
    have h' := congrArg (S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k)) h
    rw [map_map_symm_eq_id] at h'
    rw [mobius_periodicity_diff, map_sub, h', const_fixed_by_equiv]
  refine ⟨n, f, hn, hfe, fun p hp x hx hxo h_contradiction => ?_⟩
  have prime_int_p := hloc p hp
  obtain ⟨J, hJ1, -, modular_estimates⟩ := existence_of_additive_subgroup_pair S hζ h_eval_at_points hx hxo prime_int_p
  obtain ⟨p', hp', h_prime_witness⟩ := hJ1 Φ f h_factor_four o he.1 h_contradiction
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_nearby => ?_⟩
  · have divisibility_prop := pair_in_ideal_from_vanishing hJ1 hζ hx he.1 hxo
    have := J.sub_mem h_prime_witness (J.nsmul_mem divisibility_prop n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact subst_equiv_mem_s0 _ (modular_estimates _ _ this)
  · obtain ⟨w', h_compat_6, h_add_const_compat⟩ := add_constant_preserves_compatibility S hζ h_eval_at_points hx hxo prime_int_p s
    have h_tendsto_4 : S.G.map S.homogeneous
        (((τ (.ofAdd ⟨s, h_s_le_stab hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := hτ _
    have continuous_within_at := map_homogeneous_bind_compatibility S hζ _ (by rw [h_tendsto_4]; exact h_compat_6) hfh h_factor_four
    rw [hΦinv s hs] at continuous_within_at
    obtain ⟨v, boolean_component_weight, hvy⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hy h_add_const_compat
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => eval_bind_smul_homogeneous S hvy (hfh l)
    obtain ⟨q, hq, h_mem_15⟩ := hJ1 Φ _ continuous_within_at o he.1 (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact mul_ne_zero (pow_ne_zero _ boolean_component_weight) h_nearby)
    have h0q := J.sub_mem h_mem_15 h_prime_witness
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (triviality_from_base_field S (modular_estimates _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N boolean_component_weight))
    have h_sum_elim_eq_2 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [homogeneous_form_eval_diophantine_approximation_main_2, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N boolean_component_weight)]
    rw [← hqp, h_sum_elim_eq_2]
    exact hq'

end valuation_height_bounds_4.derivation_height_main
