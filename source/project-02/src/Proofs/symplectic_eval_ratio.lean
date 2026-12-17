module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.prop_main_implication_group3
open MvPolynomial gluing_data_structure_derivation_height_main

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

theorem ratio_invariance_under_galois_action (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.pointed_stalk_hom K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) (h_inr_eq_one : ξ o = 1) {s : S.G.pointed_stalk_hom S.E}
    (τ : K →ₐ[S.E] K) (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s)
    {a b : MvPolynomial (Fin (S.r + 1)) S.E} (hab : τ (aeval ξ a / aeval ξ b) = aeval ξ a / aeval ξ b)
    {p : S.G.pointed_stalk_hom S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.compatibility_condition_extension_data_boundedness x)
    (hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → eval x q = 0) (hy : (p + s).compatibility_condition_extension_data_boundedness y)
    (hyo : y o = 1) (hbx : eval x b ≠ 0) (hby : eval y b ≠ 0) :
    eval x a / eval x b = eval y a / eval y b := by
  classical
  have h_kahler_eq : aeval ξ b ≠ 0 := fun h => hbx (hrel b h)
  have hxo : x o = 1 := by
    have h := hrel (X o - 1) (by simp [h_inr_eq_one])
    simpa [sub_eq_zero] using h
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) ξ x fun q hq => hrel q hq
  obtain ⟨J, left_kernel_of_one_minus_eps, hc⟩ := S.nonvanishing_extension_lemma A.val Subtype.val_injective φ
  let xi_in_closure : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_phi_eq_alpha : (fun l => φ (xi_in_closure l)) = x := funext hφ
  have hPp : (P, p) ∈ J := (left_kernel_of_one_minus_eps P p).2 ⟨xi_in_closure, h_boundedness_2, by rw [h_phi_eq_alpha]; exact hp⟩
  have hconst : S.const S.E s = s :=
    (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation s)).ext (by simpa using pointed_stalk_hom.representative_satisfies_representative_relation s)
  have hs : (P + S.const K s, p + s) ∈ J := by
    have h := J.add_mem hPp (hc s)
    rwa [Prod.mk_add_mk, hconst] at h
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ := (left_kernel_of_one_minus_eps _ _).1 hs
  have h_boundedness : (P + S.const K s).compatibility_condition_extension_data_boundedness fun l => τ (ξ l) := by
    rw [← hτ]; exact S.G.base_change_map_ideal_hom_spec S.homogeneous (τ.restrictScalars S.k) h_boundedness_2
  obtain ⟨u, hu, hzu⟩ := h_boundedness.kernel_eq_image_pi_smul coordinate_satisfies_H
  obtain ⟨v, frame_derivative_formula, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hy.kernel_eq_image_pi_smul hz2
  have comm_cond : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval (fun l => τ (ξ l)) q = τ (aeval ξ q) :=
    fun q => (comp_aeval_apply ξ τ q).symm
  have alg_indep_result : aeval (fun l => τ (ξ l)) b ≠ 0 := by
    rw [comm_cond]; exact (map_ne_zero τ).2 h_kahler_eq
  have hK : aeval ξ a * aeval (fun l => τ (ξ l)) b = aeval (fun l => τ (ξ l)) a * aeval ξ b := by
    rw [map_div₀, ← comm_cond, ← comm_cond, div_eq_div_iff alg_indep_result h_kahler_eq] at hab
    rw [hab]
  obtain ⟨a', h_homogeneous, ha'⟩ := exists_homogeneous_component_matching_at_coordinate a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', reduce_poly_identity, hb'⟩ := exists_homogeneous_component_matching_at_coordinate b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  have tau_in_identities : τ (ξ o) = 1 := by rw [h_inr_eq_one, map_one]
  have hA : aeval xi_in_closure a' * aeval z b' - aeval z a' * aeval xi_in_closure b' = 0 := by
    apply Subtype.val_injective
    have e1 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
        ((aeval w q : A) : K) = aeval (fun l => A.val (w l)) q := fun w q => comp_aeval_apply w A.val q
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero, e1]
    have h_in_or_inv : (fun l => A.val (xi_in_closure l)) = ξ := rfl
    rw [h_in_or_inv, hzu, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds reduce_poly_identity, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_homogeneous,
      ha' K ξ h_inr_eq_one, hb' K ξ h_inr_eq_one, ha' K _ tau_in_identities, hb' K _ tau_in_identities]
    linear_combination u ^ max a.totalDegree b.totalDegree * hK
  have hE := congrArg φ hA
  have e2 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      φ (aeval w q) = aeval (fun l => φ (w l)) q := fun w q => comp_aeval_apply w φ q
  rw [map_sub, map_mul, map_mul, map_zero, e2, e2, e2, e2, h_phi_eq_alpha, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds reduce_poly_identity,
    aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_homogeneous, ha' S.E x hxo, hb' S.E x hxo, ha' S.E y hyo, hb' S.E y hyo] at hE
  have h_weight_cond_2 : v ^ max a.totalDegree b.totalDegree ≠ 0 := pow_ne_zero _ frame_derivative_formula
  rw [div_eq_div_iff hbx hby]
  apply mul_left_cancel₀ h_weight_cond_2
  change v ^ _ * (aeval x a * aeval y b) = v ^ _ * (aeval y a * aeval x b)
  linear_combination hE

end valuation_height_bounds_3.derivation_height_main.prop_main_implication_group3
