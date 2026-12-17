import Proofs.homogeneous_variety_dim
import Proofs.polynomial_growth_subring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.eigenvalue_lattice_bounds
open Matrix MvPolynomial almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

theorem p_adic_norm_formula : condition_implies_main := fun lv ho nu D M κ _ θ 𝒯 _ _ bs Λ w ⟨le, proper_subgroup_existence⟩ => by
  classical
  obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := bs.full
  have K := (nu D).2 (D.tag_of M) fun _ v => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv v)
  have := Fintype.ofFinite (D.tag_of M ⧸ Λ.subgroupOf (D.tag_of M))
  refine ⟨w * Fintype.card (D.tag_of M ⧸ Λ.subgroupOf (D.tag_of M)), fun ι _ u h => ?_⟩
  let sl := fun i (γ : D.tag_of M) => automorphic_forms.integer_matrix_properties.twisted_coeval_term (fun γ : D.tag_of M => multiplicative_action_instance γ.1) (fun γ => D.twisted_determinant (integer_cast_bound_at_level D γ.1)) w (u i) γ
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl i γ (multiplicative_action_instance δ.1 y) = D.twisted_determinant (integer_cast_bound_at_level D δ.1) y ^ w * sl i (γ * δ) y := fun i γ δ y v => by
    simp only [sl, automorphic_forms.integer_matrix_properties.twisted_coeval_term]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.twisted_determinant _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.nonvanishing_of_jacobian δ v))]
  have s0 : ∀ i (s : D.tag_of M), s.1 ∈ Λ → ∀ y ∈ D.X, sl i s y = u i y := fun i s t y v =>
    (div_eq_iff (pow_ne_zero _ (K.nonvanishing_of_jacobian s v))).2 (((h i).2 s.1 t y v).trans (mul_comm _ _))
  have s2 : ∀ i (γ : D.tag_of M), ∀ y ∈ D.X, sl i (γ : _ ⧸ Λ.subgroupOf (D.tag_of M)).out⁻¹ y = sl i γ⁻¹ y := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.tag_of M)) γ
    refine mul_left_cancel₀ (pow_ne_zero w (K.nonvanishing_of_jacobian γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have cancellation_mod_three : ∀ i γ, sl i γ ∈ product_height D := fun i γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (compose_group_action_preserves_subring ho (gamma_in_level3_implies_L_property lv γ.2) (h i).1) (pow_mem (membership_in_function_space (k := 1) nu (inverse_of_nonvanishing_diff ((ho D).1 _) fun y v => K.nonvanishing_of_jacobian γ v)
      (matrix_bounded_iff_entrywise.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.teichm_ller_lift γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.nonvanishing_of_jacobian γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) w)
    rwa [inv_pow] at this
  let R : MvPolynomial ι (product_height D) := ∏ q : _ ⧸ Λ.subgroupOf (D.tag_of M), (∑ i, X i * C ⟨_, cancellation_mod_three i q.out⁻¹⟩) ^ k
  let ev := fun y => (Pi.evalRingHom (fun _ => ℂ) y).comp (product_height D).subtype
  have r : ∀ y, map (ev y) R = ∏ q : _ ⧸ Λ.subgroupOf (D.tag_of M), (∑ i, X i * C (sl i q.out⁻¹ y)) ^ k := fun y => by
    simp only [R, map_prod, map_pow, map_sum, map_mul, map_X, map_C]; rfl
  choose Q q_bracket_bound pm_identity using fun m => (triple_y_one_one_y_inv (w * Fintype.card (D.tag_of M ⧸ Λ.subgroupOf (D.tag_of M))) (R.coeff m).1).1 ⟨(R.coeff m).2, fun δ t y v => by
    refine (coeff_map (ev _) R m).symm.trans (Eq.trans (congrArg (fun p : MvPolynomial ι ℂ => p.coeff m) ?_) ((coeff_C_mul ..).trans (congrArg _ (coeff_map (ev y) R m))))
    rw [r, r, mul_left_comm, pow_mul, pow_mul, map_pow, map_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : D.tag_of M)) _ _ fun q => ?_
    rw [← mul_pow, Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine congrArg (· ^ k) (Finset.sum_congr rfl fun i _ => ?_)
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, map_mul, mul_left_comm]
    rfl⟩
  have c : ∀ m, (∑ m ∈ R.support, monomial m (Q m)).coeff m = if m ∈ R.support then Q m else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨∑ m ∈ R.support, monomial m (Q m), fun m => ?_, fun a y v => ?_⟩
  · rw [c]; split_ifs; exacts [q_bracket_bound m, isHomogeneous_zero ..]
  rw [show map (eval (θ y)) _ = map (ev y) R from MvPolynomial.ext _ _ fun m => by
    rw [coeff_map, coeff_map, c]
    split_ifs with o
    exacts [(pm_identity m y v).symm, by rw [notMem_support_iff.1 o, map_zero, map_zero]], r]
  simp only [map_prod, map_pow, map_sum, map_mul, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff kappa_injective.ne']
  have z : ∀ γ : D.tag_of M, ∑ i, a i * sl i γ y = 0 ↔ ∑ i, a i * u i (multiplicative_action_instance γ.1 y) = 0 := fun γ => by
    simp only [sl, automorphic_forms.integer_matrix_properties.twisted_coeval_term, ← mul_div_assoc, ← Finset.sum_div, div_eq_zero_iff, pow_ne_zero w (K.nonvanishing_of_jacobian γ v), or_false]
  exact ⟨fun ⟨q, e⟩ => ⟨_, q.out⁻¹.2, (z _).1 e⟩, fun ⟨γ, t, e⟩ => ⟨(⟨γ, t⟩⁻¹ : D.tag_of M), by
    simp only [s2 _ _ y v, inv_inv]; exact (z ⟨γ, t⟩).2 e⟩⟩

end almost_complex_lattice_automorphic.derivation_basis_structure.eigenvalue_lattice_bounds
