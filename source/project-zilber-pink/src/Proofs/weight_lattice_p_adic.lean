import Proofs.weight_compatible_perm
import Proofs.bounded_field_degree_2
import Proofs.free_lattice_card_bounds
import Proofs.factorial_unit_property
import Proofs.p_adic_valuation_galois_chain
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : sq_matrix n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
theorem weight_lattice_existence (σ : Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (D : ℕ) => 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, bM, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, (∀ i j, (M i j).natAbs ≤ n * (n * n)) ∧ ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', fast_growing_bounds_algebraic.bounded_field_degree_framework.weight_matrix_product_bound σ, fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  have := fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_integer_matrix_predicate_at_zero bM
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (weight_dot_product_zero_implies_zero σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
variable (φ : discrete_valuation_structure_root_group_frobenius O v)
include φ
variable (γ : conjunction_prop_special_vectors_and_weights H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → compatible_subring_structure O v g j (a j))
include γ h c
omit φ γ h c
theorem p_adic_approximation_property_holds_special_vectors_and_weights : filtration_structure_module_map_teichmuller_2.p_adic_approximation_property_p_adic_valuation_galois_2_2 := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.factorial_unit_implies_H_properties
  obtain ⟨D, zero_pos_def, hD⟩ := weight_lattice_existence σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e twisted_eval_hom hp F E over_preserves_membership Λ ϱ B tor extract_witness_from_existential_bounded_field_degree_framework => ?_⟩
  subst twisted_eval_hom
  obtain ⟨-, -, -, -, W_Ex_zero_if_EE_eigen⟩ := over_preserves_membership.base
  have pr := E.laurent_quotient_is_power_series.2.2.2.2.1
  have u := distance_bound_for_approximants_probabilistic_independence_bounds E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : conjunction_prop_special_vectors_and_weights e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have set_matrix_gamma := isomorphism_property_F E γ
  have h_monomial_map := set_matrix_gamma.map F.subtype
  have δ := h_monomial_map.d.tohypothesis_structure_nonzero_weights
  have φ := monic_polynomial_eval E.laurent_quotient_is_power_series.2.1
  have twisted_coeval_term : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.matroid_isomorphism τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ def_root_group_frobenius e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := differential_order.T_has_inverses a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact def_root_group_frobenius.mul (def_root_group_frobenius.tor b) (def_root_group_frobenius.mul (h_monomial_map.d.normal_subgroup_in_torus (tor.2.2 τ i)) (def_root_group_frobenius.tor (T_map_subring (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using invertible_matrix_nonzero_column (inverse_in_group_G δ tor.1).2.1
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, diagonal_in_full_torus fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [diagonal_torus_element_root_group_frobenius, mul_diagonal, hk, prod_pow_units_single]; exact mul_inv_cancel₀ (hr _)
    rw [diagonal_torus_element_root_group_frobenius, mul_diagonal]
    exact mul_mem (al i j) (prod_pow_units_mem_subgroup (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := inverse_in_group_G δ (mul_mem tor.1 (differential_order.torus_in_group_G t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.matroid_isomorphism τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.matroid_isomorphism τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have star_pair_index := fun τ : Γ => twisted_coeval_term t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => exists_weight_compatible_perm δ (star_pair_index τ).1 (star_pair_index τ).2.choose_spec.1
  have scaling_factor_existence := fun i j => over_preserves_membership.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => perm_weight_compat_unique (inverse_in_group_G δ (star_pair_index _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (sum_bounded_by_next_growth i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := mem_torus_iff_diagonal.1 (h_monomial_map.d.tor (A := ⊤) (group_elements_satisfy_homogeneous_degree_bound δ (star_pair_index τ).1) (inverse_in_group_G δ (star_pair_index τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (lift_factorization_existence g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := matrix_eq_entrywise f (r (k i)) (k i)
        rwa [map_apply, diagonal_torus_element_root_group_frobenius, mul_diagonal, t2, map_one, one_mul, hk, prod_pow_units_single, eq_comm] at this)
      exact matrix_eq_entrywise (f.trans (by rw [diagonal_one_root_group_frobenius, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at scaling_factor_existence
  obtain ⟨g, hg⟩ : ∃ g : sq_matrix _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (scaling_factor_existence i j).1⟩, rfl⟩
  have g_at_base := main_height_and_denominator_result set_matrix_gamma F.subtype (hg ▸ mul_mem tor.1 (differential_order.torus_in_group_G t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have indicator_index : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => closure_membership_forward φ (j := j) (D := D) (inverse_in_group_G set_matrix_gamma.d.tohypothesis_structure_nonzero_weights g_at_base).2.1 fun i z => by
    obtain ⟨x, f⟩ := (scaling_factor_existence i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, indicator_index, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(W_Ex_zero_if_EE_eigen _).2 this.le, (W_Ex_zero_if_EE_eigen _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → compatible_subring_structure E.O E.v (g * e.H.nat_poly_bound_growth_bound_predicates x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, Units.val_one, mul_one]⟩
  have analytic_zeta_polynomial_dependence_result := mul_mem g_at_base (differential_order.torus_in_group_G (mem_T x E.v))
  have opaque_implication_3 := mul_mem t1 (T_map_subring F.subtype (fun _ _ => trivial) (mem_T (H := e.H) x E.v))
  have integer_null_vector_existence_result : (g * e.H.nat_poly_bound_growth_bound_predicates x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.nat_poly_bound_growth_bound_predicates x E.v = g at k_leq_R_bound analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
  refine ⟨_, opaque_implication_3, g, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := over_preserves_membership.ext τ m
    obtain ⟨existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds, -⟩ := inverse_in_group_G set_matrix_gamma.d.tohypothesis_structure_nonzero_weights analytic_zeta_polynomial_dependence_result
    have := (def_root_group_frobenius.N δ (twisted_coeval_term _ opaque_implication_3 τ' i)).2
    rw [← integer_null_vector_existence_result, inv_eq_right_inv (map_one_eq_one_congruence_adic_lifting F.subtype main_hypotheses_implication_lie_lattice_entry_bounds), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem existence_bound_lie_auxiliary (group_map_ring_hom_preserves_membership (τ : F →+* F) set_matrix_gamma.d.two (fun _ _ => trivial) analytic_zeta_polynomial_dependence_result),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [mem_normal_subring_under_map φ (isomorphism_property_O E γ) analytic_zeta_polynomial_dependence_result k_leq_R_bound bound_iterated (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (U_linearity E) this,
      mem_normal_subring_under_map φ (isomorphism_property_O E γ) analytic_zeta_polynomial_dependence_result k_leq_R_bound bound_iterated (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zeta_is_unit_special_vectors_and_weights E) (tau_scales_unit_v E) this]
  obtain ⟨y, -, f⟩ := mem_torus_iff_diagonal.1 opaque_implication_3
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * prod_pow_units y (e.H.wt j) := fun i j => (matrix_eq_entrywise (integer_null_vector_existence_result.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (W_Ex_zero_if_EE_eigen _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, prod_pow_units_at_zero_equals_one, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (extract_witness_from_existential_bounded_field_degree_framework i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.laurent_quotient_is_power_series.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have y0_in_domain_X : ∀ w, 0 < e.v.ν (prod_pow_units y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨theta_log_map, hl⟩ : ∃ theta_log_map : (Fin e.l → ℤ) →+ ℝ, ∀ w, theta_log_map w = Real.log (e.v.ν (prod_pow_units y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (prod_pow_units y w).1)) fun a b => by
    beta_reduce
    rw [prod_pow_units_add, Units.val_mul, map_mul, Real.log_mul (y0_in_domain_X a).ne' (y0_in_domain_X b).ne'], fun _ => rfl⟩
  have kappa_injective := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.laurent_quotient_is_power_series.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + theta_log_map (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (k_leq_R_bound j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (prod_pow_units y (e.H.wt j)).1 by
      rw [← indicator_index (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((W_Ex_zero_if_EE_eigen _).1 m)).trans (mul_le_mul_of_nonneg_right (extract_witness_from_existential_bounded_field_degree_framework i j) (y0_in_domain_X _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (y0_in_domain_X _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := coefficient_lower_bound_special_vectors_and_weights (β := B * ε) kappa_injective (by positivity) theta_log_map bound_iterated (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [index_three i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := weight_inverse_exists σ i
      have a1 := lo i' (wt_sum_zero_ne_zero q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast opposite_weight_coefficient_sum_nonpos φ (isomorphism_property_O E γ) analytic_zeta_polynomial_dependence_result k_leq_R_bound z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 kappa_injective.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((k_leq_R_bound j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.laurent_quotient_is_power_series.2.2.2.1, mul_comm] at this
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
