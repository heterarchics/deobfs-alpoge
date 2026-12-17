import Proofs.ackermann_tower_properties
import Proofs.independence_tower_height
import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.Z
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z MvPolynomial
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
variable {j t R s : ℕ} {F : ℕ → ℕ} {κ ι : Type} {η y : κ → ℂ} {I : Fin s → κ}
theorem a_k_r_le_f_r_small_k (g : fast_growing_structure F) (t : ℕ) {k : ℕ} (j R : ℕ) (h : k ≤ 9 * t := by omega) : A k (F^[j] R) ≤ F^[t + j] R :=
  (K.infl_bound_via_A g h _).trans_eq (Function.iterate_add_apply F t j R).symm
theorem vanishing_on_algebraic_independent_set (h : y ∈ local_index_type η) (Q : MvPolynomial κ ℤ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap ℚ] at e ⊢; exact zariski_closure_rational_polynomial_vanishing h _ e
theorem option_eval_split {K S : Type} [CommRing S] [CommRing K] [Algebra S K] (x : κ → K) (c : κ) (Q : MvPolynomial (Option (Fin s)) S) :
    aeval x (rename (fun o : Option (Fin s) => o.elim c I) Q) = aeval (fun o : Option _ => o.elim (x c) (x ∘ I)) Q :=
  (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
theorem main_hypothesis_bundle_derivation_property_equivalence.ext_galois_basis (h : main_hypothesis_bundle_derivation_property_equivalence R η I) : analytic_set_structure η I := ⟨h.1, fun c => by_contra fun t => (h.2 c).elim fun Q q => q.2.2 (by
  rw [map_injective _ (algebraMap ℤ ℚ).injective_int ((algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨h.1, t⟩) _
    ((aeval_map_algebraMap ℚ _ Q).trans q.2.1)).trans (map_zero _).symm), map_zero, map_zero])⟩
theorem main_hypothesis_bundle_derivation_property_equivalence.of_exists_and_bound (h : main_hypothesis_bundle_derivation_property_equivalence R η I) (e : coefficient_vanishing_ideal algebraic_closure_Q_in_C y = coefficient_vanishing_ideal algebraic_closure_Q_in_C η) : main_hypothesis_bundle_derivation_property_equivalence R y I := by
  have a : y ∈ local_index_type η := by rw [local_index_type, ← e]; exact eta_in_zariski_closure
  have b : η ∈ local_index_type y := by rw [local_index_type, e]; exact eta_in_zariski_closure
  exact ⟨algebraicIndependent_iff.2 fun Q q => algebraicIndependent_iff.1 h.1 Q (zariski_closure_rational_polynomial_vanishing (zariski_closure_composition I b) Q q), fun c => (h.2 c).imp fun Q q =>
    ⟨q.1, (option_eval_split y c Q).symm.trans (vanishing_on_algebraic_independent_set a _ ((option_eval_split η c Q).trans q.2.1)),
      fun u => q.2.2 ((option_eval_split η c _).symm.trans (vanishing_on_algebraic_independent_set b _ ((option_eval_split y c _).trans u)))⟩⟩
theorem infl_s_le_iterate [Fintype κ] (h : AlgebraicIndependent ℚ (η ∘ I)) : s ≤ Fintype.card κ :=
  (Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective I (.of_comp h.injective))
theorem field_aut_fixes_opaque_class (τ : ℂ ≃+* ℂ) (h : ∀ a ∈ algebraic_closure_Q_in_C, τ a = a) : coefficient_vanishing_ideal algebraic_closure_Q_in_C (τ ∘ η) = coefficient_vanishing_ideal algebraic_closure_Q_in_C η := by
  have e : ∀ Q : MvPolynomial κ algebraic_closure_Q_in_C, aeval (τ ∘ η) Q = τ (aeval η Q) := fun Q =>
    (comp_aeval_apply η ({ τ.toRingHom with commutes' := fun a => h a a.2 } : ℂ →ₐ[algebraic_closure_Q_in_C] ℂ) Q).symm
  exact rel_scaled_via_approx (zariski_closure_membership_iff.2 fun Q q => by rw [e, q, map_zero]) (zariski_closure_membership_iff.2 fun Q q => τ.injective (by rw [← e, q, map_zero]))
theorem independence_equiv_under_embedding {k : IntermediateField ℚ ℂ} {x : κ → k} : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Indep x R ↔ matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Indep (fun c => (x c : ℂ)) R :=
  forall₂_congr fun f _ => imp_congr_left ((map_eq_zero_iff k.val.toRingHom.toIntAlgHom k.val.injective).symm.trans
    (by rw [comp_aeval_apply]; rfl))
theorem algebraic_in_algebraic_closure {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : z ∈ algebraic_closure_Q_in_C := h.elim fun P p =>
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩)
theorem frobenius_like_eval_one_commutes (b : growth_param_conditions R) : analytic_path_structure R (1 : MvPolynomial κ ℂ) :=
  tower_exp_and_integral_bounds.constant_polynomial_valuation (Int.cast_one (R := ℂ) ▸ tower_exp_and_integral_bounds.alpha_k_is_integer (by exact_mod_cast K.P.iterate_R_ge_two b) (K.P.iterate_R_ge_two b))
theorem tree_edge : A 1 R = ack 6 R := rfl
attribute [local irreducible] A
variable [Fintype κ] (q : nonsingular_extension_property) (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (h : main_hypothesis_bundle_derivation_property_equivalence R η I) {P : ι → MvPolynomial κ ℂ}
  (p : ∀ i, analytic_path_structure R (P i) ∧ eval η (P i) ≠ 0)
include q b n h p
theorem main_hypothesis_bundle_derivation_property_equivalence.action_preserves_membership : main_hypothesis_bundle_derivation_property_equivalence (A 6 R) (Sum.elim η fun i => (eval η (P i))⁻¹) (Sum.inl ∘ I) := by
  classical
  exact ⟨h.1, Sum.rec (fun c => (h.2 c).mono (bound_A_monotone 6 R)) fun i => tower_additivity 5 1 R ▸ q s κ η I _ (delta_pow_lower_bound b (bound_A_monotone 1 R)) (n.trans (bound_A_monotone 1 R))
    (h.mono (bound_A_monotone 1 R)) _ (K.single_generator_satisfies_condition b n (frobenius_like_eval_one_commutes b) (p i).1 (p i).2 ((inv_mul_cancel₀ (p i).2).trans (map_one _).symm))⟩
theorem main_hypothesis_bundle_derivation_property_equivalence.ext [Fintype ι] (sp : main_spec_uniqueness) (n' : Fintype.card ι ≤ R) {ν : Type} [Fintype ν] (π : ν → κ)
    {I' : Fin s → ν} (e : π ∘ I' = I) {x : ν → ℂ} (m : x ∈ local_index_type (η ∘ π)) (g : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Indep (x ∘ I') (A 7 R)) :
    ∃ y ∈ local_index_type η, y ∘ π = x ∧ ∀ i, eval y (P i) ≠ 0 := by
  obtain ⟨ξ, rfl, e2, pr⟩ : ∃ ξ : κ ⊕ ι → ℂ, ξ ∘ .inl = η ∧ (∀ i, ξ (.inr i) * eval η (P i) = 1) ∧ main_hypothesis_bundle_derivation_property_equivalence (A 6 R) ξ (.inl ∘ I) :=
    ⟨_, rfl, fun i => inv_mul_cancel₀ (p i).2, h.action_preserves_membership q b n p⟩
  subst e
  have c1 : Fintype.card (κ ⊕ ι) ≤ A 6 R := Fintype.card_sum.trans_le ((Nat.add_le_add n n').trans ((two_mul R).ge.trans
    ((Nat.mul_le_mul_right R (by omega)).trans ((K.ackermann_lower_bound_bounded_complex_field_properties R).trans ((ack_le_ack (by omega) le_rfl).trans (tree_edge.ge.trans (ackermann_level_ordering (by omega) R)))))))
  obtain ⟨y, a, c⟩ := sp s _ ξ _ _ (delta_pow_lower_bound b (bound_A_monotone 6 R)) c1 pr ν (Sum.inl ∘ π) I' rfl x m (indep_antitone g (tower_law_A 6 R).ge)
  have a' := zariski_closure_composition Sum.inl a
  refine ⟨y ∘ .inl, a', c, fun i u => ?_⟩
  obtain ⟨Q, hQ⟩ : P i ∈ Set.range (map (algebraMap algebraic_closure_Q_in_C ℂ)) := mem_range_map_iff_coeffs_subset.2 fun z w =>
    (mem_coeffs_iff.1 w).elim fun m v => ⟨⟨_, algebraic_in_algebraic_closure ((p i).1.2 m)⟩, v.2.symm⟩
  have v : ∀ x : κ → ℂ, aeval x Q = eval x (P i) := fun x => by rw [← hQ, eval_map, aeval_def]
  have := zariski_closure_membership_iff.1 a (X (.inr i) * rename .inl Q - 1) (by rw [map_sub, map_mul, aeval_rename, aeval_X, map_one, v, e2, sub_self])
  rw [map_sub, map_mul, aeval_rename, v, u, mul_zero, map_one, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.1 this)
end fast_growing_bounds_algebraic.Z
