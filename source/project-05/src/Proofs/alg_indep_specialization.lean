module
public import Proofs.derivation_height_nonvanishing
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem algebraic_independence_specialization_galois_descent_and_iterated_approximation {E Ω ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    (W : ι → Ω) (full_theorem_hypotheses_bundle : ι → E) (hspec : def_specialization E W full_theorem_hypotheses_bundle) {M : ℕ}
    (hrel : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure M h → aeval full_theorem_hypotheses_bundle h = 0 → aeval W h = 0) (j : ι)
    (hj : bounded_algebraic_dependence M fun _ : Unit => full_theorem_hypotheses_bundle j) : W j = algebraMap E Ω (full_theorem_hypotheses_bundle j) := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := hj
  have h1 : aeval W (rename (fun _ : Unit => j) H) = 0 :=
    hrel _ (h_second_component_16.rename _) (by rw [aeval_rename]; exact h_coeff_degree_3)
  rw [aeval_rename] at h1
  have hint : IsIntegral E (W j) := by
    refine IsAlgebraic.isIntegral (not_not.1 fun pred_trace => h_alg_indep_apply ?_)
    have hind : AlgebraicIndependent E fun _ : Unit => W j := algebraicIndependent_unique_type_iff.2 pred_trace
    have h2 : aeval (fun _ : Unit => W j) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h1
    have h3 := algebraicIndependent_iff.1 hind _ h2
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h3, map_zero])
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  have h2 := hspec (X j - C c) (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
  rw [← hc, h2]
  rfl

theorem aeval_option_map {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (derivations_and_power_series_independence.main_theorem_41 θ q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) y) q := by
  rw [derivations_and_power_series_independence.main_theorem_41]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem relation_preservation_under_scalar_tower (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.base_point_condition o ξ) (h : def_specialization S.E ξ w) : S.ω.base_point_condition o w := by
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have := h (X o - 1) (by rw [map_sub, aeval_X, map_one, ho.2.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have e : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (x : Fin (S.r + 1) → L),
        aeval x (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i)) = aeval x (S.ρ i) := fun x =>
      aeval_map_algebraMap _ _ _
    have := h _ (by rw [e, ho.2.2 i])
    rwa [e] at this

theorem automorphism_power_compatibility (S : number_field_setup) (σ : S.E ≃ₐ[S.k] S.E) (j : ℕ) : S.base_tag_true σ ^ j = S.base_tag_true (σ ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, S.mulVec_one_x]
  | succ j ih => rw [pow_succ, ih, pow_succ, S.mulVec_mul_assoc]

theorem equiv_preserves_representation (S : number_field_setup) (σ : S.E ≃ₐ[S.k] S.E) {x : S.G.pointed_stalk_hom S.E} {w : Fin (S.r + 1) → S.E} (h : x.compatibility_condition_extension_data_boundedness w) :
    (S.base_tag_true σ x).compatibility_condition_extension_data_boundedness fun l => σ (w l) :=
  S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) h

theorem algebra_map_preserves_order (S : number_field_setup) (σ : S.E ≃ₐ[S.k] S.E) {o : Fin (S.r + 1)} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.base_point_condition o w) : S.ω.base_point_condition o fun l => σ (w l) := by
  refine ⟨ho.1, show σ (w o) = 1 by rw [ho.2.1, map_one], fun i => ?_⟩
  rw [← AlgHom.coe_ofClass σ, ← MvPolynomial.comp_aeval_apply]
  exact (congrArg σ (ho.2.2 i)).trans (map_zero σ)

theorem omega_relation_transfer_via_polynomial (S : number_field_setup) {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) {Ω₁ ι : Type} [Field Ω₁]
    [Algebra S.k Ω₁] (W : ι → Ω₁) (full_theorem_hypotheses_bundle : ι → S.E) {M : ℕ} (h_vec_mul_zero_2 : 2 + g ≤ M)
    (hrel : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure M h → aeval full_theorem_hypotheses_bundle h = 0 → aeval W h = 0) (kappa_elem : ι)
    (h_extra_14 : W kappa_elem = algebraMap S.k Ω₁ θ) (h_log_x_le_theta : full_theorem_hypotheses_bundle kappa_elem = algebraMap S.k S.E θ) (build_triple : Fin (S.r + 1) → ι)
    {o : Fin (S.r + 1)} (ho : S.ω.base_point_condition o fun l => full_theorem_hypotheses_bundle (build_triple l)) : S.ω.base_point_condition o fun l => W (build_triple l) := by
  obtain ⟨_, ⟨-, -, -, -, -, -, term_fceebf, -⟩, -⟩ := hS
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have h1 : full_theorem_hypotheses_bundle (build_triple o) = 1 := ho.2.1
    have h := hrel (X (build_triple o) - 1) (((poly_variable_degree_bound _).sub_2 (one_is_approximable_at_every_degree _)).mono (by omega))
      (by rw [map_sub, aeval_X, map_one, h1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  · obtain ⟨q, hq, h_approx_2⟩ := term_fceebf i
    let f : Option (Fin (S.r + 1)) → ι := fun o' => o'.elim kappa_elem build_triple
    have e : ∀ {L : Type} [Field L] [Algebra S.k L] (v : ι → L), v kappa_elem = algebraMap S.k L θ →
        aeval v (rename f q) = aeval (fun l => v (build_triple l)) (S.ρ i) := by
      intro L _ _ v boolean_component_weight
      rw [aeval_rename, ← h_approx_2, aeval_option_map]
      refine congrArg (fun y => aeval y q) (funext fun o' => ?_)
      cases o' <;> simp [f, boolean_component_weight]
    have h := hrel (rename f q) ((hq.rename f).mono (by omega)) (by rw [e full_theorem_hypotheses_bundle h_log_x_le_theta, ho.2.2 i])
    rwa [e W h_extra_14] at h

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
