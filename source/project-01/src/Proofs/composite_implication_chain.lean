import Proofs.diophantine_axiom_framework

set_option autoImplicit false
open MvPolynomial
namespace ideal_saturation_main_theorems

theorem main_composite_theorem_implication_chain : diophantine_full_statement_extends_hypotheses → invariance_properties → fraction_ring_transfer → trivial_square_zero_spec → analytic_extension_property_ideal_saturation_main_theorems → analytic_family_derivative_compatibility → homogeneous_euler_vector_field → property_equivalence_existence := by
  intro full_closure_structure_instance gl_integral_lift gg tg fl predicate_pullback_morphism ga s N n d a b θ tor
  obtain ⟨⟨e, -, he⟩, tb⟩ := full_closure_structure_instance.logHeight_sum_bound s N d
  have commutator_N_d : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) (F : approximate_eigen_valuation s N A) β α,
      (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems D F) β).coeff α = D (F.coeff (e β α)) := fun k A _ _ _ D F β α =>
    (he A _ β α).trans (((full_closure_structure_instance.matrix_substitution_polynomial s N A F).2.2.2.2.2.2.2.2.2 k D).1 _)
  refine ⟨⟨fun _ _ F => good_polynomial_structure_ideal_saturation_main_theorems n d a b F, fun _ _ F h => ⟨h.additive_map_vanishes_on_closure, h.nice.1, h.trans⟩,
    fun L _ _ F g h => (((gl_integral_lift s N n d a b L F).1 h).1 g).1, fun K L _ _ _ φ F => (gl_integral_lift s N n d a b K F).2 L φ,
    fun A E _ _ _ _ _ _ F h => (gg s N n d a b A E F h).imp fun u x => ⟨x.1, fun L _ φ y _ => x.2 L φ y⟩,
    fun p k E _ _ _ _ F₀ δ₀ holds_commutation_under_algebra_map hyp => ?_⟩, fun _ _ _ => Iff.rfl⟩
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨T₁, f₁, h₁⟩ := full_closure_structure_instance.dioph_approx_params N d p E _ (logHeight_sum_bound d F₀) (fun i => logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ₀ i) F₀))
    (fun β => ⟨(tb E F₀ holds_commutation_under_algebra_map.additive_map_vanishes_on_closure).1 β, fun i =>
      (tb E _ (((full_closure_structure_instance.matrix_substitution_polynomial s N E F₀).2.2.2.2.2.2.2.2.2 k (δ₀ i)).2.1 d holds_commutation_under_algebra_map.additive_map_vanishes_on_closure)).1 β⟩) (fun v ratio_le_sum_cross => by
    have e1 : ∑ i, v i • logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ₀ i) F₀) = logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (∑ i, v i • δ₀ i) F₀) := funext fun β =>
      MvPolynomial.ext _ _ fun α => by
        rw [Finset.sum_apply, coeff_sum, commutator_N_d]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (map_sum ((Pi.evalAddMonoidHom (fun _ : E => E) (F₀.coeff (e β α))).comp Derivation.coeFnAddMonoidHom) _ _).symm
        rw [Pi.smul_apply, coeff_smul, commutator_N_d]
        rfl
    obtain ⟨Y, hY⟩ := tg s N n d a b k E F₀ _ holds_commutation_under_algebra_map (e1 ▸ ratio_le_sum_cross)
    exact hyp v Y hY)
  obtain ⟨T₂, f₂, h₂⟩ := full_closure_structure_instance.prop_finite_descent N n d a b E _ (logHeight_sum_bound d F₀) holds_commutation_under_algebra_map.nice.1
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A F δ fg hT hF hδ φ => ?_⟩
  subst hF
  have sub : ∀ x ∈ T₁ ∪ T₂, x ∈ Set.range (A.val : A →+* E) := fun x m => ⟨⟨x, hT m⟩, rfl⟩
  have c1 : span_2 (A.val : A →+* E) (logHeight_sum_bound d F) = logHeight_sum_bound d (map (A.val : A →+* E) F) := funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [span_2, coeff_map, he, he, coeff_map]
  have c2 : ∀ i, span_2 (A.val : A →+* E) (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ i) F)) = logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ₀ i) (map (A.val : A →+* E) F)) := fun i =>
    funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [span_2, coeff_map, commutator_N_d, commutator_N_d, coeff_map]
      exact hδ i _
  have fg_implies_finite_span := h₂ A _ (logHeight_sum_bound d F) Subtype.val_injective (fun x m => sub x (.inr m)) c1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  refine Fintype.linearIndependent_iff.2 fun v ratio_le_sum_cross => congrFun (h₁ A _ (logHeight_sum_bound d F) (fun i => logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems (δ i) F))
    Subtype.val_injective (fun x m => sub x (.inl m)) c1 c2 ℂ (φ : A →+* ℂ) v ?_)
  obtain ⟨r, Φ, poly_f, rfl, hΦ⟩ := fl p k A δ φ v
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := predicate_pullback_morphism s N n d a b 1 k A F _ Φ fg_implies_finite_span Metric.isOpen_ball fun x => (hΦ x).1
  replace existence_of_t_and_pi := existence_of_t_and_pi p δ v 0 (fun _ => 1) fun x => (hΦ x).2
  obtain ⟨Y, parameter_y_at_least_one, y2⟩ := tor 1 _ _ field_extension_valuation_closure 0 (Metric.mem_ball_self poly_f) (fun _ => 1) (by
    rw [coefficient_true_branch, existence_of_t_and_pi, map_sum]
    simpa only [map_smul, bilinear_form_evaluation_ideal_saturation_main_theorems] using ratio_le_sum_cross)
  rw [existence_of_t_and_pi] at y2
  have G_composition := ((full_closure_structure_instance.gen N A _ (logHeight_sum_bound d F)).2.2.2 ℂ (Φ 0 : A →+* ℂ)).2.2.2 n d a b fg_implies_finite_span
  exact ga N _ d _ _ _ Y G_composition.1 G_composition.2.1 parameter_y_at_least_one y2

end ideal_saturation_main_theorems
