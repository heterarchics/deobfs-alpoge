import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.finite_polynomial_stabilizer
import Proofs.analytic_section_evaluation
import Proofs.finite_set_fixes_point
import Proofs.geometric_fiber_pullback
import Proofs.exponential_object_data
import Proofs.period_matrix_proportionality_2

namespace lattice_reindexing_linear_maps.lie_algebra_slice_axioms_bundle

open transcendence_period_bounds
open galois_stabilizer_arithmetic axiom_bundle Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem module_map_composition_commutes {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : valuation_ring_structure A i) :
    valuation_ring_structure.map A ψ' h' (valuation_ring_structure.map A ψ h P) = valuation_ring_structure.map A χ h'' P := by
  subst w
  apply valuation_ring_structure.ext
  show CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_abelian_variety_classification ψ')
    (CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_abelian_variety_classification ψ) P.additive_spec_hom_left_component) = _
  rw [← CategoryTheory.Category.assoc, zero_sum_existence.spectrum_map_comp]
  rfl

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits approximation_spec_factorization etale_algebra_analytic_topology TensorProduct standard_etale_charts
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem linear_map_matrix_representation_module_map_proportional_polynomials {F : field_structure_def} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {φ : axiom_bundle.main_structure_unitary_approximation_setup A →+ axiom_bundle.main_structure_unitary_approximation_setup B} (h : hodge_structure_props φ) (a : refined_local_solution_data A) (b : refined_local_solution_data B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) σ σ' (p : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ)
      (p' : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = σ') (u : _ →+ valuation_ring_structure A σ) (v : _ →+ valuation_ring_structure B σ'), schematization_data a.t u → schematization_data b.t v →
        ∀ z, good_pair_condition_algebraic_independence_heights_3.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := exists_chart_at_dim A
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_u0_le_u⟩ := a.exp (e₀.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨c, hc⟩ := C.to_matrix (C.valuation_preimage_top_condition.1 (u₀.map_zero ▸ h_u0_le_u.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ good_pair_condition_algebraic_independence_heights_3.d_minus A := pullback.lift
    (card_product_bound_T (includeLeft (R := K) (S := K) (B := algebraic_closure_Q_galois_stabilizer_arithmetic)).toRingHom ≫ torus_section C.θ)
    (card_product_bound_T (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show torus_section C.θ ≫ A.X.hom = card_product_bound_T (algebraMap K C.S) from Over.w C.θ,
        ← spec_map_of_ring_hom_comp, ← spec_map_of_ring_hom_comp]
      exact congrArg card_product_bound_T (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (P : valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)))
      (w : C.S ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.additive_spec_hom_left_component = card_product_bound_T z ≫ torus_section C.θ → (good_pair_condition_algebraic_independence_heights_3.ext h e rfl rfl P).additive_spec_hom_left_component = card_product_bound_T w ≫ j ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h) (pullback.hom_ext ?_ ?_)
    · rw [good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, ← spec_map_of_ring_hom_comp, h3]
      exact congrArg (card_product_bound_T · ≫ _) (RingHom.ext h1).symm
    · rw [good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_snd, Category.assoc, pullback.lift_snd, ← spec_map_of_ring_hom_comp]
      exact congrArg card_product_bound_T (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (card_product_bound_T (productMap ((Algebra.ofId K algebraic_closure_Q_galois_stabilizer_arithmetic).comp C.o) (AlgHom.id K algebraic_closure_Q_galois_stabilizer_arithmetic)).toRingHom ≫
      j ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) 0 _ ((Algebra.ofId K algebraic_closure_Q_galois_stabilizer_arithmetic).comp C.o).toRingHom (by simp) (by simp)
      (congrArg torus_section C.exp_formula), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (valuation_ring_structure.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (card_product_bound_T e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    fderiv_linear_combination_formula (tensor_product_ring_homomorphism_condition C.o fun a => standard_etale_zero_derivative_standard_etale_charts (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic), ?_⟩
  rintro e _ _ rfl rfl u v hu ratio_le_sum_cross z
  obtain ⟨L, M, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T⟩ := hc _ _ u (analytic_family_from_sections hu)
  obtain rfl := hu.deriv.unique sum_type_cardinality_bound
  obtain ⟨-, c2⟩ := valuation_one_on_subring_elements H1_pi_plus_terms_le_exp_T
  obtain ⟨Z, z0, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := C.analytic_family_local_decomposition (analytic_family_from_sections hu)
  obtain ⟨Y, parameter_y_at_least_one, y2⟩ : ∃ Y : _ → C.S ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, term_one_x x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_zero_set_cover : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← parameter_y_at_least_one, ← y2 x, ← map_mul]
    simp
  have def_delta_weighted_term : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_zero_set_cover] using (total_scale a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have residual_vector : Y 0 = e.comp (productMap ((Algebra.ofId K algebraic_closure_Q_galois_stabilizer_arithmetic).comp C.o) (AlgHom.id K algebraic_closure_Q_galois_stabilizer_arithmetic)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_zero_set_cover, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_self_of_nhds_2 : ∀ᶠ x in 𝓝 0, (((good_pair_condition_algebraic_independence_heights_3.ext h e rfl rfl).comp u) x).additive_spec_hom_left_component = card_product_bound_T (Y x) ≫ j ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component h :=
    power_p_minus_one_in_closure.mono fun x hx => key e _ _ _ (parameter_y_at_least_one x) (y2 x) hx
  have hw : structure_differentiable_at_zero ((good_pair_condition_algebraic_independence_heights_3.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := differentiable_ev_family _ def_delta_weighted_term (h_self_of_nhds_2.self_of_nhds ▸ hs) s
    exact ⟨(nat_index_eq.and h_self_of_nhds_2).mono fun x hx => hx.2 ▸ hx.1,
      pair_two_eq_add.congr_of_eventuallyEq (h_self_of_nhds_2.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.c_prime_is_valid _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact ratio_le_sum_cross.mem)).2.hasFDerivAt
  refine ((standard_etale_charts.from_avg ratio_le_sum_cross).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (power_p_minus_one_in_closure.mono fun x hx => by simp only [hx, C.ev_rename_inl])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_self_of_nhds_2.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y residual_vector y2 def_delta_weighted_term, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, parameter_y_at_least_one, ← k, standard_etale_chart_data.t]

theorem integral_step_zero_fn {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : quadratic_form_identities_2.is_frobenius_stable u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end lattice_reindexing_linear_maps.lie_algebra_slice_axioms_bundle
