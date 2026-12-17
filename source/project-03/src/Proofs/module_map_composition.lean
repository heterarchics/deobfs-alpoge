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

namespace lattice_reindexing_linear_maps.is_fourier_type

open transcendence_period_bounds
open galois_stabilizer_arithmetic kz_exponential_property Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem module_map_composition_commutes {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : tree_truncation_data A i) :
    tree_truncation_data.map A ψ' h' (tree_truncation_data.map A ψ h P) = tree_truncation_data.map A χ h'' P := by
  subst w
  apply tree_truncation_data.ext
  show CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_stabilizer_spec ψ')
    (CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_stabilizer_spec ψ) P.additive_spec_hom_left_component) = _
  rw [← CategoryTheory.Category.assoc, spectrum_map_composition.spec_preserves_composition]
  rfl

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits approximation_spec_factorization etale_algebra_analytic_topology TensorProduct standard_etale_charts
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem linear_map_matrix_representation_module_map_proportional_polynomials {F : intermediate_field_Q_galois_stabilizer_arithmetic} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {φ : kz_exponential_property.main_structure_unitary_approximation_setup A →+ kz_exponential_property.main_structure_unitary_approximation_setup B} (h : alg_pullback_condition φ) (a : reduction_problem_data A) (b : reduction_problem_data B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) σ σ' (p : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ)
      (p' : e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) = σ') (u : _ →+ tree_truncation_data A σ) (v : _ →+ tree_truncation_data B σ'), schematization_data a.t u → schematization_data b.t v →
        ∀ z, local_term_lattice_bound.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := exists_chart_at_dim A
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_u0_le_u⟩ := a.exp (e₀.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨c, hc⟩ := C.wronskian_bracket (C.valuation_preimage_top_condition.1 (u₀.map_zero ▸ h_u0_le_u.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ local_term_lattice_bound.map_stab A := pullback.lift
    (to_subspace_family (includeLeft (R := K) (S := K) (B := algebraic_closure_Q_galois_stabilizer_arithmetic)).toRingHom ≫ restrict_to_left_component C.θ)
    (to_subspace_family (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show restrict_to_left_component C.θ ≫ A.X.hom = to_subspace_family (algebraMap K C.S) from Over.w C.θ,
        ← spec_map_of_ring_hom_comp, ← spec_map_of_ring_hom_comp]
      exact congrArg to_subspace_family (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (P : tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)))
      (w : C.S ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.additive_spec_hom_left_component = to_subspace_family z ≫ restrict_to_left_component C.θ → (local_term_lattice_bound.ext h e rfl rfl P).additive_spec_hom_left_component = to_subspace_family w ≫ j ≫ local_term_lattice_bound.additive_spec_hom_left_component h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ local_term_lattice_bound.additive_spec_hom_left_component h) (pullback.hom_ext ?_ ?_)
    · rw [local_term_lattice_bound.lift_to_spec_pullback_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, ← spec_map_of_ring_hom_comp, h3]
      exact congrArg (to_subspace_family · ≫ _) (RingHom.ext h1).symm
    · rw [local_term_lattice_bound.lift_to_spec_pullback_snd, Category.assoc, pullback.lift_snd, ← spec_map_of_ring_hom_comp]
      exact congrArg to_subspace_family (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (to_subspace_family (productMap ((Algebra.ofId K algebraic_closure_Q_galois_stabilizer_arithmetic).comp C.o) (AlgHom.id K algebraic_closure_Q_galois_stabilizer_arithmetic)).toRingHom ≫
      j ≫ local_term_lattice_bound.additive_spec_hom_left_component h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) 0 _ ((Algebra.ofId K algebraic_closure_Q_galois_stabilizer_arithmetic).comp C.o).toRingHom (by simp) (by simp)
      (congrArg restrict_to_left_component C.exp_formula), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (tree_truncation_data.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (to_subspace_family e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    fderiv_linear_combination_formula (tensor_product_ring_homomorphism_condition C.o fun a => standard_etale_zero_derivative_standard_etale_charts (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic), ?_⟩
  rintro e _ _ rfl rfl u v hu boolean_component_weight z
  obtain ⟨L, M, l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T⟩ := hc _ _ u (analytic_family_from_sections hu)
  obtain rfl := hu.deriv.unique q_times_H1_times_exp_le_H1_pi
  obtain ⟨-, c2⟩ := matrix_invertibility_from_relation_standard_etale_charts H1_pi_plus_terms_le_exp_T
  obtain ⟨Z, z0, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := C.analytic_family_local_decomposition (analytic_family_from_sections hu)
  obtain ⟨Y, parameter_y_at_least_one, y2⟩ : ∃ Y : _ → C.S ⊗[K] algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, derivation_pair_in_closure x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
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
  have h_self_of_nhds_2 : ∀ᶠ x in 𝓝 0, (((local_term_lattice_bound.ext h e rfl rfl).comp u) x).additive_spec_hom_left_component = to_subspace_family (Y x) ≫ j ≫ local_term_lattice_bound.additive_spec_hom_left_component h :=
    power_p_minus_one_in_closure.mono fun x hx => key e _ _ _ (parameter_y_at_least_one x) (y2 x) hx
  have hw : structure_differentiable_at_zero ((local_term_lattice_bound.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := differentiable_ev_family _ def_delta_weighted_term (h_self_of_nhds_2.self_of_nhds ▸ hs) s
    exact ⟨(ceiling_quotient_formula.and h_self_of_nhds_2).mono fun x hx => hx.2 ▸ hx.1,
      degree_formula_local_embedding_approximation.congr_of_eventuallyEq (h_self_of_nhds_2.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.gaussians_is_gaussian _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact boolean_component_weight.mem)).2.hasFDerivAt
  refine ((standard_etale_charts.brumer_rattaj_main_estimate boolean_component_weight).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (power_p_minus_one_in_closure.mono fun x hx => by simp only [hx, C.evaluation_at_section_s])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_self_of_nhds_2.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y residual_vector y2 def_delta_weighted_term, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, parameter_y_at_least_one, ← k, standard_etale_chart_data.t]

theorem integral_step_zero_fn {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : quadratic_form_identities.nonvanishing_near_zero_period_matrix_proportionality u')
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

end lattice_reindexing_linear_maps.is_fourier_type
