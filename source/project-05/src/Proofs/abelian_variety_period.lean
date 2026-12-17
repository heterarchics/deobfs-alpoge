import Proofs.geometric_fiber_lift
import Proofs.torsion_vanishing_descent
import Proofs.proportional_analytic_inverse
import Proofs.quadratic_form_unimodular_cone

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem base_change_compatibility_abelian_variety_period_torsor {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : additive_monoid_hom_to_obj A i) :
    additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A ψ' h' (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A ψ h P) = additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A χ h'' P := by
  subst w
  apply additive_monoid_hom_to_obj.ext
  show CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ')
    (CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ) P.to_left_component) = _
  rw [← CategoryTheory.Category.assoc, spec_map_comp_etale_derivations_galois_spectrum]
  rfl

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits multivariate_polynomial_homogeneous.proper_integral_group_scheme.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_matrix_intertwining_periods {F : intermediate_field_Q_galois_automorphisms_alg_closure} {B : proper_integral_group_object_etale_derivations_galois_spectrum F}
    {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} (h : compatible_morphism_def φ) (a : has_finite_uniformization_data A)
    (b : has_finite_uniformization_data B) :
    ∃ J : Matrix (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum B)) (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A)) alg_closure_Q,
      ∀ (e : alg_closure_Q →+* ℂ) σ σ' (p : e.comp (algebraMap K alg_closure_Q) = σ)
      (p' : e.comp (algebraMap F alg_closure_Q) = σ') (u : _ →+ additive_monoid_hom_to_obj A σ)
        (v : _ →+ additive_monoid_hom_to_obj B σ'), uniformizable_at_zero a.t u → uniformizable_at_zero b.t v →
        ∀ z, base_change_add_monoid_hom h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := condition_C_exists_at_invariant A
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : alg_closure_Q →+* ℂ := (IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_u0_le_u⟩ := a.exp (e₀.comp (algebraMap K alg_closure_Q))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F alg_closure_Q))
  obtain ⟨c, hc⟩ := C.matrix_factorization_of_derivatives (C.valuation_preimage_top_equiv.1 (u₀.map_zero ▸ h_u0_le_u.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] alg_closure_Q)) ⟶ geometric_fiber_over_algebraic_closure A := pullback.lift
    (Affine.affine_spec_map (includeLeft (R := K) (S := K) (B := alg_closure_Q)).toRingHom ≫
      Complex.over_morphism_left_projection C.θ)
    (Affine.affine_spec_map (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.over_morphism_left_projection C.θ ≫ A.X.hom = Affine.affine_spec_map
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.affine_spec_map_comp, ← Affine.affine_spec_map_comp]
      exact congrArg Affine.affine_spec_map (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : alg_closure_Q →+* Ω)
    (P : additive_monoid_hom_to_obj A (e.comp (algebraMap K alg_closure_Q)))
      (w : C.S ⊗[K] alg_closure_Q →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.to_left_component = Affine.affine_spec_map z ≫ Complex.over_morphism_left_projection C.θ →
        (base_change_add_monoid_hom h e rfl rfl P).to_left_component = Affine.affine_spec_map w ≫ j ≫ choose_morphism_from_embedding h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ choose_morphism_from_embedding h) (pullback.hom_ext ?_ ?_)
    · rw [lift_fst_projection, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.affine_spec_map_comp, h3]
      exact congrArg (Affine.affine_spec_map · ≫ _) (RingHom.ext h1).symm
    · rw [lift_snd_projection, Category.assoc, pullback.lift_snd, ← Affine.affine_spec_map_comp]
      exact congrArg Affine.affine_spec_map (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.affine_spec_map (productMap ((Algebra.ofId K alg_closure_Q).comp C.o)
    (AlgHom.id K alg_closure_Q)).toRingHom ≫
      j ≫ choose_morphism_from_embedding h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id alg_closure_Q) 0 _ ((Algebra.ofId K alg_closure_Q).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.over_morphism_left_projection C.exp_formula), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.affine_spec_map e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    derivative_linear_combination_etale_derivations_galois_spectrum (tensor_product_ring_hom_property C.o fun a =>
      standard_etale_zero_derivative_etale_derivations_galois_spectrum (n := topological_krull_dim_nat_etale_derivations_galois_spectrum A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K alg_closure_Q), ?_⟩
  rintro e _ _ rfl rfl u v hu boolean_component_weight z
  obtain ⟨L, M, l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T⟩ := hc _ _ u (linear_combination_differentiable_at_zero hu)
  obtain rfl := hu.deriv.unique q_times_H1_times_exp_le_H1_pi
  obtain ⟨-, c2⟩ := matrix_invertibility_from_relation_etale_derivations_galois_spectrum H1_pi_plus_terms_le_exp_T
  obtain ⟨Z, z0, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := C.ring_hom_factorization_derivation_valuation_restriction_tools_dup (linear_combination_differentiable_at_zero hu)
  obtain ⟨Y, parameter_y_at_least_one, y2⟩ : ∃ Y : _ → C.S ⊗[K] alg_closure_Q →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K alg_closure_Q)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, derivation_pair_in_closure x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_zero_set_cover : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← parameter_y_at_least_one, ← y2 x, ← map_mul]
    simp
  have def_delta_weighted_term : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_zero_set_cover] using (total_scale a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have residual_vector : Y 0 = e.comp (productMap ((Algebra.ofId K alg_closure_Q).comp C.o)
    (AlgHom.id K alg_closure_Q)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_zero_set_cover, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_self_of_nhds_2 : ∀ᶠ x in 𝓝 0, (((base_change_add_monoid_hom h e rfl rfl).comp u) x).to_left_component = Affine.affine_spec_map
    (Y x) ≫ j ≫ choose_morphism_from_embedding h :=
    power_p_minus_one_in_closure.mono fun x hx => key e _ _ _ (parameter_y_at_least_one x) (y2 x) hx
  have hw : differentiable_at_zero_section ((base_change_add_monoid_hom h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := parametric_section_differentiability _ def_delta_weighted_term (h_self_of_nhds_2.self_of_nhds ▸ hs) s
    exact ⟨(ceiling_quotient_formula.and h_self_of_nhds_2).mono fun x hx => hx.2 ▸ hx.1,
      degree_formula_local_embedding_approximation.congr_of_eventuallyEq (h_self_of_nhds_2.mono fun x hx => congrArg (section_to_ring_hom_eval · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.gaussians_is_gaussian _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact boolean_component_weight.mem)).2.hasFDerivAt
  refine ((universal_property_of_sections_lift boolean_component_weight).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.embed_option_sigma l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (power_p_minus_one_in_closure.mono fun x hx => by simp only [hx, C.coordinate_evaluation_via_ring_homomorphism])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_self_of_nhds_2.mono fun x hx => congrArg (section_to_ring_hom_eval · b.U (b.t i)) hx), hc' i e _ Y residual_vector y2 def_delta_weighted_term,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, parameter_y_at_least_one, ← k, tale_chart_data.embed_option_sigma]

theorem linear_map_vanishes_on_dense_kernel {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : padic_norm_bounds.nonvanishing_near_zero_proportional_sequences u')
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
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.analytic_divisibility_contour
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem local_analytic_quotient_representation {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ additive_monoid_hom_to_obj A σ} (k : uniformizable_at_zero t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).to_left_component ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V ∧
          p z = q z * section_to_ring_hom_eval (u z).to_left_component V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).to_left_component (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := open_immersion_surjective_cover (S := R) θ
  obtain ⟨r, poly_f, hr⟩ := Metric.isOpen_iff.1 (k.gaussians_is_gaussian U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.affine_spec_factorization (R := R) θ (u a).to_left_component (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self poly_f) (Set.mem_univ x)))).choose⟩
  choose! Z morphism_evaluation_at_points using fun z (m : z ∈ Metric.ball a r) =>
    Affine.affine_spec_factorization (R := R) θ (u z).to_left_component (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have and_of_pred : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour (k.gaussians_is_gaussian U s').1 (k.gaussians_is_gaussian U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [morphism_evaluation_at_points z m]
        exact (affine_map_section_compatibility h₁ _).2 s'
  refine ⟨r, poly_f, fun b m v => ?_⟩
  obtain ⟨f, g, pair_zero_eq_encode_decode_state, e⟩ := local_section_ratio_representation (S := R) θ (z₀ := Z b) (morphism_evaluation_at_points b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨and_of_pred g z n, and_of_pred f z n, fun q => pair_zero_eq_encode_decode_state
    ((and_of_pred f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [morphism_evaluation_at_points z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem period_function_meromorphic {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ additive_monoid_hom_to_obj A σ} (k : uniformizable_at_zero t u)
    (s : Γ(A.X.left, V)) :
      gaussian_sum_identities.meromorphic_analytic_properties.meromorphic_at_meromorphic_analytic_properties fun z => section_to_ring_hom_eval (u z).to_left_component V s := by
  choose r poly_f h using local_analytic_quotient_representation k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).to_left_component ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (poly_f a))
  have c : closure {z | ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, poly_f a, fun z q => by
      obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b exponential_size_bound product_le_exponential
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b exponential_size_bound product_le_exponential
  have := e a (Metric.mem_ball_self (poly_f a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (poly_f a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem compact_fundamental_domain_for_lattice_abelian_variety_period_torsor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.analytic_divisibility_contour multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ additive_monoid_hom_to_obj A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : additive_monoid_hom_to_obj A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem proportional_vectors_have_equal_ratios {x y : ι → ℂ} (h : padic_norm_bounds.proportional_sequences x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem proportional_vectors_nonzero_equiv {x y : ι → ℂ} (h : padic_norm_bounds.proportional_sequences x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem exists_nonzero_mv_polynomial_vanishing_on_periods (k : uniformizable_at_zero t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : padic_norm_bounds.good_quotient_map π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : additive_monoid_hom_to_obj A σ, ⊤ ≤ Q.to_left_component ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          section_to_ring_hom_eval Q.to_left_component V (t r)) P = 0 := by
  classical
  have half_rank : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have relation_monotone_zero_level : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp half_rank) i
  have and_of_pred : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour isOpen_univ (relation_monotone_zero_level i).differentiableOn a trivial
  obtain ⟨C, hC, almost_everywhere_main_result⟩ := compact_fundamental_domain_for_lattice_abelian_variety_period_torsor s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          section_to_ring_hom_eval (u z).to_left_component V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          section_to_ring_hom_eval (u z).to_left_component V (t r)) P = 0 := fun p => by
    refine gaussian_sum_identities.meromorphic_analytic_properties.meromorphic_dependence_multivariate_polynomial (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact gaussian_sum_identities.meromorphic_analytic_properties.quotient_of_analytic_is_meromorphic (and_of_pred p.1) (and_of_pred p.2)
      | some r => exact period_function_meromorphic k (t r)
    · obtain ⟨y, hy, m⟩ := almost_everywhere_main_result z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, proportional_vectors_have_equal_ratios b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, proportional_vectors_have_equal_ratios b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (and_of_pred i z).continuousAt.div (and_of_pred j z).continuousAt ((proportional_vectors_nonzero_equiv b j).1 n)
  | some r =>
    exact ((k.gaussians_is_gaussian V (t r)).2.differentiableAt ((k.gaussians_is_gaussian V (t r)).1.mem_nhds hQ)).continuousAt

theorem ring_aut_compatible_matrix_existence (k : uniformizable_at_zero t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : padic_norm_bounds.good_quotient_map π f)
    (e' : padic_norm_bounds.good_quotient_map π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → padic_norm_bounds.proportional_sequences (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := exists_nonzero_mv_polynomial_vanishing_on_periods k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    gaussian_sum_identities.meromorphic_analytic_properties.matrix_representing_additive_map e'
    (m.comp (κ.comp ((additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A _ c').comp u)))
    (τ := fun z r => section_to_ring_hom_eval (u z).to_left_component V (t r)) (analyticAt_pi_iff.2 fun j =>
      differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour (k.gaussians_is_gaussian V (t j)).1 (k.gaussians_is_gaussian V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.gaussians_is_gaussian V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := affine_map_section_compatibility hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.surjective_cover (κ (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (proportional_vectors_nonzero_equiv p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (proportional_vectors_have_equal_ratios p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A _ c' (u x) = Q := by
    rw [← hx, base_change_compatibility_abelian_variety_period_torsor (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply additive_monoid_hom_to_obj.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.to_left_component = _
    simp
  rw [← this]
  rfl

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end
