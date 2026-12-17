import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.scheme_section_evaluation_2
import Proofs.weighted_poly_scaling
import Proofs.tangent_space_surjectivity
import Proofs.spectrum_map_comp
import Proofs.galois_torsion_lifts

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry Limits MvPolynomial galois_stabilizer_arithmetic kz_exponential_property
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {c : affine_cover_data_vanishing_ideal_cone_geometry A.X ι} {c' : affine_cover_data_vanishing_ideal_cone_geometry B.X κ}
  {u : E →+ tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} {u' : E' →+ tree_truncation_data B (e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic))}
set_option linter.unusedSectionVars false
namespace good_data_structure_galois_lattice_torsion

open Filter Topology

theorem nonzero_vector_from_positive_form {σ : K →+* ℂ} {P : tree_truncation_data A σ} {x : ι → ℂ} (h : c.solution_point_data P.additive_spec_hom_left_component x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem proportional_iff_same_polynomial {σ : K →+* ℂ} {P Q : tree_truncation_data A σ} {x y : ι → ℂ} (h : c.solution_point_data P.additive_spec_hom_left_component x) (k : c.solution_point_data Q.additive_spec_hom_left_component y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => nonzero_vector_from_positive_form h (by rw [e, z, zero_smul])
    exact tree_truncation_data.ext (congrArg (·.left) (affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.ext c (P := P.hom) (Q := Q.hom) h
      ((affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem preimmersion_lift_exists {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = spec_map_of_ring_hom_galois_stabilizer_spec Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem gaussians_is_gaussian (h : complex_analytic_structure e Λ f) (k : surjective_lattice_quotient_structure e A c Λ f u) : standard_etale_charts.structure_differentiable_at_zero u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ c.U j := fun z hz =>
    (affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.adjoin_subalgebra c (k.co z) j).1.2 hz.isUnit
  choose Z derivation_pair_in_closure total_scale using fun z hz => preimmersion_lift_exists (c.normalized_variable_ratio j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).additive_spec_hom_left_component (c.U j) s) ∧
      (u z).additive_spec_hom_left_component = spec_map_of_ring_hom_galois_stabilizer_spec (Z' z) ≫ (c.normalized_variable_ratio j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨derivation_pair_in_closure z hz, total_scale z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (standard_etale_charts.differentiable_at_quotient (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.adjoin_subalgebra c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := standard_etale_charts.differentiable_ev_family (c.normalized_variable_ratio j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(ceiling_quotient_formula.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    degree_formula_local_embedding_approximation.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem complexity_card_filter {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem surjective_cover {G : Type} [AddCommGroup G] {v : E' →+ G} (boolean_component_weight : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := complexity_card_filter (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem countable_index_set_proportionality_surjectivity_factorization (h : complex_analytic_structure e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.low_implies_linear_equiv
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem factor_through_continuous_linear_map {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ tree_truncation_data A σ} (boolean_component_weight : schematization_data t v) {w : E →+ tree_truncation_data A σ} (hw : standard_etale_charts.structure_differentiable_at_zero w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (standard_etale_charts.brumer_rattaj_main_estimate boolean_component_weight).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.gaussians_is_gaussian _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact boolean_component_weight.mem)).2.hasFDerivAt)
  have := (standard_etale_charts.brumer_rattaj_main_estimate boolean_component_weight).1.1
  exact ⟨_, surjective_cover (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem lift_equiv_from_images (h : complex_analytic_structure e Λ f) (k : surjective_lattice_quotient_structure e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} (boolean_component_weight : schematization_data t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := factor_through_continuous_linear_map boolean_component_weight (gaussians_is_gaussian h k) k.surj
  have := countable_index_set_proportionality_surjectivity_factorization h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := complexity_card_filter (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end good_data_structure_galois_lattice_torsion

open good_data_structure_galois_lattice_torsion

theorem map_injective_on_points (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) :
    Function.Injective fun P : main_structure_unitary_approximation_setup A => tree_truncation_data.map A e rfl P :=
  map_injective_for_fields A e rfl

theorem surjective_lattice_quotient_structure.mem_range_iff_scalar_condition (k : surjective_lattice_quotient_structure e A c Λ f u) (z : E) : (∃ P : main_structure_unitary_approximation_setup A, tree_truncation_data.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.local_ring_point_factorization_exists P.additive_spec_hom_left_component
    obtain ⟨a, ha⟩ := (proportional_iff_same_polynomial (k.co z) (Q := tree_truncation_data.map A e rfl P) (affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => nonzero_vector_from_positive_form (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.nsmul_map_descent c (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e (P := (u z).hom) (x := y)
      ((affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, tree_truncation_data.ext h2⟩

theorem surjective_lattice_quotient_structure.over_morphism_from_ring_hom (k : surjective_lattice_quotient_structure e A c Λ f u) {g : stabilizer_of_intermediate_field K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : main_structure_unitary_approximation_setup A} {z : E} (hP : tree_truncation_data.map A e rfl P = u z) (w : E) :
    tree_truncation_data.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine proportional_iff_same_polynomial ?_ (k.co w)
  have := affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, map_compose_ring_hom, ← Category.assoc, spectrum_map_composition.spec_preserves_composition,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) from RingHom.ext hσ, ← spectrum_map_composition.spec_preserves_composition,
    Category.assoc] at this
  exact this

theorem surjective_lattice_quotient_structure.dim (h : complex_analytic_structure e Λ f) (k : surjective_lattice_quotient_structure e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := kz_exponential_property_holds K A
  obtain ⟨v, boolean_component_weight⟩ := a.exp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨M, -⟩ := lift_equiv_from_images h k boolean_component_weight
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem surjective_lattice_quotient_structure.exp (h : complex_analytic_structure e Λ f) (k : surjective_lattice_quotient_structure e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} (hw : schematization_data t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := kz_exponential_property_holds K A
  obtain ⟨v, boolean_component_weight⟩ := a.exp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨M, hM⟩ := lift_equiv_from_images h k boolean_component_weight
  obtain ⟨N, h1, h2⟩ := factor_through_continuous_linear_map boolean_component_weight (standard_etale_charts.analytic_family_from_sections hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end vanishing_ideal_cone_geometry
