import Proofs.etale_chart_factorization
import Proofs.standard_etale_chart

namespace kz_exponential_property.standard_etale_charts

open galois_stabilizer_arithmetic Filter Topology CategoryTheory AlgebraicGeometry approximation_spec_factorization etale_algebra_analytic_topology MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : intermediate_field_Q_galois_stabilizer_arithmetic} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {A : proper_integral_group_object_galois_stabilizer_arithmetic F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure structure_differentiable_at_zero (u : E → tree_truncation_data A σ) : Prop where
  zero : u 0 = 0
  gaussians_is_gaussian : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).additive_spec_hom_left_component ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z => ev (u z).additive_spec_hom_left_component V s) 0

theorem analytic_family_from_sections {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ tree_truncation_data A σ}
    (h : schematization_data t u) : structure_differentiable_at_zero u :=
  ⟨u.map_zero, fun W s hs => have := (h.gaussians_is_gaussian W s).1.mem_nhds hs
    ⟨this, (h.gaussians_is_gaussian W s).2.differentiableAt this⟩⟩

theorem structure_differentiable_at_zero.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E → tree_truncation_data A σ}
    (h : structure_differentiable_at_zero u) (L : E' →L[ℂ] E) : structure_differentiable_at_zero fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.gaussians_is_gaussian W s hs).1,
      DifferentiableAt.comp (g := fun z => ev (u z).additive_spec_hom_left_component W s) 0 (L.map_zero ▸ (h.gaussians_is_gaussian W s hs).2)
        L.differentiableAt⟩⟩

namespace standard_etale_chart_data

variable (C : standard_etale_chart_data A n)

noncomputable def t (l : Fin n) : C.S := algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def s (l : Fin n) : Γ(A.X.left, C.U) := (C.sec (C.t l)).choose

theorem evaluation_at_section_s {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    ev (to_subspace_family w ≫ restrict_to_left_component C.θ) C.U (C.s l) = w (C.t l) :=
  ((ev_naturality_x C.le w).2 _).trans (congrArg w (C.sec (C.t l)).choose_spec)

theorem exp_formula {R : Type} [CommRing R] [Algebra F R] :
    (1 : over_spec_of F R ⟶ A.X) = alg_ev_map ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [over_hom_comp, Category.assoc, ← C.one, MonObj.comp_one]

theorem valuation_of_zero_etale_coordinate_sections (σ : F →+* ℂ) : (0 : tree_truncation_data A σ).additive_spec_hom_left_component = to_subspace_family (σ.comp C.o.toRingHom) ≫ restrict_to_left_component C.θ :=
  letI := σ.toAlgebra
  congrArg restrict_to_left_component C.exp_formula

theorem valuation_preimage_top_condition : ⊤ ≤ (0 : tree_truncation_data A σ).additive_spec_hom_left_component ⁻¹ᵁ V ↔ ⊤ ≤ (to_subspace_family C.o.toRingHom ≫ restrict_to_left_component C.θ) ⁻¹ᵁ V := by
  rw [C.valuation_of_zero_etale_coordinate_sections]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := local_rational_function_representation _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [spec_map_of_ring_hom_comp, Category.assoc] using (ev_naturality_x h σ).1

theorem analytic_family_local_decomposition {u : E → tree_truncation_data A σ} (h : structure_differentiable_at_zero u) : ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0, (u x).additive_spec_hom_left_component = to_subspace_family (Z x) ≫ restrict_to_left_component C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).additive_spec_hom_left_component ⁻¹ᵁ C.U → (u x).additive_spec_hom_left_component = to_subspace_family w ≫ restrict_to_left_component C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).additive_spec_hom_left_component ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ := Lp_has_measurable_rep (restrict_to_left_component C.θ) (u x).additive_spec_hom_left_component (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := exists_lifted_homomorphism C.θ (P := (u x).hom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).additive_spec_hom_left_component ⁻¹ᵁ C.U := h.zero ▸ C.valuation_of_zero_etale_coordinate_sections σ ▸ (ev_naturality_x C.le _).1
  have h3 := (h.gaussians_is_gaussian _ 0 h0).1.mono h2
  refine ⟨Z, spec_map_cancel_right (restrict_to_left_component C.θ) ((h2 0 h0).symm.trans (h.zero ▸ C.valuation_of_zero_etale_coordinate_sections σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.gaussians_is_gaussian _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (ev_naturality_x C.le _).2])

theorem wronskian_bracket {I : Type} [Fintype I] (h0 : ⊤ ≤ (to_subspace_family C.o.toRingHom ≫ restrict_to_left_component C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → tree_truncation_data A σ), structure_differentiable_at_zero u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => ev (u z).additive_spec_hom_left_component C.U (C.s l)) L 0 ∧
        HasFDerivAt (fun z i => ev (u z).additive_spec_hom_left_component V (t i)) M 0 ∧ ∀ v, M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => fderiv_linear_combination_formula (fun a => standard_etale_zero_derivative_standard_etale_charts (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := C.analytic_family_local_decomposition h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((total_scale (C.t l)).hasFDerivAt).congr_of_eventuallyEq
    (power_p_minus_one_in_closure.mono fun x hx => by simp only [hx, evaluation_at_section_s]), hasFDerivAt_pi.2 fun i =>
    ((differentiable_ev_family _ total_scale (by simpa only [z0, spec_map_of_ring_hom_comp, Category.assoc] using (ev_naturality_x h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (power_p_minus_one_in_closure.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 derivation_pair_in_closure total_scale, mulVec, dotProduct, standard_etale_chart_data.t]

theorem analytic_factorization_through_s (σ : F →+* ℂ) : ∃ u : (Fin n → ℂ) →+ tree_truncation_data A σ, schematization_data C.s u ∧ DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ tree_truncation_data A σ)
      (L : E →L[ℂ] Fin n → ℂ), structure_differentiable_at_zero w → HasFDerivAt (fun z l => ev (w z).additive_spec_hom_left_component C.U (C.s l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, shift_odd_indexed_linear_map⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = alg_ev_map o ≫ C.θ := shift_odd_indexed_linear_map ▸ C.exp_formula
  obtain ⟨e₀, a1, a2, a3⟩ := standard_etale_local_chart_standard_etale_charts (n := n) o
  have index_three : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have exponential_size_bound : e₀.symm 0 = o := by rw [← index_three, e₀.left_inv a1]
  obtain ⟨e, e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ : ∃ e : OpenPartialHomeomorph (over_spec_of F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (alg_ev_map w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = alg_ev_map (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (is_open_embedding_algebra_map C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (is_open_embedding_algebra_map C.θ), fun _ => rfl⟩
  have cone_eval_polynomial_analytic : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : over_spec_of F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      alg_ev_map (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (alg_ev_map (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z morphism_evaluation_at_points h1
    obtain ⟨f, g, k, h0, -, h2⟩ := implies_loc C.θ h (congrArg restrict_to_left_component (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((morphism_evaluation_at_points (g (C.t l))).div ((morphism_evaluation_at_points f).pow (k (C.t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.t l)))).congr ?_
    filter_upwards [(morphism_evaluation_at_points f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : triple_valuation_structure e := ⟨e1, by rw [ho, e2, index_three], by
    simp only [eval_rename_sum_inr_eq_aeval_map, product_map_compatibility_etale_algebra_analytic_topology]
    refine cone_eval_polynomial_analytic _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← product_map_compatibility_etale_algebra_analytic_topology, Prod.fst_zero, Prod.snd_zero, exponential_size_bound, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := proper_adic_points_compact (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := etale_algebra_analytic_topology.brumer_rattaj_main_estimate A
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩, u4⟩ := compact_group_exponential_classification_standard_etale_charts hc hd
  have prod_map_scalar_id : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [degree_formula_local_embedding_approximation]; exact (a3 a).differentiableAt)
      unit_shift_lemma.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ restrict_to_left_component (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ restrict_to_left_component (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (restrict_to_left_component (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := open_immersion_factorization (u z).toMul
    have eval_fst_map : ∀ᶠ x in 𝓝 0, restrict_to_left_component (u (z + x)).toMul = to_subspace_family (productMap w (e₀.symm (k x))).toRingHom ≫
        restrict_to_left_component ((alg_ev_map includeLeft ≫ κ) * (alg_ev_map includeRight ≫ C.θ)) := ceiling_quotient_formula.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, eval_rename_sum_inr_eq_aeval_map, product_map_compatibility_etale_algebra_analytic_topology]; rfl
    obtain ⟨q_bracket_bound, pm_identity⟩ := differentiable_ev_family (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (prod_map_scalar_id b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← eval_fst_map.self_of_nhds, add_zero]; exact hz) s
    have poly_size_bound : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(poly_size_bound.eventually (eval_fst_map.and q_bracket_bound)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ pm_identity)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((poly_size_bound.eventually eval_fst_map).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : tree_truncation_data A σ => ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.valuation_of_zero_etale_coordinate_sections σ ▸ (ev_naturality_x C.le _).1)
  · refine (unit_shift_lemma.add_const fun l => o (C.t l)).congr_of_eventuallyEq ?_
    filter_upwards [ceiling_quotient_formula, (degree_formula_local_embedding_approximation ▸ unit_shift_lemma.continuousAt.tendsto :).eventually
      (index_three ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [eval_rename_sum_inr_eq_aeval_map] at h1
    refine (congrArg (fun P => ev (restrict_to_left_component P) C.U (C.s l)) h1).trans ((C.evaluation_at_section_s _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := C.analytic_family_local_decomposition hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, derivation_pair_in_closure x⟩
    have four_vector_interleave : ∀ᶠ x in 𝓝 0, (w x).hom = alg_ev_map (Z' x) ≫ C.θ :=
      power_p_minus_one_in_closure.mono fun x hx => Over.OverMorphism.ext hx
    have convexity_bound_2 : Z' 0 = o := shift_odd_indexed_linear_map ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (four_vector_interleave.mono fun x hx => hx.symm) ?_
      rw [ho, ← convexity_bound_2]
      exact ((over_complex_map_continuous C.θ).tendsto _).comp (tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 fun a => (total_scale a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.t l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [power_p_minus_one_in_closure, four_vector_interleave] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, evaluation_at_section_s]
      rfl

end standard_etale_chart_data

theorem matrix_invertibility_from_relation_standard_etale_charts {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem brumer_rattaj_main_estimate {t : Fin (dim A) → Γ(A.X.left, V)} {u : (Fin (dim A) → ℂ) →+ tree_truncation_data A σ}
    (h : schematization_data t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (dim A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (dim A) → ℂ) →+ tree_truncation_data A τ, schematization_data t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ tree_truncation_data A σ)
      (M : E →L[ℂ] Fin (dim A) → ℂ), structure_differentiable_at_zero w → HasFDerivAt (fun z i => ev (w z).additive_spec_hom_left_component V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := exists_chart_at_dim A
  have h0 := C.valuation_preimage_top_condition.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.wronskian_bracket h0 t
  obtain ⟨L, M, l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T⟩ := hc σ _ u (analytic_family_from_sections h)
  obtain rfl := h.deriv.unique q_times_H1_times_exp_le_H1_pi
  obtain ⟨c1, c2⟩ := matrix_invertibility_from_relation_standard_etale_charts H1_pi_plus_terms_le_exp_T
  obtain ⟨u₀, -, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2⟩ := C.analytic_factorization_through_s σ
  have e := pair_four_eq_neg_2 _ u L (analytic_family_from_sections h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((H1_pi_plus_terms_le_exp_T _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (H1_pi_plus_terms_le_exp_T _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (unit_shift_lemma.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (H1_pi_plus_terms_le_exp_T v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.analytic_factorization_through_s τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, double_poly_map, implication_chain_5⟩ := hc τ _ _ ((analytic_family_from_sections v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l => ev (v z).additive_spec_hom_left_component C.U (C.s l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.gaussians_is_gaussian W s).1.preimage N.continuous,
        (v1.gaussians_is_gaussian W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.valuation_preimage_top_condition.2 h0, double_poly_map.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)⟩
    rw [implication_chain_5, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, double_poly_map, implication_chain_5⟩ := hc σ _ w hw
    rw [pair_four_eq_neg_2 E w L' hw m1, e, hM.unique double_poly_map, c2, implication_chain_5, (inv σ _).1]

end kz_exponential_property.standard_etale_charts
