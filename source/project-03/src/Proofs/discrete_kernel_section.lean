import Proofs.etale_chart_factorization
import Proofs.standard_etale_chart

namespace kz_exponential_property.standard_etale_charts

open galois_stabilizer_arithmetic Filter Topology CategoryTheory AlgebraicGeometry approximation_spec_factorization etale_algebra_analytic_topology MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem surjective_discrete_kernel_section {F : Type} [Field F] {n : ℕ} {A : proper_integral_group_object_galois_stabilizer_arithmetic F} (C : standard_etale_chart_data A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ tree_truncation_data A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).additive_spec_hom_left_component ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).additive_spec_hom_left_component W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, shift_odd_indexed_linear_map⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = alg_ev_map o ≫ C.θ := by rw [shift_odd_indexed_linear_map, over_hom_comp, Category.assoc, ← C.one, MonObj.comp_one]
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
    refine analyticAt_pi_iff.2 fun l => ((((morphism_evaluation_at_points (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((morphism_evaluation_at_points f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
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
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩, -⟩ := compact_group_exponential_classification_standard_etale_charts hc hd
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
  exact ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, key⟩

end kz_exponential_property.standard_etale_charts
