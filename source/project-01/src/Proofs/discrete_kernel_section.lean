import Proofs.etale_chart_factorization
import Proofs.standard_etale_chart

namespace axiom_bundle.standard_etale_charts

open galois_stabilizer_arithmetic Filter Topology CategoryTheory AlgebraicGeometry approximation_spec_factorization etale_algebra_analytic_topology MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem surjective_discrete_kernel_section {F : Type} [Field F] {n : ℕ} {A : proper_integral_group_object_galois_stabilizer_arithmetic F} (C : standard_etale_chart_data A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ valuation_ring_structure A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).additive_spec_hom_left_component ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).additive_spec_hom_left_component W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, shift_odd_indexed_linear_map⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = sqrt_eight_lambda_eta o ≫ C.θ := by rw [shift_odd_indexed_linear_map, over_hom_comp, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := standard_etale_local_chart_standard_etale_charts (n := n) o
  have index_three : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have box_power : e₀.symm 0 = o := by rw [← index_three, e₀.left_inv a1]
  obtain ⟨e, e1, e2, phi_preserves_sum_condition⟩ : ∃ e : OpenPartialHomeomorph (over_spec_of F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (sqrt_eight_lambda_eta w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = sqrt_eight_lambda_eta (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (is_open_embedding_algebra_map C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (is_open_embedding_algebra_map C.θ), fun _ => rfl⟩
  have and_of_pred : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : over_spec_of F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      sqrt_eight_lambda_eta (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (sqrt_eight_lambda_eta (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z morphism_evaluation_at_points h1
    obtain ⟨f, g, k, h0, -, h2⟩ := implies_loc C.θ h (congrArg torus_section (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((morphism_evaluation_at_points (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((morphism_evaluation_at_points f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(morphism_evaluation_at_points f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : smooth_frame_structure e := ⟨e1, by rw [ho, e2, index_three], by
    simp only [phi_preserves_sum_condition, product_map_compatibility_etale_algebra_analytic_topology]
    refine and_of_pred _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← product_map_compatibility_etale_algebra_analytic_topology, Prod.fst_zero, Prod.snd_zero, box_power, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := compactness_covering (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := etale_algebra_analytic_topology.from_avg A
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, ⟨k, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩, -⟩ := compact_group_exponential_classification_standard_etale_charts hc hd
  have prod_map_scalar_id : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [pair_two_eq_add]; exact (a3 a).differentiableAt)
      pair_three_eq_mul.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ torus_section (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ torus_section (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (torus_section (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := open_immersion_factorization (u z).toMul
    have ev_field_point_unit : ∀ᶠ x in 𝓝 0, torus_section (u (z + x)).toMul = card_product_bound_T (productMap w (e₀.symm (k x))).toRingHom ≫
        torus_section ((sqrt_eight_lambda_eta includeLeft ≫ κ) * (sqrt_eight_lambda_eta includeRight ≫ C.θ)) := nat_index_eq.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, phi_preserves_sum_condition, product_map_compatibility_etale_algebra_analytic_topology]; rfl
    obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := differentiable_ev_family (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (prod_map_scalar_id b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev_field_point_unit.self_of_nhds, add_zero]; exact hz) s
    have poly_size_bound : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(poly_size_bound.eventually (ev_field_point_unit.and field_extension_valuation_closure)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ existence_of_t_and_pi)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((poly_size_bound.eventually ev_field_point_unit).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, key⟩

end axiom_bundle.standard_etale_charts
