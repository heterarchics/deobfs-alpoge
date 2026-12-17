import Proofs.viscosity_solution_equiv
import Proofs.homogeneous_poly_analysis
import Proofs.independent_gradient_equations
import Proofs.cofactor_expansion_homogeneity
import Proofs.cone_analytic_extension
import Proofs.analytic_cone_surjectivity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

private lemma cone_slice_is_compact (C : Cone N n) : IsCompact {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h_set_eq_singleton : {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1} =
        {y | squared_norm_sum_main_multivariable_approximation y = 1} ∩ ⋂ j, {y | MvPolynomial.eval y (C.eqn j) = 0} := by
      ext y
      simp only [Cone.cone_set, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨-, h⟩, h1⟩
        exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨?_, h⟩, h1⟩
        rintro rfl
        simp [squared_norm_sum_main_multivariable_approximation] at h1
    rw [h_set_eq_singleton]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    unfold squared_norm_sum_main_multivariable_approximation
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : complex_vector_main_multivariable_approximation N)) (r := 1)).subset ?_
    rintro y ⟨-, h1⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖y i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation y :=
      Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (y i)]

private lemma cone_orthogonal_complement_ker (C : Cone N n) (y V : complex_vector_main_multivariable_approximation N) :
    C.busemann_retraction_structure y V ↔ V ∈ LinearMap.ker (Matrix.of fun j => braid_vector (C.eqn j) y).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

private lemma cone_base_scaling_preserves_orthogonal (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (c : ℂ) (hc : c ≠ 0) :
    c • y ∈ C.cone_set ∧ ∀ V, C.busemann_retraction_structure y V → C.busemann_retraction_structure (c • y) V := by
  refine ⟨⟨smul_ne_zero hc hy.1, fun j => ?_⟩, fun V hV j => ?_⟩
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [homogeneous_poly_analysis.homogeneous_poly_eval_scaling_homogeneous_poly_analysis he, hy.2 j, mul_zero]
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [homogeneous_poly_analysis.homogeneous_poly_gradient_scaling he, smul_dotProduct, hV j, smul_zero]

private lemma cone_base_self_orthogonal (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) : C.busemann_retraction_structure y y := fun j => by
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [homogeneous_poly_analysis.euler_homogeneous_polynomial he, hy.2 j, mul_zero]

private lemma chain_factorization (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    ∃ V : Fin n → complex_vector_main_multivariable_approximation N, C.matrix_submodule_retraction y (Fin.cons y V) := by
  set T := LinearMap.ker (Matrix.of fun j => braid_vector (C.eqn j) y).mulVecLin with hT
  have hyT : y ∈ T := (cone_orthogonal_complement_ker C y y).1 (cone_base_self_orthogonal C hy)
  have hfin : Module.finrank ℂ T = n + 1 := gradient_system_rank.jacobian_kernel_dim_at_point C hy
  have key : ∀ k ≤ n, ∃ v : Fin (k + 1) → T, LinearIndependent ℂ v ∧ v 0 = ⟨y, hyT⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨y, hyT⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.2 fun h => hy.1 (congrArg Subtype.val h)
    | succ k ih =>
      obtain ⟨v, boolean_component_weight, h0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank boolean_component_weight (by rw [hfin]; omega)
      refine ⟨Fin.snoc v x, hx, ?_⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  obtain ⟨v, boolean_component_weight, h0⟩ := key n le_rfl
  refine ⟨fun j => (v j.succ : complex_vector_main_multivariable_approximation N), hy, fun a => ?_, ?_⟩
  · refine (cone_orthogonal_complement_ker C y _).2 ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hyT
    · exact (v j.succ).2
  · have hcons : (Fin.cons y fun j => (v j.succ : complex_vector_main_multivariable_approximation N) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) = T.subtype ∘ v := by
      ext1 a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [h0]
      · simp
    rw [hcons]
    exact boolean_component_weight.map' T.subtype T.ker_subtype

private lemma cone_orthogonal_in_span (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (B : Fin (n + 1) → complex_vector_main_multivariable_approximation N)
    (hB : C.matrix_submodule_retraction y B) (V : complex_vector_main_multivariable_approximation N) (hV : C.busemann_retraction_structure y V) : V ∈ Submodule.span ℂ (Set.range B) := by
  have hle : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker (Matrix.of fun j => braid_vector (C.eqn j) y).mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (cone_orthogonal_complement_ker C y _).1 (hB.2.1 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hB.2.2, Fintype.card_fin, gradient_system_rank.jacobian_kernel_dim_at_point C hy])
  rw [heq]
  exact (cone_orthogonal_complement_ker C y V).1 hV

theorem homogeneous_fiber_properties_main_result : cone_regularization_property := by
  intro N n C
  refine ⟨cone_slice_is_compact C, cofactor_homogeneity.cone_has_homogeneous_polynomial_generators C, fun y hy =>
    ⟨cone_base_scaling_preserves_orthogonal C hy, chain_factorization C hy, fun B hB V hV => cone_orthogonal_in_span C hy B hB V hV,
      fun V hV => cone_analytic_extension_2.cone_analytic_extension C V hV, ?_⟩⟩
  intro χ t₀ hχ h0 hF
  subst h0
  exact analytic_cone_surjectivity.analytic_cone_local_surjectivity C χ t₀ hχ hF

end bounded_height_framework.main_multivariable_approximation
