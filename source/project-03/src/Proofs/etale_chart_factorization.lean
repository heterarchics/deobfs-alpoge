import Proofs.over_spec_factorization
import Proofs.etale_local_analytic_coords
import Proofs.power_map_lift_point

namespace galois_stabilizer_arithmetic.etale_algebra_analytic_topology

open CategoryTheory AlgebraicGeometry MonObj approximation_spec_factorization Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem standard_etale_open_immersion_factorization (A : proper_integral_group_object_galois_stabilizer_arithmetic F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : over_spec_of F S ⟶ A.X)
    (_ : IsOpenImmersion (restrict_to_left_component θ)) (o : S →ₐ[F] ℂ), 1 = alg_ev_map o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := open_immersion_factorization (1 : over_spec_of F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : restrict_to_left_component θ ≫ A.X.hom = to_subspace_family (algebraMap F R) := Over.w θ
  have h1 : Smooth (to_subspace_family (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, alg_ev_map (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (to_subspace_family (algebraMap R (Localization.Away f)) ≫ restrict_to_left_component θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← over_hom_comp]
  congr 2
  ext a
  simp

theorem brumer_rattaj_main_estimate (A : proper_integral_group_object_galois_stabilizer_arithmetic F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (over_spec_of F ℂ ⟶ A.X) (Fin g → ℂ)),
    triple_valuation_structure e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : over_spec_of F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (over_spec_of F ℂ ⟶ A.X) → (over_spec_of F ℂ ⟶ A.X), (∀ P, to_subspace_family (starRingEnd ℂ) ≫ restrict_to_left_component P = restrict_to_left_component (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := standard_etale_open_immersion_factorization A
  obtain ⟨t, e₀, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := standard_etale_local_coords (n := n) o
  have index_three : e₀ o = 0 := funext fun l => by simp [a2]
  have exponential_size_bound : e₀.symm 0 = o := by rw [← index_three, e₀.left_inv a1]
  obtain ⟨e, e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ : ∃ e : OpenPartialHomeomorph (over_spec_of F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (alg_ev_map w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = alg_ev_map (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (is_open_embedding_algebra_map θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (is_open_embedding_algebra_map θ), fun _ => rfl⟩
  have cone_eval_polynomial_analytic : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : over_spec_of F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      alg_ev_map (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (alg_ev_map (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z morphism_evaluation_at_points h1
    obtain ⟨f, g, k, h0, -, h2⟩ := implies_loc θ h (congrArg restrict_to_left_component (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((morphism_evaluation_at_points (g (t l))).div ((morphism_evaluation_at_points f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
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
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : over_spec_of F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨to_subspace_family o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (restrict_to_left_component θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (restrict_to_left_component θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := basic_open_witness (h2.preimage (restrict_to_left_component θ).continuous) h3
      refine h4 (a_le_t_minus_invR_times_J_with_Q hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(over_complex_map_continuous θ).continuousAt.preimage_mem_nhds (ho ▸ nth_power_map_range_is_nhds hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra reduction_coordinate_height_dichotomy
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit reduction_coordinate_height_dichotomy))
        ⟨restrict_to_left_component Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => restrict_to_left_component P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := lift_point_through_surjective_finite_type φ.left (restrict_to_left_component P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [eval_rename_sum_inr_eq_aeval_map, Category.assoc]
    exact (cone_eval_polynomial_analytic _ _ a3 (by rw [exponential_size_bound, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : over_spec_of F ℂ ⟶ A.X, restrict_to_left_component P ≫ A.X.hom = to_subspace_family (algebraMap F ℂ) := fun P => Over.w P
    have h1 : to_subspace_family ((starRingEnd ℂ).comp (algebraMap F ℂ)) = to_subspace_family (algebraMap F ℂ) := by
      rw [spec_map_of_ring_hom_comp, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (spec_map_injective_approximation_spec_factorization h1)⟩
    have h2 : ∀ P, c P = alg_ev_map s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (is_open_embedding_algebra_map θ).injective (by
      simp only [over_hom_comp, Category.assoc, ← ho, comp_one])
    constructor
    · refine over_complex_continuity_criterion fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← over_hom_comp]
      exact (over_complex_map_continuous h).comp (pair_shift.continuous_iff.2 (continuous_pi fun a => (evaluation_continuous_etale_algebra_analytic_topology a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [index_three ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [eval_rename_sum_inr_eq_aeval_map, h2, ← Category.assoc, ← over_hom_comp, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end galois_stabilizer_arithmetic.etale_algebra_analytic_topology
