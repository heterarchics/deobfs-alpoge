import Proofs.hypothesis_chain_props

noncomputable section

open Set

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma alg_hom_val_on_subalgebra [Algebra k ℂ] {A : Subalgebra k K} (φ : complex_points_of_subalgebra A) {s : K} (hs : s ∈ A) :
    φ.val s = (show A →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [complex_points_of_subalgebra.val, hs]

private lemma alg_hom_val_outside_subalgebra [Algebra k ℂ] {A : Subalgebra k K} (φ : complex_points_of_subalgebra A) {s : K} (hs : s ∉ A) :
    φ.val s = 0 := by
  simp [complex_points_of_subalgebra.val, hs]

private def mv_polynomial_eval_to_adjoin (x : ι → K) : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) :=
  MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma mv_eval_to_adjoin_coeq (x : ι → K) (h : MvPolynomial ι k) :
    (mv_polynomial_eval_to_adjoin x h : K) = MvPolynomial.aeval x h := by
  rw [mv_polynomial_eval_to_adjoin, ← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma mv_eval_to_adjoin_surjective (x : ι → K) : Function.Surjective (mv_polynomial_eval_to_adjoin (k := k) x) := by
  intro y
  have hy : (y : K) ∈ (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, Subtype.ext ((mv_eval_to_adjoin_coeq x h).trans hh)⟩

private lemma valuation_commutes_with_aeval_algebraic_independence_derivations_2 [Algebra k ℂ] (x : ι → K) (φ : complex_points_of_subalgebra (Algebra.adjoin k (range x))) (h : MvPolynomial ι k) :
    φ.val (MvPolynomial.aeval x h) = MvPolynomial.aeval (complex_points_of_subalgebra.evaluate_tag x φ) h := by
  have hm : MvPolynomial.aeval x h ∈ Algebra.adjoin k (range x) := by
    rw [← mv_eval_to_adjoin_coeq]; exact (mv_polynomial_eval_to_adjoin x h).2
  rw [alg_hom_val_on_subalgebra φ hm]
  have : (⟨MvPolynomial.aeval x h, hm⟩ : Algebra.adjoin k (range x)) = mv_polynomial_eval_to_adjoin x h :=
    Subtype.ext (mv_eval_to_adjoin_coeq x h).symm
  rw [this, mv_polynomial_eval_to_adjoin, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f h) (funext fun i => (alg_hom_val_on_subalgebra φ _).symm)

private lemma aeval_continuous_discriminant_height_main [Algebra k ℂ] (h : MvPolynomial ι k) :
    Continuous fun v : ι → ℂ => MvPolynomial.aeval v h := by
  have : (fun v : ι → ℂ => MvPolynomial.aeval v h) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) h) := by
    funext v; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem adjoin_closed_embedding_with_zero_set : adjoin_is_closed_embedding_with_zero_set := by
  intro k K ι _ _ _ _ A x hA
  subst hA
  classical
  let pre : K → MvPolynomial ι k := fun s =>
    if hs : s ∈ Algebra.adjoin k (range x) then (mv_eval_to_adjoin_surjective (k := k) x ⟨s, hs⟩).choose else 0
  let G : (ι → ℂ) → K → ℂ := fun v s =>
    if s ∈ Algebra.adjoin k (range x) then MvPolynomial.aeval v (pre s) else 0
  have hG : Continuous G := by
    refine continuous_pi fun s => ?_
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]; exact aeval_continuous_discriminant_height_main _
    · simp only [G, hs, ite_false]; exact continuous_const
  have h_group : ∀ φ : complex_points_of_subalgebra (Algebra.adjoin k (range x)), G (complex_points_of_subalgebra.evaluate_tag x φ) = fun s => φ.val s := by
    intro φ; funext s
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]
      rw [← valuation_commutes_with_aeval_algebraic_independence_derivations_2]
      congr 1
      have := (mv_eval_to_adjoin_surjective (k := k) x ⟨s, hs⟩).choose_spec
      simp only [pre, hs, ↓reduceDIte]
      rw [← mv_eval_to_adjoin_coeq, this]
    · simp only [G, hs, ite_false]; exact (alg_hom_val_outside_subalgebra φ hs).symm
  have hind : Topology.IsInducing (fun φ : complex_points_of_subalgebra (Algebra.adjoin k (range x)) => fun s => φ.val s) :=
    ⟨rfl⟩
  have hcont : Continuous (complex_points_of_subalgebra.evaluate_tag x : complex_points_of_subalgebra (Algebra.adjoin k (range x)) → ι → ℂ) :=
    continuous_pi fun i => (continuous_apply (x i)).comp hind.continuous
  have hinj : Function.Injective (complex_points_of_subalgebra.evaluate_tag x : complex_points_of_subalgebra (Algebra.adjoin k (range x)) → ι → ℂ) := by
    intro φ ψ e
    have frame_derivative_formula := congrArg G e
    rw [h_group, h_group] at frame_derivative_formula
    refine AlgHom.ext fun y => ?_
    have := congrFun frame_derivative_formula y
    rwa [alg_hom_val_on_subalgebra φ y.2, alg_hom_val_on_subalgebra ψ y.2] at this
  have hrange : range (complex_points_of_subalgebra.evaluate_tag x : complex_points_of_subalgebra (Algebra.adjoin k (range x)) → ι → ℂ) =
      {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩ h hh
      rw [← valuation_commutes_with_aeval_algebraic_independence_derivations_2, hh, alg_hom_val_on_subalgebra φ (Subalgebra.zero_mem _)]
      exact map_zero (show Algebra.adjoin k (range x) →ₐ[k] ℂ from φ)
    · intro frame_derivative_formula
      have existence_of_differentiable_determinant_function : ∀ h ∈ RingHom.ker (mv_polynomial_eval_to_adjoin (k := k) x), MvPolynomial.aeval v h = 0 := by
        intro h hh
        apply frame_derivative_formula
        rw [← mv_eval_to_adjoin_coeq, RingHom.mem_ker.mp hh]; rfl
      let φ : complex_points_of_subalgebra (Algebra.adjoin k (range x)) :=
        (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) existence_of_differentiable_determinant_function).comp
          (Ideal.quotientKerAlgEquivOfSurjective (mv_eval_to_adjoin_surjective (k := k) x)).symm.toAlgHom
      refine ⟨φ, funext fun i => ?_⟩
      have hx : (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range x)) =
          mv_polynomial_eval_to_adjoin x (MvPolynomial.X i) := by
        rw [mv_polynomial_eval_to_adjoin, MvPolynomial.aeval_X]
      simp only [complex_points_of_subalgebra.evaluate_tag]
      rw [alg_hom_val_on_subalgebra φ (Algebra.subset_adjoin ⟨i, rfl⟩), hx]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.liftₐ_apply]
      exact MvPolynomial.aeval_X v i
  have hclosed : IsClosed (range (complex_points_of_subalgebra.evaluate_tag x : complex_points_of_subalgebra (Algebra.adjoin k (range x)) → ι → ℂ)) := by
    rw [hrange]
    have : {v : ι → ℂ | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} =
        ⋂ h : MvPolynomial ι k, ⋂ _ : MvPolynomial.aeval x h = 0, {v | MvPolynomial.aeval v h = 0} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (aeval_continuous_discriminant_height_main h) continuous_const
  have h_is_inducing : Topology.IsInducing (complex_points_of_subalgebra.evaluate_tag x : complex_points_of_subalgebra (Algebra.adjoin k (range x)) → ι → ℂ) :=
    Topology.IsInducing.of_comp hcont hG (by
      have : G ∘ complex_points_of_subalgebra.evaluate_tag x = fun φ : complex_points_of_subalgebra (Algebra.adjoin k (range x)) => fun s => φ.val s :=
        funext h_group
      rw [this]; exact hind)
  exact ⟨⟨⟨h_is_inducing, hinj⟩, hclosed⟩, hrange⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
