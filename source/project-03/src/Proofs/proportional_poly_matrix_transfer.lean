import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.analytic_vanishing
import Proofs.analytic_ratio_fundamental_domain
import Proofs.analytic_vanishing_selection
import Proofs.finite_polynomial_stabilizer

namespace lattice_reindexing_linear_maps.is_fourier_type

open transcendence_period_bounds transcendence_period_bounds.B.G
open galois_stabilizer_arithmetic kz_exponential_property Filter Topology Matrix CategoryTheory AlgebraicGeometry
open divisibility_constraints_full (complex_scalar_proportional)
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ tree_truncation_data A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : tree_truncation_data A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem proportional_ratios_equal_module_map_proportional_polynomials {x y : ι → ℂ} (h : complex_scalar_proportional x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem proportional_nonzero_equiv {x y : ι → ℂ} (h : complex_scalar_proportional x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem existence_nonzero_polynomial_vanishing (k : schematization_data t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : quadratic_form_identities.padic_data π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : tree_truncation_data A σ, ⊤ ≤ Q.additive_spec_hom_left_component ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.additive_spec_hom_left_component V (t r)) P = 0 := by
  classical
  have half_rank : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have relation_monotone_zero_level : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp half_rank) i
  have cone_eval_polynomial_analytic : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable isOpen_univ (relation_monotone_zero_level i).differentiableOn a trivial
  obtain ⟨C, hC, affine_transform⟩ := fundamental_domain_compact s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).additive_spec_hom_left_component V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).additive_spec_hom_left_component V (t r)) P = 0 := fun p => by
    refine mv_polynomial_vanishing_on_compact (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact analytic_quotient_meromorphic (cone_eval_polynomial_analytic p.1) (cone_eval_polynomial_analytic p.2)
      | some r => exact evaluation_morphism_property k (t r)
    · obtain ⟨y, hy, m⟩ := affine_transform z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, proportional_ratios_equal_module_map_proportional_polynomials b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, proportional_ratios_equal_module_map_proportional_polynomials b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (cone_eval_polynomial_analytic i z).continuousAt.div (cone_eval_polynomial_analytic j z).continuousAt ((proportional_nonzero_equiv b j).1 n)
  | some r => exact ((k.gaussians_is_gaussian V (t r)).2.differentiableAt ((k.gaussians_is_gaussian V (t r)).1.mem_nhds hQ)).continuousAt

theorem matrix_transfer_under_ring_aut (k : schematization_data t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : quadratic_form_identities.padic_data π f)
    (e' : quadratic_form_identities.padic_data π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → complex_scalar_proportional (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, tree_truncation_data.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := existence_nonzero_polynomial_vanishing k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := analytic_factorization_implies_linear_relation e' (m.comp (κ.comp ((tree_truncation_data.map A _ c').comp u)))
    (τ := fun z r => ev (u z).additive_spec_hom_left_component V (t r)) (analyticAt_pi_iff.2 fun j =>
      ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable (k.gaussians_is_gaussian V (t j)).1 (k.gaussians_is_gaussian V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.gaussians_is_gaussian V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := standard_etale_charts.ev_naturality_x hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.surjective_cover (κ (tree_truncation_data.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (proportional_nonzero_equiv p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (tree_truncation_data.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (proportional_ratios_equal_module_map_proportional_polynomials p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : tree_truncation_data.map A _ c' (u x) = Q := by
    rw [← hx, module_map_composition_commutes (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply tree_truncation_data.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.additive_spec_hom_left_component = _
    simp
  rw [← this]
  rfl

end lattice_reindexing_linear_maps.is_fourier_type
