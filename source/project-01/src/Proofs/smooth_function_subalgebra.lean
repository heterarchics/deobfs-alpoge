module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def smooth_function_subalgebra_ring_localization_derivation (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def smooth_function_subalgebra_ring_localization_derivation.mk_2 (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : smooth_function_subalgebra_ring_localization_derivation U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f : smooth_function_subalgebra_ring_localization_derivation U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem smooth_function_subalgebra_ring_localization_derivation.extend_coe_x (f : smooth_function_subalgebra_ring_localization_derivation U) (x : U) : smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem smooth_function_subalgebra_ring_localization_derivation.extend_contDiff (f : smooth_function_subalgebra_ring_localization_derivation U) : ContDiffOn ℂ ∞ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem smooth_function_subalgebra_ring_localization_derivation.extend_differentiable (f : smooth_function_subalgebra_ring_localization_derivation U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) x :=
  ((smooth_function_subalgebra_ring_localization_derivation.extend_contDiff f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem smooth_function_subalgebra_ring_localization_derivation.continuous_2 (f : smooth_function_subalgebra_ring_localization_derivation U) : Continuous f.1 := by
  have h := (smooth_function_subalgebra_ring_localization_derivation.extend_contDiff f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem smooth_function_subalgebra_ring_localization_derivation.fderiv_eq_2 (f : smooth_function_subalgebra_ring_localization_derivation U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem smooth_function_subalgebra_ring_localization_derivation.fderiv_contDiff (f : smooth_function_subalgebra_ring_localization_derivation U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) x v) U := by
  exact ((smooth_function_subalgebra_ring_localization_derivation.extend_contDiff f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def smooth_function_subalgebra_ring_localization_derivation.derivation (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (smooth_function_subalgebra_ring_localization_derivation U) (smooth_function_subalgebra_ring_localization_derivation U) where
  toFun f := smooth_function_subalgebra_ring_localization_derivation.mk_2 _ (smooth_function_subalgebra_ring_localization_derivation.fderiv_contDiff f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f + g)) x v =
      fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) x v + fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension g) x v
    rw [smooth_function_subalgebra_ring_localization_derivation.fderiv_eq_2 (f + g) (F := smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f + smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension g)
      (fun y => by simp) x, ((smooth_function_subalgebra_ring_localization_derivation.extend_differentiable f x.2).hasFDerivAt.add
      (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (c • f)) x v = c * fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) x v
    rw [smooth_function_subalgebra_ring_localization_derivation.fderiv_eq_2 (c • f) (F := fun y => c * smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f y) (fun y => by simp) x,
      ((smooth_function_subalgebra_ring_localization_derivation.extend_differentiable f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension 1) x v = 0 by
    rw [smooth_function_subalgebra_ring_localization_derivation.fderiv_eq_2 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f * g)) x v =
      f.1 x * fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension g) x v + g.1 x * fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) x v by
    rw [smooth_function_subalgebra_ring_localization_derivation.fderiv_eq_2 (f * g) (F := smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f * smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension g)
      (fun y => by simp) x, ((smooth_function_subalgebra_ring_localization_derivation.extend_differentiable f x.2).hasFDerivAt.mul
      (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable g x.2).hasFDerivAt).fderiv]
    simp

theorem smooth_function_subalgebra_ring_localization_derivation.derivation_apply_eq_underlying_map (v : ι → ℂ) (f : smooth_function_subalgebra_ring_localization_derivation U) (x : U) :
    (smooth_function_subalgebra_ring_localization_derivation.derivation U v f).1 x = fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) x v := rfl

theorem smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at (v : ι → ℂ) (f : smooth_function_subalgebra_ring_localization_derivation U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (smooth_function_subalgebra_ring_localization_derivation.derivation U v f).1 x = d := by
  rw [smooth_function_subalgebra_ring_localization_derivation.derivation_apply_eq_underlying_map, smooth_function_subalgebra_ring_localization_derivation.fderiv_eq_2 f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring (x : U) : smooth_function_subalgebra_ring_localization_derivation U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (smooth_function_subalgebra_ring_localization_derivation U).val

def smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    smooth_function_subalgebra_ring_localization_derivation V →ₐ[ℂ] smooth_function_subalgebra_ring_localization_derivation U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f (Φ x),
    (smooth_function_subalgebra_ring_localization_derivation.extend_contDiff f).comp hΦ hm, fun x => (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def smooth_function_subalgebra_ring_localization_derivation.det_ratio_def [DecidableEq ι] (f : ι → smooth_function_subalgebra_ring_localization_derivation U) : smooth_function_subalgebra_ring_localization_derivation U :=
  (Matrix.of fun s t : ι => smooth_function_subalgebra_ring_localization_derivation.derivation U (Pi.single t 1) (f s)).det

theorem smooth_function_subalgebra_ring_localization_derivation.wronskian_determinant_eval [DecidableEq ι] (f : ι → smooth_function_subalgebra_ring_localization_derivation U) (x : U) :
    (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x) (Matrix.of fun s t : ι => smooth_function_subalgebra_ring_localization_derivation.derivation U (Pi.single t 1) (f s))

theorem smooth_function_subalgebra_ring_localization_derivation.wronskian_composition_rule [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → smooth_function_subalgebra_ring_localization_derivation U') (x : U) :
    (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def fun s => smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom Φ hΦ hm (f s)).1 x =
      (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have h_diff_at_6 : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [smooth_function_subalgebra_ring_localization_derivation.wronskian_determinant_eval, smooth_function_subalgebra_ring_localization_derivation.wronskian_determinant_eval, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have bilinear_form_sub_left : ∀ y : U, (smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom Φ hΦ hm (f s)).1 y = (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f s) ∘ Φ) y :=
    fun y => (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, smooth_function_subalgebra_ring_localization_derivation.fderiv_eq_2 _ bilinear_form_sub_left x,
    fderiv_comp (x : ι → ℂ) (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable (f s) (hm x.2)) h_diff_at_6]
  simp [LinearMap.toMatrix'_apply, L]

theorem smooth_function_subalgebra_ring_localization_derivation.vanishing_on_convex_set (hU : Convex ℝ (U : Set (ι → ℂ))) (f : smooth_function_subalgebra_ring_localization_derivation U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have h_continuous : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage h_continuous
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ h_theta_mu
    have theta_plus_mu_eq_one : (θ : ℂ) + μ = 1 := by exact_mod_cast h_theta_mu
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * theta_plus_mu_eq_one.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ h_theta_mu
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f (ℓ t)) S := fun t ht =>
    ((smooth_function_subalgebra_ring_localization_derivation.extend_differentiable f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz h_mem_u
    rw [show z = (⟨z, h_mem_u⟩ : U).1 from rfl, smooth_function_subalgebra_ring_localization_derivation.extend_coe_x]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using h_continuous.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem smooth_function_subalgebra_ring_localization_derivation.function_algebra_is_domain (hU : Convex ℝ (U : Set (ι → ℂ))) (kernel_nonzero : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (smooth_function_subalgebra_ring_localization_derivation U) := by
  obtain ⟨x₀, hx₀⟩ := kernel_nonzero
  have : Nontrivial (smooth_function_subalgebra_ring_localization_derivation U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : smooth_function_subalgebra_ring_localization_derivation U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (smooth_function_subalgebra_ring_localization_derivation U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (smooth_function_subalgebra_ring_localization_derivation.vanishing_on_convex_set hU g x ?_)
    filter_upwards [(smooth_function_subalgebra_ring_localization_derivation.continuous_2 f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : smooth_function_subalgebra_ring_localization_derivation U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
