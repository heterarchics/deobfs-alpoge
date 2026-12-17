import Proofs.local_analytic_factorization
import Proofs.homogeneous_poly_identities
import Proofs.analytic_eval_euler

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace edge_valuation_dichotomy

theorem det_analytic_at_gaussian_approximation {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [DecidableEq ι] {M : B → Matrix ι ι ℂ}
    {x : B} (h : ∀ i j, AnalyticAt ℂ (fun q => M q i j) x) : AnalyticAt ℂ (fun q => (M q).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem pderiv_analytic_at {N k d : ℕ} {U : Set (E k)} (o : IsOpen U) {f : E k → hermitian_complex_structure N} (h : coefficients_analytic_on U f)
    (hd : ∀ y ∈ U, (f y).IsHomogeneous d) (q : E N × E k) (m : q.2 ∈ U) (i : Fin N) :
    AnalyticAt ℂ (fun q : E N × E k => eval q.1 (pderiv i (f q.2))) q := by
  refine valuation_shifted_count.and_of_pred (d := d - 1) (f := fun y => pderiv i (f y)) o (fun α y hy => ?_) (fun y hy => (hd y hy).pderiv) q m
  simp only [coeff_pderiv]
  exact (h _ y hy).mul analyticAt_const

end edge_valuation_dichotomy

open edge_valuation_dichotomy in
theorem analytic_homogeneity_implies_opaque_condition : analytic_homogeneity_condition := by
  intro σ J J' p U G G' P hc y hy x β
  have o := hc.base.isOpen
  have algebra_extension_property_valuation_approximation_main : ∀ y ∈ U, ((P y).h β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).1
  have exists_derivative_operator : ∀ y ∈ U, ((P y).u β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).2.1
  have h_homogeneous_psi : ∀ i j, ∀ y ∈ U, ((P y).ψ β i j).IsHomogeneous σ.e := fun i j y hy => (((hc.patch y hy).hom β).2.2 i).2 j
  have recursive_sequence_def := valuation_shifted_count.and_of_pred o (hc.holo β).1 algebra_extension_property_valuation_approximation_main (x, y) hy
  have property_N := valuation_shifted_count.and_of_pred o (hc.holo β).2.1 exists_derivative_operator (x, y) hy
  have det_and_pred := fun i j => valuation_shifted_count.and_of_pred o ((hc.holo β).2.2 i j) (h_homogeneous_psi i j) (x, y) hy
  have polynomial_hom_add_variable := pderiv_analytic_at o (hc.holo β).1 algebra_extension_property_valuation_approximation_main (x, y) hy
  have h_pderiv_analytic := fun i j => pderiv_analytic_at o ((hc.holo β).2.2 i j) (h_homogeneous_psi i j) (x, y) hy
  refine ⟨recursive_sequence_def, fun a ha => ⟨Box_g6_eval.lie_tangent_space (algebra_extension_property_valuation_approximation_main y hy) a x, ?_⟩, fun h0 => ⟨fun i => ?_, fun w => ?_⟩⟩
  · funext i j
    show eval (a • x) ((P y).ψ β i j) / eval (a • x) ((P y).h β) = eval x ((P y).ψ β i j) / eval x ((P y).h β)
    rw [Box_g6_eval.lie_tangent_space (algebra_extension_property_valuation_approximation_main y hy), Box_g6_eval.lie_tangent_space (h_homogeneous_psi i j y hy), mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  · exact AnalyticAt.pi fun j => (det_and_pred i j).div recursive_sequence_def h0
  · have B : ∀ {g : E σ.N' × E p → ℂ}, AnalyticAt ℂ g (x, y) →
        AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => g q.1) ((x, y), w) := fun h =>
      AnalyticAt.comp (f := Prod.fst) (x := ((x, y), w)) h analyticAt_fst
    have W : ∀ a m, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => q.2 a m) ((x, y), w) :=
      fun a m => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.N' => ℂ) m).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.r × Fin σ.n => E σ.N') a).analyticAt _).comp analyticAt_snd)
    unfold algebraic_patch_data.eval_2
    simp only [eval₂_id, map_sub, map_mul]
    refine (B (property_N.div recursive_sequence_def h0)).mul (det_analytic_at_gaussian_approximation fun a b => ?_)
    simp only [Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun m _ => AnalyticAt.mul ?_ (W a m)
    exact B (((recursive_sequence_def.mul (h_pderiv_analytic _ _ m)).sub ((det_and_pred _ _).mul (polynomial_hom_add_variable m))).div (recursive_sequence_def.pow 2) (pow_ne_zero 2 h0))

end ideal_saturation_main_theorems.spectral_sl2_analytic
