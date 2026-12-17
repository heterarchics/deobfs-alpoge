import Proofs.fisher_metric_correction
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.valuation_shifted_count
open Filter Topology Set MvPolynomial derivation_frame_existence Module
open scoped ComplexOrder

variable {N k n d : ℕ}

theorem eval_differentiable_and_fderiv (P : hermitian_complex_structure N) (z : E N) : DifferentiableAt ℂ (fun z : E N => eval z P) z ∧
    ∀ w, fderiv ℂ (fun z : E N => eval z P) z w = ∑ i, eval z (pderiv i P) * w i := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact ⟨hp.1.add hq.1, fun w => by rw [fderiv_fun_add hp.1 hq.1, add_apply, hp.2, hq.2]⟩
  | mul_X p i hp =>
    have h := hp.1.hasFDerivAt.mul (hasFDerivAt_apply (𝕜 := ℂ) i z)
    simp only [map_mul, eval_X]
    refine ⟨h.differentiableAt, fun w => (DFunLike.congr_fun h.fderiv w).trans ?_⟩
    simp [hp.2, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (eval z)]

theorem and_of_pred {U : Set (E k)} (o : IsOpen U) {f : E k → hermitian_complex_structure N} (h : coefficients_analytic_on U f) (hd : ∀ y ∈ U, (f y).IsHomogeneous d)
    (q : E N × E k) (m : q.2 ∈ U) : AnalyticAt ℂ (fun q : E N × E k => eval q.1 (f q.2)) q := by
  refine AnalyticAt.congr (f := fun q : E N × E k => ∑ α ∈ bounded_multi_indices N d, (f q.2).coeff α * ∏ i, q.1 i ^ α i)
    (Finset.analyticAt_fun_sum _ fun α _ => ((h α _ m).comp analyticAt_snd).mul (Finset.analyticAt_fun_prod _ fun i _ =>
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp analyticAt_fst).pow _)) ?_
  filter_upwards [(continuous_snd.tendsto q).eventually (o.mem_nhds m)] with r a
  rw [eval_eq']
  refine (Finset.sum_subset (fun α b => ?_) fun α _ b => by rw [notMem_support_iff.1 b, zero_mul]).symm
  have : (Finsupp.weight fun _ => 1) α = d := hd _ a (mem_support_iff.1 b)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  exact Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩

theorem euler_relation_homogeneous {P : hermitian_complex_structure N} (h : P.IsHomogeneous d) {z : E N} (z0 : eval z P = 0) : ∑ i, eval z (pderiv i P) * z i = 0 := by
  have := congrArg (eval z) h.sum_X_mul_pderiv
  simpa [z0, mul_comm] using this

noncomputable def f_zero_distance (l : E N) : E N →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  ⟨⟨inner_product_def l, fun _ _ => dotProduct_add _ _ _⟩, fun a w => dotProduct_smul a (star l) w⟩

theorem dot_product_self_nonzero {x : E N} (h : x ≠ 0) : inner_product_def x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)

theorem linear_map_preserves_reduction {c : ℕ} (hc : c + (n + 1) = N) (M : Matrix (Fin c) (Fin N) ℂ) (κ : Fin c → Fin N) (h : (M.submatrix id κ).det ≠ 0)
    {x : E N} (x0 : x ≠ 0) (hx : M.mulVec x = 0) : ∃ (l : E N) (L : E N →L[ℂ] E n) (T : E N ≃L[ℂ] E c × ℂ × E n),
      inner_product_def l x = 1 ∧ ∀ w, T w = (M.mulVec w, inner_product_def l w, L w) := by
  obtain ⟨l, hl⟩ : ∃ l, inner_product_def l x = 1 := ⟨star (inner_product_def x x)⁻¹ • x, by
    rw [inner_product_def, star_smul, star_star, smul_dotProduct]
    exact inv_mul_cancel₀ (dot_product_self_nonzero x0)⟩
  let A : E N →ₗ[ℂ] E c × ℂ := M.mulVecLin.prod (f_zero_distance l).toLinearMap
  have coeff_map_sum : LinearMap.range A = ⊤ := LinearMap.range_eq_top.2 fun ⟨b, a⟩ => by
    obtain ⟨v, ratio_le_sum_cross⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit) b
    have e : M.mulVec (∑ j, v j • Pi.single (κ j) 1) = b := by
      rw [← ratio_le_sum_cross, Matrix.mulVec_sum]
      ext i
      simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Finset.sum_apply]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨∑ j, v j • Pi.single (κ j) 1 + (a - inner_product_def l (∑ j, v j • Pi.single (κ j) 1)) • x, ?_⟩
    rw [map_add, map_smul]
    change (M.mulVec _, inner_product_def l _) + _ • (M.mulVec x, inner_product_def l x) = _
    rw [e, hx, hl]
    simp
  have prod_map_scalar_id : finrank ℂ (LinearMap.ker A) = finrank ℂ (E n) := by
    have := A.finrank_range_add_finrank_ker
    rw [coeff_map_sum] at this
    simp at this ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ prod_map_scalar_id
  obtain ⟨L, hL⟩ := LinearMap.exists_extend e.toLinearMap
  let T : E N →ₗ[ℂ] E c × ℂ × E n := M.mulVecLin.prod ((f_zero_distance l).toLinearMap.prod L)
  have nat_log_eval : Function.Injective T := (injective_iff_map_eq_zero _).2 fun w z => by
    have m : w ∈ LinearMap.ker A := Prod.ext (congrArg (·.1) z) (congrArg (·.2.1) z)
    exact congrArg Subtype.val (e.map_eq_zero_iff.1 ((DFunLike.congr_fun hL ⟨w, m⟩).symm.trans (congrArg (·.2.2) z)))
  exact ⟨l, LinearMap.toContinuousLinearMap L, (T.linearEquivOfInjective nat_log_eval (by simp; omega)).toContinuousLinearEquiv, hl,
    fun _ => rfl⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic.valuation_shifted_count
