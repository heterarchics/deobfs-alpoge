module
public import Proofs.generic_fiber_geometry
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

private theorem eval_equals_matrix_mul [Fintype ι] (a : Fin d → ι → ℂ) (x : ι → ℂ) (j : Fin d) :
    eval x (linear_form_from_coefficients a j) = ∑ i, a j i * x i := by
  simp [linear_form_from_coefficients]

private theorem mv_polynomial_eval_continuous_gaussian_theta_transformations {σ : Type} (Q : MvPolynomial σ ℂ) :
    Continuous (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

private theorem mv_polynomial_eval_smooth {σ : Type} [Fintype σ] {n : WithTop ℕ∞} (Q : MvPolynomial σ ℂ) :
    ContDiff ℂ n (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem poly_of_mv_poly_cont_diff {n : WithTop ℕ∞} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun w : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F w.1 w.2) := by
  have : (fun w : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F w.1 w.2) = fun w =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval w.1 (F.coeff k) * w.2 ^ k := by
    funext w
    simp [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact ContDiff.sum fun k _ => ((mv_polynomial_eval_smooth _).comp contDiff_fst).mul (contDiff_snd.pow k)

private theorem implicit_function_local_invertibility (φ : (Fin d → ℂ) × ℂ → ℂ) (z : (Fin d → ℂ) × ℂ)
    (hφ : DifferentiableAt ℂ φ z) {c : ℂ} (hc : HasDerivAt (fun y => φ (z.1, y)) c z.2)
    (hc0 : c ≠ 0) :
    ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) z := by
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ φ z)
  have h_theta_6 : HasFDerivAt (fun w : (Fin d → ℂ) × ℂ => (w.1, φ w)) L z :=
    hasFDerivAt_fst.prodMk hφ.hasFDerivAt
  have height_zero_one_bound : fderiv ℂ φ z (0, 1) = c := by
    have h1 : HasDerivAt (fun y : ℂ => ((z.1, y) : (Fin d → ℂ) × ℂ)) ((0 : Fin d → ℂ), (1 : ℂ))
        z.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hφ.hasFDerivAt.comp_hasDerivAt z.2 h1
    exact h2.unique hc
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have hw1 : w.1 = 0 := congrArg Prod.fst hw
    have exists_lift_with_decomposition : fderiv ℂ φ z w = 0 := congrArg Prod.snd hw
    have hw' : w = w.2 • ((0 : Fin d → ℂ), (1 : ℂ)) := by
      ext <;> simp [hw1]
    rw [hw', map_smul, height_zero_one_bound, smul_eq_mul] at exists_lift_with_decomposition
    have : w.2 = 0 := by
      rcases mul_eq_zero.1 exists_lift_with_decomposition with h | h
      · exact h
      · exact absurd h hc0
    rw [hw', this, zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
    hinj).toContinuousLinearEquiv, ?_⟩
  convert h_theta_6 using 1
  exact ContinuousLinearMap.ext fun w => rfl

private theorem geometric_map_continuous (𝒢 : coordinate_change_data ι d) : Continuous 𝒢.coord_change_map :=
  continuous_pi fun j => mv_polynomial_eval_continuous_gaussian_theta_transformations (𝒢.coord j)

private theorem local_inverse_on_zero_locus [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {𝒢 : coordinate_change_data ι d} (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h) {q : ι → ℂ}
    (hq : q ∈ zeroLocus ℂ P) (hD : eval (𝒢.coord_change_map q) 𝒢.field_sum_sq_bound ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ), IsOpen U ∧ 𝒢.coord_change_map q ∈ U ∧
      (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧ (∀ s ∈ U, ψ s ∈ zeroLocus ℂ P ∧ 𝒢.coord_change_map (ψ s) = s) ∧
      ∃ O : Set (ι → ℂ), IsOpen O ∧ q ∈ O ∧
        ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coord_change_map x ∈ U ∧ ψ (𝒢.coord_change_map x) = x := by
  obtain ⟨-, -, -, -, -, hF, hG, bounded_integral_power_and_root, hsep⟩ := h𝒢
  let φ : (Fin d → ℂ) × ℂ → ℂ := fun w => eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn w.1 w.2
  let h_diff : (Fin d → ℂ) × ℂ → ℂ := fun w => eval_poly_at_point_gaussian_theta_transformations (Polynomial.derivative 𝒢.eqn) w.1 w.2
  have h_phi_6 : ContDiff ℂ 1 φ := poly_of_mv_poly_cont_diff 𝒢.eqn
  have h_continuous_5 : Continuous h_diff := (poly_of_mv_poly_cont_diff (n := 0) _).continuous
  have hderiv : ∀ w : (Fin d → ℂ) × ℂ, HasDerivAt (fun y => φ (w.1, y)) (h_diff w) w.2 := by
    intro w
    have := (𝒢.eqn.map (MvPolynomial.eval w.1)).hasDerivAt w.2
    simpa [φ, h_diff, eval_poly_at_point_gaussian_theta_transformations, Polynomial.derivative_map] using this
  have hequiv : ∀ w, h_diff w ≠ 0 → ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) w :=
    fun w hw => implicit_function_local_invertibility φ w
      ((h_phi_6.differentiable one_ne_zero) w) (hderiv w) hw
  let Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun w => (w.1, φ w)
  have hΦ : ContDiff ℂ 1 Φ := contDiff_fst.prodMk h_phi_6
  set z₀ : (Fin d → ℂ) × ℂ := (𝒢.coord_change_map q, eval q 𝒢.sep)
  have z0_ne_zero : h_diff z₀ ≠ 0 := by
    have hs := hsep _ hD
    have h0 : Polynomial.aeval (eval q 𝒢.sep) (𝒢.eqn.map (MvPolynomial.eval (𝒢.coord_change_map q))) = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]
      exact hF q hq
    have := hs.aeval_derivative_ne_zero h0
    rw [Polynomial.coe_aeval_eq_eval] at this
    simpa [h_diff, eval_poly_at_point_gaussian_theta_transformations, z₀, Polynomial.derivative_map] using this
  obtain ⟨e₀, he₀⟩ := hequiv z₀ z0_ne_zero
  set R := (hΦ.contDiffAt (x := z₀)).toOpenPartialHomeomorph Φ he₀ one_ne_zero
  have r_eq_phi : (R : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ) = Φ := rfl
  have hV : IsOpen (R.target ∩ R.symm ⁻¹' {w | h_diff w ≠ 0}) :=
    R.continuousOn_symm.isOpen_inter_preimage R.open_target (isOpen_ne_fun h_continuous_5 continuous_const)
  let U : Set (Fin d → ℂ) := ((fun s => ((s, 0) : (Fin d → ℂ) × ℂ)) ⁻¹'
    (R.target ∩ R.symm ⁻¹' {w | h_diff w ≠ 0})) ∩ {s | eval s 𝒢.field_sum_sq_bound ≠ 0}
  have hUo : IsOpen U := (hV.preimage (continuous_id.prodMk continuous_const)).inter
    (isOpen_ne_fun (mv_polynomial_eval_continuous_gaussian_theta_transformations _) continuous_const)
  let y : (Fin d → ℂ) → ℂ := fun s => (R.symm (s, 0)).2
  let ψ : (Fin d → ℂ) → ι → ℂ := fun s i => eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) s (y s) / eval s 𝒢.field_sum_sq_bound
  have hRs : ∀ s ∈ U, R.symm (s, 0) = (s, y s) ∧ φ (s, y s) = 0 := by
    intro s hs
    have h1 := R.right_inv hs.1.1
    rw [r_eq_phi] at h1
    have ha : (R.symm (s, 0)).1 = s := congrArg Prod.fst h1
    have hb : φ (R.symm (s, 0)) = 0 := congrArg Prod.snd h1
    have he : R.symm (s, 0) = (s, y s) := Prod.ext ha rfl
    exact ⟨he, he ▸ hb⟩
  have h_zero_locus_eval : ∀ x ∈ zeroLocus ℂ P, ∀ s, 𝒢.coord_change_map x = s → eval x 𝒢.sep = y s →
      eval s 𝒢.field_sum_sq_bound ≠ 0 → ψ s = x := by
    intro x hx s hxs hxl hDs
    have hx' := (hG x hx (by rw [hxs]; exact hDs)).2
    funext i
    have hi := hx' i
    rw [hxs, hxl] at hi
    change eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) s (y s) / eval s 𝒢.field_sum_sq_bound = x i
    rw [div_eq_iff hDs, mul_comm]
    exact hi.symm
  let O : Set (ι → ℂ) := (fun x => (𝒢.coord_change_map x, eval x 𝒢.sep)) ⁻¹'
      (R.source ∩ ({w | h_diff w ≠ 0} ∩ {w | eval w.1 𝒢.field_sum_sq_bound ≠ 0}))
  have hOo : IsOpen O :=
    (R.open_source.inter ((isOpen_ne_fun h_continuous_5 continuous_const).inter
      (isOpen_ne_fun ((mv_polynomial_eval_continuous_gaussian_theta_transformations _).comp continuous_fst) continuous_const))).preimage
      ((geometric_map_continuous 𝒢).prodMk (mv_polynomial_eval_continuous_gaussian_theta_transformations _))
  have h_ratio_in_o : q ∈ O :=
    ⟨(hΦ.contDiffAt (x := z₀)).mem_toOpenPartialHomeomorph_source he₀ one_ne_zero, z0_ne_zero, hD⟩
  have h_linear_map_in_u : ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coord_change_map x ∈ U ∧ ψ (𝒢.coord_change_map x) = x := by
    rintro x ⟨x_eq_phi_zero, h_x_ne_zero, hxd, hxD⟩
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : R (𝒢.coord_change_map x, eval x 𝒢.sep) = (𝒢.coord_change_map x, 0) := by
      rw [r_eq_phi]
      exact Prod.ext rfl (hF x x_eq_phi_zero)
    have h_t_zero_beyond_m : ((𝒢.coord_change_map x, 0) : (Fin d → ℂ) × ℂ) ∈ R.target := map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ▸ R.map_source h_x_ne_zero
    have hinv : R.symm (𝒢.coord_change_map x, 0) = (𝒢.coord_change_map x, eval x 𝒢.sep) := by
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact R.left_inv h_x_ne_zero
    have hmem : 𝒢.coord_change_map x ∈ U := ⟨⟨h_t_zero_beyond_m, by
      change h_diff (R.symm (𝒢.coord_change_map x, 0)) ≠ 0
      rw [hinv]; exact hxd⟩, hxD⟩
    refine ⟨hmem, h_zero_locus_eval x x_eq_phi_zero _ rfl ?_ hxD⟩
    change eval x 𝒢.sep = (R.symm (𝒢.coord_change_map x, 0)).2
    rw [hinv]
  refine ⟨U, ψ, hUo, (h_linear_map_in_u q ⟨hq, h_ratio_in_o⟩).1, ?_, ?_, O, hOo, h_ratio_in_o, h_linear_map_in_u⟩
  · intro s hs
    have hy : ContDiffAt ℂ 1 y s := by
      obtain ⟨e, he⟩ := hequiv (R.symm (s, 0)) hs.1.2
      have hsymm : ContDiffAt ℂ 1 R.symm (s, 0) :=
        R.contDiffAt_symm hs.1.1 he hΦ.contDiffAt
      exact contDiffAt_snd.comp s (hsymm.comp s (contDiffAt_id.prodMk contDiffAt_const))
    have h_lift_preserves_pair : ContDiffAt ℂ 1 (fun s => (s, y s)) s := contDiffAt_id.prodMk hy
    refine contDiffAt_pi.2 fun i => ?_
    exact (((poly_of_mv_poly_cont_diff (𝒢.index_zero_index_type_constructors_3 i)).contDiffAt).comp s h_lift_preserves_pair).div
      (mv_polynomial_eval_smooth _).contDiffAt hs.2
  · intro s hs
    obtain ⟨-, phi_bound⟩ := hRs s hs
    obtain ⟨x, x_eq_phi_zero, hxc, hxl⟩ := bounded_integral_power_and_root s (y s) hs.2 phi_bound
    have := h_zero_locus_eval x x_eq_phi_zero s hxc hxl hs.2
    rw [this]
    exact ⟨x_eq_phi_zero, hxc⟩


private theorem smooth_parametrization_criterion [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (a : Fin d → ι → ℂ) (t : (ι → ℂ) → Fin d → ℂ) (ψ : (Fin d → ℂ) → ι → ℂ) {q : ι → ℂ}
    {O : Set (ι → ℂ)} (ht : ContinuousAt t q) (hO : O ∈ nhds q)
    (h_psi_fixes : ∀ x ∈ zeroLocus ℂ P ∩ O, ψ (t x) = x) (hψ : ContDiffAt ℂ 1 ψ (t q))
    (hinj : Function.Injective
      (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ (t q) u i)) :
    coordinate_map_locally_injective P (linear_form_from_coefficients a) q := by
  let L : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ∑ i, a j i • ContinuousLinearMap.proj i
  have hL : ∀ v j, L v j = ∑ i, a j i * v i := by
    intro v j
    simp [L, smul_eq_mul]
  set f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := L.comp (fderiv ℂ ψ (t q))
  have h_f_injective : Function.Injective f' := by
    intro u v huv
    apply hinj
    funext j
    have := congrFun huv j
    simpa [f', hL] using this
  let e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (f' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
      h_f_injective).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = f' := by
    ext u : 1
    rfl
  have hstrict :
      HasStrictFDerivAt (fun s => L (ψ s)) (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t q) := by
    rw [he]
    exact L.hasStrictFDerivAt.comp (t q) (hψ.hasStrictFDerivAt one_ne_zero)
  set W := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).source with hW
  have h_w_none_eq : W ∈ nhds (t q) :=
    (hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source
  have h_injective_w : Set.InjOn (fun s => L (ψ s)) W := by
    have := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).injOn
    simpa [hstrict.toOpenPartialHomeomorph_coe] using this
  refine ⟨O ∩ t ⁻¹' W, Filter.inter_mem hO (ht.preimage_mem_nhds h_w_none_eq), ?_⟩
  rintro x ⟨hxP, h_x_ne_zero, hxW⟩ y ⟨h_y_exists_8, h_key_input, hy_witness⟩ hxy
  have hx : ψ (t x) = x := h_psi_fixes x ⟨hxP, h_x_ne_zero⟩
  have hy : ψ (t y) = y := h_psi_fixes y ⟨h_y_exists_8, h_key_input⟩
  have h_l_psi_eq : L (ψ (t x)) = L (ψ (t y)) := by
    rw [hx, hy]
    funext j
    have := congrFun hxy j
    simp only [eval_equals_matrix_mul] at this
    simpa [hL] using this
  have t_eq : t x = t y := h_injective_w hxW hy_witness h_l_psi_eq
  rw [← hx, ← hy, t_eq]


private def replace_coordinate_to_satisfy_constraint [Fintype ι] [DecidableEq ι] (ψ : (Fin d → ℂ) → ι → ℂ) (p : ι → ℂ)
    (i₀ : ι) (c : Fin d → ι → ℂ) : Fin d → ι → ℂ :=
  fun j i => if i = i₀ then
    -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (fun k => c k i₀) i' - p i')) /
      (ψ (fun k => c k i₀) i₀ - p i₀)
  else c j i

private theorem replace_coordinate_differentiable [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (kernel_nonzero : ψ (fun k => c k i₀) i₀ ≠ p i₀) :
    DifferentiableAt ℂ (replace_coordinate_to_satisfy_constraint ψ p i₀) c := by
  have hcol : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => fun k => c k i₀) c := by fun_prop
  have h_compact_support_2 : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀)) c :=
    hψ.comp c hcol
  have hcomp : ∀ i', DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀) i') c :=
    fun i' => differentiableAt_pi.1 h_compact_support_2 i'
  rw [differentiableAt_pi]
  intro j
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = i₀
  · subst hi
    simp only [replace_coordinate_to_satisfy_constraint, ↓reduceIte, div_eq_mul_inv]
    have hden : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => ψ (fun k => x k i) i - p i) c :=
      (hcomp i).sub_const _
    have hinv : DifferentiableAt ℂ
        (fun x : Fin d → ι → ℂ => (ψ (fun k => x k i) i - p i)⁻¹) c :=
      (hasDerivAt_inv (sub_ne_zero.2 kernel_nonzero)).differentiableAt.comp c hden
    refine DifferentiableAt.mul ?_ hinv
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum fun i' _ => ?_
    exact (by fun_prop : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => x j i') c).mul
      ((hcomp i').sub_const _)
  · simp only [replace_coordinate_to_satisfy_constraint, hi, ↓reduceIte]
    fun_prop

private theorem fderiv_of_replaced_coordinate [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ} {u : Fin d → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (kernel_nonzero : ψ (fun k => c k i₀) i₀ ≠ p i₀)
    (existence_of_differentiable_determinant_function : ∀ j, ∑ i, replace_coordinate_to_satisfy_constraint ψ p i₀ c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0) :
    fderiv ℂ (replace_coordinate_to_satisfy_constraint ψ p i₀) c (fun j i => if i = i₀ then u j else 0) = 0 := by
  set s : Fin d → ℂ := fun k => c k i₀ with hs
  set e : Fin d → ι → ℂ := fun j i => if i = i₀ then u j else 0 with he
  set v := fderiv ℂ ψ s u with ratio_le_sum_cross
  have has_deriv_at_smul_single : HasDerivAt (fun ε : ℂ => c + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add c
  have h1 : HasDerivAt (fun ε : ℂ => replace_coordinate_to_satisfy_constraint ψ p i₀ (c + ε • e))
      (fderiv ℂ (replace_coordinate_to_satisfy_constraint ψ p i₀) c e) 0 :=
    (replace_coordinate_differentiable hψ kernel_nonzero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) has_deriv_at_smul_single
      (by simp)
  have group_action_jet_smoothness : HasDerivAt (fun ε : ℂ => s + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add s
  have hγ : HasDerivAt (fun ε : ℂ => ψ (s + ε • u)) v 0 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) group_action_jet_smoothness (by simp)
  have h_lt_self : ∀ i', HasDerivAt (fun ε : ℂ => ψ (s + ε • u) i') (v i') 0 :=
    fun i' => hasDerivAt_pi.1 hγ i'
  have h_matrix_prop : ∀ ε : ℂ, (fun k => (c + ε • e) k i₀) = s + ε • u := by
    intro ε; funext k; simp [he, hs]
  have h_sum_elim_eq : (fun ε : ℂ => replace_coordinate_to_satisfy_constraint ψ p i₀ (c + ε • e)) = fun ε j i =>
      if i = i₀ then -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (s + ε • u) i' - p i')) /
        (ψ (s + ε • u) i₀ - p i₀) else c j i := by
    funext ε j i
    simp only [replace_coordinate_to_satisfy_constraint, h_matrix_prop]
    split_ifs with hi
    · congr 2
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have : i' ≠ i₀ := Finset.ne_of_mem_erase hi'
      simp [he, this]
    · simp [he, hi]
  have h2 : HasDerivAt (fun ε : ℂ => replace_coordinate_to_satisfy_constraint ψ p i₀ (c + ε • e)) 0 0 := by
    rw [h_sum_elim_eq, hasDerivAt_pi]
    intro j
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, Pi.zero_apply]
      have hM : ψ (s + (0 : ℂ) • u) i - p i ≠ 0 := by simpa using sub_ne_zero.2 kernel_nonzero
      have hN := HasDerivAt.fun_sum (u := Finset.univ.erase i) fun i' _ =>
        ((h_lt_self i').sub_const (p i')).const_mul (c j i')
      have hD := (hN.neg.div ((h_lt_self i).sub_const (p i)) hM)
      convert hD using 1
      simp only [Pi.neg_apply, zero_smul, add_zero]
      have hk := existence_of_differentiable_determinant_function j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hk
      have h_prod_bound : ∑ x ∈ Finset.univ.erase i, replace_coordinate_to_satisfy_constraint ψ p i c j x * v x =
          ∑ x ∈ Finset.univ.erase i, c j x * v x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [replace_coordinate_to_satisfy_constraint, Finset.ne_of_mem_erase hx]
      rw [h_prod_bound] at hk
      simp only [replace_coordinate_to_satisfy_constraint, ↓reduceIte] at hk
      simp only [← hs] at hk
      have hM' : ψ s i - p i ≠ 0 := sub_ne_zero.2 kernel_nonzero
      have transfer_prop_a : (∑ x ∈ Finset.univ.erase i, c j x * v x) * (ψ s i - p i) -
          (∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x)) * v i = 0 := by
        field_simp at hk
        linear_combination hk
      rw [eq_comm, div_eq_zero_iff]
      left
      linear_combination -transfer_prop_a
    · simp only [hi, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

private theorem measure_zero_non_injective_fiber [Fintype ι] (U : Set (Fin d → ℂ))
    (ψ : (Fin d → ℂ) → ι → ℂ) (hψ : ∀ s ∈ U, DifferentiableAt ℂ ψ s) (p : ι → ℂ) (i₀ : ι) :
    volume {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} = 0 := by
  classical
  set lift_matrix_equation := replace_coordinate_to_satisfy_constraint ψ p i₀ with h_solution_exists
  let S : Set (Fin d → ι → ℂ) := {c | (fun k => c k i₀) ∈ U ∧ ψ (fun k => c k i₀) i₀ ≠ p i₀ ∧
    ∃ u : Fin d → ℂ, u ≠ 0 ∧
      ∀ j, ∑ i, lift_matrix_equation c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0}
  have hsub : {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} ⊆ lift_matrix_equation '' S := by
    rintro a ⟨s, hsU, kernel_nonzero, last_component_3, hinj⟩
    set c : Fin d → ι → ℂ := fun j i => if i = i₀ then s j else a j i with hc
    have hcol : (fun k => c k i₀) = s := by funext k; simp [hc]
    have hca : lift_matrix_equation c = a := by
      funext j i
      by_cases hi : i = i₀
      · subst hi
        simp only [h_solution_exists, replace_coordinate_to_satisfy_constraint, ↓reduceIte, hcol]
        have h_prod_bound : ∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x) =
            ∑ x ∈ Finset.univ.erase i, a j x * (ψ s x - p x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [hc, Finset.ne_of_mem_erase hx]
        rw [h_prod_bound]
        have h0 : ∑ x, a j x * (ψ s x - p x) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, last_component_3 j, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
        have hM : ψ s i - p i ≠ 0 := sub_ne_zero.2 kernel_nonzero
        rw [neg_div, neg_eq_iff_eq_neg, div_eq_iff hM]
        linear_combination h0
      · simp [h_solution_exists, replace_coordinate_to_satisfy_constraint, hi, hc]
    refine ⟨c, ⟨by rw [hcol]; exact hsU, by rw [hcol]; exact kernel_nonzero, ?_⟩, hca⟩
    rw [hcol, hca]
    obtain ⟨u₁, sum_problem_instance_parameters, h12, h_sum_solution⟩ : ∃ u₁ sum_problem_instance_parameters : Fin d → ℂ, (fun j => ∑ i, a j i *
        fderiv ℂ ψ s u₁ i) = (fun j => ∑ i, a j i * fderiv ℂ ψ s sum_problem_instance_parameters i) ∧ u₁ ≠ sum_problem_instance_parameters := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u₁, sum_problem_instance_parameters, h, kernel_nonzero⟩ := hinj
      exact ⟨u₁, sum_problem_instance_parameters, h, kernel_nonzero⟩
    refine ⟨u₁ - sum_problem_instance_parameters, sub_ne_zero.2 h_sum_solution, fun j => ?_⟩
    have := congrFun h12 j
    simp only [map_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 this
  refine measure_mono_null hsub ?_
  have : (volume : Measure (Fin d → ι → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ => (volume : Measure (ι → ℂ)))
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun c => (fderiv ℂ lift_matrix_equation c).restrictScalars ℝ) (fun c hc => ?_) (fun c hc => ?_)
  · exact ((replace_coordinate_differentiable (hψ _ hc.1) hc.2.1).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  · obtain ⟨hcU, kernel_nonzero, u, hu, existence_of_differentiable_determinant_function⟩ := hc
    have house_zero_eq_zero_house_function_and_theta_polynomials := fderiv_of_replaced_coordinate (hψ _ hcU) kernel_nonzero existence_of_differentiable_determinant_function
    by_contra det_bound_divisibility
    have hunit : IsUnit ((fderiv ℂ lift_matrix_equation c).restrictScalars ℝ : (Fin d → ι → ℂ) →ₗ[ℝ]
        (Fin d → ι → ℂ)) := by
      rw [LinearMap.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.2 det_bound_divisibility
    have hinj := (Module.End.isUnit_iff _).1 hunit |>.1
    have he : (fun j i => if i = i₀ then u j else 0 : Fin d → ι → ℂ) ≠ 0 := by
      intro h0
      apply hu
      funext k
      simpa using congrFun (congrFun h0 k) i₀
    apply he
    apply hinj
    simpa using house_zero_eq_zero_house_function_and_theta_polynomials


theorem generic_separation_property_holds : generic_separation_property := by
  intro ι _ P h d 𝒢 _ h𝒢 p
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Filter.Eventually.of_forall fun a q _ hqp => absurd (Subsingleton.elim q p) hqp
  set G : Set (ι → ℂ) := {q | q ∈ zeroLocus ℂ P ∧ q ≠ p ∧ eval (𝒢.coord_change_map q) 𝒢.field_sum_sq_bound ≠ 0}
    with hG
  have eventually_near_zero : ∀ q₀ ∈ G, ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ)
      (O : Set (ι → ℂ)) (i₀ : ι), IsOpen O ∧ q₀ ∈ O ∧ (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧
        (∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coord_change_map x ∈ U ∧ ψ (𝒢.coord_change_map x) = x) ∧
        ∀ x ∈ O, x i₀ ≠ p i₀ := by
    rintro q₀ ⟨hqX, hqp, hq_remaining⟩
    obtain ⟨U, ψ, -, -, hψ, -, O, hO, h_ratio_in_o, deriv_pair⟩ := local_inverse_on_zero_locus h𝒢 hqX hq_remaining
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, q₀ i₀ ≠ p i₀ := by
      by_contra hc
      push Not at hc
      exact hqp (funext hc)
    refine ⟨U, ψ, O ∩ {x | x i₀ ≠ p i₀}, i₀,
      hO.inter (isOpen_ne_fun (continuous_apply i₀) continuous_const), ⟨h_ratio_in_o, hi₀⟩, hψ,
      fun x hx => deriv_pair x ⟨hx.1, hx.2.1⟩, fun x hx => hx.2⟩
  choose! U ψ O i₀ hO h_ratio_in_o hψ deriv_pair hi₀ using eventually_near_zero
  obtain ⟨T, h_ideal_gen_prop, h_continuous_6, subordinate_pair_2⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := G) (f := O)
    fun q hq => mem_nhdsWithin_of_mem_nhds ((hO q hq).mem_nhds (h_ratio_in_o q hq))
  rw [ae_iff]
  refine measure_mono_null ?_ ((measure_biUnion_null_iff h_continuous_6).2 fun q₀ hq₀ =>
    measure_zero_non_injective_fiber (U q₀) (ψ q₀)
      (fun s hs => (hψ q₀ (h_ideal_gen_prop hq₀) s hs).differentiableAt one_ne_zero) p (i₀ q₀))
  intro a ha
  simp only [Set.mem_ofPred_eq, not_forall] at ha
  obtain ⟨q, lie_basis_def, hqp, hq_remaining, hni⟩ := ha
  have group_decomp_witness : q ∈ G := ⟨lie_basis_def.1, hqp, hq_remaining⟩
  obtain ⟨q₀, mem_iunion_witness_2, q_exists_4⟩ := Set.mem_iUnion₂.1 (subordinate_pair_2 group_decomp_witness)
  have h_applied_result_2 := h_ideal_gen_prop mem_iunion_witness_2
  obtain ⟨htU, h_ideal_5⟩ := deriv_pair q₀ h_applied_result_2 q ⟨lie_basis_def.1, q_exists_4⟩
  refine Set.mem_iUnion₂.2 ⟨q₀, mem_iunion_witness_2, 𝒢.coord_change_map q, htU, ?_, ?_, ?_⟩
  · rw [h_ideal_5]
    exact hi₀ q₀ h_applied_result_2 q q_exists_4
  · intro j
    rw [h_ideal_5]
    have := lie_basis_def.2 j
    simp only [eval_equals_matrix_mul] at this
    exact this
  · intro hinj
    exact hni (smooth_parametrization_criterion a 𝒢.coord_change_map (ψ q₀) (geometric_map_continuous 𝒢).continuousAt
      ((hO q₀ h_applied_result_2).mem_nhds q_exists_4) (fun x hx => (deriv_pair q₀ h_applied_result_2 x hx).2) (hψ q₀ h_applied_result_2 _ htU) hinj)

end bounded_height_framework_2.gaussian_theta_transformations
