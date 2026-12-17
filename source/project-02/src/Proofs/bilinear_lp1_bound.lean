import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology Complex

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {ι : Type}

private lemma lp1_norm_eq_tsum_abs (x : lp (fun _ : ι => ℝ) 1) : ‖x‖ = ∑' i, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) x]
  simp [Real.norm_eq_abs]

private lemma lp1_abs_summable (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => |x i| := by
  have := (memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)).1 (lp.memℓp x)
  simpa [Real.norm_eq_abs] using this

private lemma bounded_coefficient_times_lp1_summable {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M)
    (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => κ i * x i := by
  refine Summable.of_norm_bounded ((lp1_abs_summable x).mul_left M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private lemma bounded_coefficient_tsum_bound {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    |∑' i, κ i * x i| ≤ M * ‖x‖ := by
  have hs := bounded_coefficient_times_lp1_summable hκ x
  rw [lp1_norm_eq_tsum_abs, ← tsum_mul_left]
  calc |∑' i, κ i * x i| ≤ ∑' i, |κ i * x i| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i, M * |x i| := by
        refine Summable.tsum_le_tsum (fun i => ?_) hs.abs ((lp1_abs_summable x).mul_left M)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private def swap_properties (κ : ι → ℝ) (M : ℝ) (hκ : ∀ i, |κ i| ≤ M) : lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, κ i * x i
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (bounded_coefficient_times_lp1_summable hκ x).tsum_add (bounded_coefficient_times_lp1_summable hκ y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
          tsum_mul_left] }
    M fun x => by simpa [Real.norm_eq_abs] using bounded_coefficient_tsum_bound hκ x

private lemma bounded_coefficient_map_apply {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    swap_properties κ M hκ x = ∑' i, κ i * x i :=
  rfl

private lemma bilinear_row_summable {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (a : ℝ)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : Summable fun j => o i j * a * y j :=
  bounded_coefficient_times_lp1_summable (M := K * |a|) (fun j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y

private lemma bilinear_double_tsum_summable {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : Summable fun i => ∑' j, o i j * x i * y j := by
  refine Summable.of_norm_bounded ((lp1_abs_summable x).mul_left (K * ‖y‖)) fun i => ?_
  rw [Real.norm_eq_abs]
  calc |∑' j, o i j * x i * y j| ≤ K * |x i| * ‖y‖ := bounded_coefficient_tsum_bound (κ := fun j => o i j * x i)
        (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y
    _ = K * ‖y‖ * |x i| := by ring

private lemma bilinear_row_tsum_bound {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : |∑' j, o i j * y j| ≤ K * ‖y‖ :=
  bounded_coefficient_tsum_bound (ho i) y

private def bilinear_continuous_map (o : ι → ι → ℝ) (K : ℝ) (ho : ∀ i j, |o i j| ≤ K) :
    lp (fun _ : ι => ℝ) 1 →L[ℝ] lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ∑' i, (∑' j, o i j * y j) * x i)
      (fun x x' y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (bounded_coefficient_times_lp1_summable (bilinear_row_tsum_bound ho y) x).tsum_add
          (bounded_coefficient_times_lp1_summable (bilinear_row_tsum_bound ho y) x'))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left])
      (fun x y y' => by
        have hr : ∀ i, ∑' j, o i j * (y + y') j = ∑' j, o i j * y j + ∑' j, o i j * y' j := fun i => by
          simp only [lp.coeFn_add, Pi.add_apply, mul_add]
          exact (bounded_coefficient_times_lp1_summable (ho i) y).tsum_add (bounded_coefficient_times_lp1_summable (ho i) y')
        simp only [hr, add_mul]
        exact (bounded_coefficient_times_lp1_summable (bilinear_row_tsum_bound ho y) x).tsum_add
          (bounded_coefficient_times_lp1_summable (bilinear_row_tsum_bound ho y') x))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left,
          mul_assoc]))
    K fun x y => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      calc |∑' i, (∑' j, o i j * y j) * x i| ≤ K * ‖y‖ * ‖x‖ :=
            bounded_coefficient_tsum_bound (bilinear_row_tsum_bound ho y) x
        _ = K * ‖x‖ * ‖y‖ := by ring

private lemma bilinear_map_apply {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : bilinear_continuous_map o K ho x y = ∑' i, ∑' j, o i j * x i * y j := by
  change ∑' i, (∑' j, o i j * y j) * x i = _
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun j => by ring

private lemma bilinear_map_norm_bound {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (hK : 0 ≤ K) :
    ‖bilinear_continuous_map o K ho‖ ≤ K :=
  LinearMap.mkContinuous₂_norm_le _ hK _

private lemma bilinear_form_antisymmetry_order_weight_and_properties {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) (x y : lp (fun _ : ι => ℝ) 1) :
    bilinear_continuous_map o K ho y x = -bilinear_continuous_map o K ho x y := by
  have H_product_rule : Summable fun q : ι × ι => o q.1 q.2 * x q.1 * y q.2 := by
    have h := summable_mul_of_summable_norm (f := fun i => |x i|) (g := fun j => |y j|)
      (by simpa using lp1_abs_summable x) (by simpa using lp1_abs_summable y)
    refine Summable.of_norm_bounded (h.mul_left K) fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ho q.1 q.2) (by positivity)
  rw [bilinear_map_apply, bilinear_map_apply, ← Summable.tsum_comm (f := fun b c => o b c * x b * y c) H_product_rule,
    ← tsum_neg]
  refine tsum_congr fun i => ?_
  rw [← tsum_neg]
  exact tsum_congr fun j => by rw [hanti]; ring

private lemma bilinear_form_gauge_shift {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) (ho' : ∀ i j, |o i j + κ j - κ i| ≤ K + 2 * M)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) (x y : lp (fun _ : ι => ℝ) 1) :
    bilinear_continuous_map (fun i j => o i j + κ j - κ i) (K + 2 * M) ho' x y =
      bilinear_continuous_map o K ho x y + swap_properties 1 1 h1 x * swap_properties κ M hκ y - swap_properties κ M hκ x * swap_properties 1 1 h1 y := by
  have hx : Summable fun i => x i := (lp1_abs_summable x).of_abs
  have hy : Summable fun j => y j := (lp1_abs_summable y).of_abs
  simp only [bilinear_map_apply, bounded_coefficient_map_apply, Pi.one_apply, one_mul]
  have height_bound_bilinear : ∀ i, ∑' j, (o i j + κ j - κ i) * x i * y j =
      ∑' j, o i j * x i * y j + x i * ∑' j, κ j * y j - κ i * x i * ∑' j, y j := fun i => by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (bilinear_row_summable ho (x i) y i).tsum_add ((bounded_coefficient_times_lp1_summable hκ y).mul_left (x i)),
      ← ((bilinear_row_summable ho (x i) y i).add ((bounded_coefficient_times_lp1_summable hκ y).mul_left (x i))).tsum_sub
        (hy.mul_left (κ i * x i))]
    exact tsum_congr fun j => by ring
  rw [tsum_congr height_bound_bilinear,
    ((bilinear_double_tsum_summable ho x y).add (hx.mul_right _)).tsum_sub
      ((bounded_coefficient_times_lp1_summable hκ x).mul_right _),
    (bilinear_double_tsum_summable ho x y).tsum_add (hx.mul_right _), tsum_mul_right, tsum_mul_right]

section Map

variable {O : Set ℂ} {P : ℂ → lp (fun _ : ι => ℝ) 1} {p : ℂ → ι → ℝ}

private lemma linear_functional_composition (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) {s : ℂ} (hs : s ∈ O) : step_mean κ p s = swap_properties κ M hκ (P s) := by
  simp only [step_mean, bounded_coefficient_map_apply, hPp s hs]

private lemma quadratic_form_fderiv_composition (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O) (hPp : ∀ s ∈ O, ∀ i, P s i = p s i)
    {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {t : ℂ} (ht : t ∈ O) :
    bilinear_form_derivative o p t = (bilinear_continuous_map o K ho (P t)).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun w => ∑' i, ∑' j, o i j * p t i * p w j) =ᶠ[𝓝 t]
      fun w => bilinear_continuous_map o K ho (P t) (P w) := by
    filter_upwards [hO.mem_nhds ht] with w hw
    simp only [bilinear_map_apply, hPp t ht, hPp w hw]
  unfold bilinear_form_derivative
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq]
  exact ((bilinear_continuous_map o K ho (P t)).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma linear_functional_fderiv_composition (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) {t : ℂ}
    (ht : t ∈ O) : fderiv ℝ (step_mean κ p) t = (swap_properties κ M hκ).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have homogeneous_form_eval_diophantine_approximation_main_2 : step_mean κ p =ᶠ[𝓝 t] fun s => swap_properties κ M hκ (P s) := by
    filter_upwards [hO.mem_nhds ht] with s hs using linear_functional_composition hPp hκ hs
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq]
  exact ((swap_properties κ M hκ).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma sum_of_fderiv_vanishes (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) {t : ℂ} (ht : t ∈ O) (u : ℂ) :
    swap_properties 1 1 h1 (fderiv ℝ P t u) = 0 := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun s => swap_properties 1 1 h1 (P s)) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [hO.mem_nhds ht] with s hs
    rw [bounded_coefficient_map_apply]
    simpa [hPp s hs] using (hsum s hs).tsum_eq
  have h : fderiv ℝ (fun s => swap_properties 1 1 h1 (P s)) t = (swap_properties 1 1 h1).comp (fderiv ℝ P t) :=
    ((swap_properties 1 1 h1).hasFDerivAt.comp t hd.hasFDerivAt).fderiv
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq, fderiv_const_apply] at h
  simpa using (congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h).symm

private lemma quadratic_form_contDiff (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) :
    ContDiffOn ℝ 1 (bilinear_form_derivative o p) O := by
  exact (ContDiffOn.clm_comp ((bilinear_continuous_map o K ho).contDiff.comp_contDiffOn (hP.of_le (by norm_num)))
    (hP.fderiv_of_isOpen hO (by norm_num))).congr fun s hs => quadratic_form_fderiv_composition hO hP hPp ho hs

private lemma quadratic_form_symplectic_value (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) {t : ℂ} (ht : t ∈ O) :
    antisymmetric_derivative_pairing (bilinear_form_derivative o p) t = 2 * bilinear_continuous_map o K ho (fderiv ℝ P t 1) (fderiv ℝ P t I) := by
  have h_bound_56 : ContDiffAt ℝ 2 P t := hP.contDiffAt (hO.mem_nhds ht)
  have hD : HasFDerivAt P (fderiv ℝ P t) t := (h_bound_56.differentiableAt (by norm_num)).hasFDerivAt
  have h_d_mul_d_inv : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) t) t :=
    ((h_bound_56.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hB : HasFDerivAt (fun s => bilinear_continuous_map o K ho (P s)) ((bilinear_continuous_map o K ho).comp (fderiv ℝ P t)) t :=
    (bilinear_continuous_map o K ho).hasFDerivAt.comp t hD
  have heq : bilinear_form_derivative o p =ᶠ[𝓝 t] fun s => (bilinear_continuous_map o K ho (P s)).comp (fderiv ℝ P s) :=
    Filter.eventually_of_mem (hO.mem_nhds ht) fun s hs => quadratic_form_fderiv_composition hO hP hPp ho hs
  have hsymm : fderiv ℝ (fderiv ℝ P) t 1 I = fderiv ℝ (fderiv ℝ P) t I 1 :=
    h_bound_56.isSymmSndFDerivAt (by simp) 1 I
  unfold antisymmetric_derivative_pairing
  rw [heq.fderiv_eq, (hB.clm_comp h_d_mul_d_inv).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hsymm, bilinear_form_antisymmetry_order_weight_and_properties ho hanti (fderiv ℝ P t 1) (fderiv ℝ P t I)]
  ring

private lemma cauchy_schwarz_complex_real (v : ℂ) (x y : ℝ) :
    |v.re * x + v.im * y| ≤ ‖(⟨x, y⟩ : ℂ)‖ * ‖v‖ := by
  have h : v.re * x + v.im * y = (starRingEnd ℂ v * ⟨x, y⟩).re := by simp [Complex.mul_re]
  rw [h]
  calc _ ≤ ‖starRingEnd ℂ v * ⟨x, y⟩‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_conj, mul_comm]

private lemma quadratic_form_norm_bound_order_weight_and_properties (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (hnn : ∀ s ∈ O, ∀ i, 0 ≤ p s i) {o : ι → ι → ℝ} (ho : ∀ i j, |o i j| ≤ 1) {t : ℂ} (ht : t ∈ O)
    {c : ℝ} (hc : ∀ A : Finset ι, ∑ i ∈ A, ‖(⟨fderiv ℝ P t 1 i, fderiv ℝ P t I i⟩ : ℂ)‖ ≤ c) :
    ‖bilinear_form_derivative o p t‖ ≤ c := by
  rw [quadratic_form_fderiv_composition hO hP hPp ho ht]
  have hc0 : 0 ≤ c := by simpa using hc ∅
  have hXs : Summable fun j => ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ :=
    summable_of_sum_le (fun j => norm_nonneg _) hc
  have h_analytic_at_3 : ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ ≤ c := hXs.tsum_le_of_sum_le hc
  have h_find_spec : ‖P t‖ = 1 := by
    rw [lp1_norm_eq_tsum_abs]
    simp_rw [hPp t ht, abs_of_nonneg (hnn t ht _)]
    exact (hsum t ht).tsum_eq
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  have frame_derivative_formula : fderiv ℝ P t v = v.re • fderiv ℝ P t 1 + v.im • fderiv ℝ P t I := by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [show (v.re : ℂ) + v.im * I = v.re • (1 : ℂ) + v.im • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul]
  have h_etale_chart_2 : ‖fderiv ℝ P t v‖ ≤ c * ‖v‖ := by
    rw [lp1_norm_eq_tsum_abs]
    calc ∑' j, |fderiv ℝ P t v j|
        ≤ ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ * ‖v‖ := by
          refine (lp1_abs_summable _).tsum_le_tsum (fun j => ?_) (hXs.mul_right _)
          rw [frame_derivative_formula]
          simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            cauchy_schwarz_complex_real v (fderiv ℝ P t 1 j) (fderiv ℝ P t I j)
      _ = (∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖) * ‖v‖ := tsum_mul_right
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right h_analytic_at_3 (norm_nonneg _)
  calc ‖bilinear_continuous_map o 1 ho (P t) (fderiv ℝ P t v)‖ ≤ ‖bilinear_continuous_map o 1 ho (P t)‖ * ‖fderiv ℝ P t v‖ :=
        (bilinear_continuous_map o 1 ho (P t)).le_opNorm _
    _ ≤ (‖bilinear_continuous_map o 1 ho‖ * ‖P t‖) * ‖fderiv ℝ P t v‖ :=
        mul_le_mul_of_nonneg_right ((bilinear_continuous_map o 1 ho).le_opNorm _) (norm_nonneg _)
    _ ≤ (1 * 1) * (c * ‖v‖) := by
        gcongr
        · exact bilinear_map_norm_bound ho zero_le_one
        · exact h_find_spec.le
    _ = c * ‖v‖ := by ring

end Map

theorem order_prop_11_order_weight_and_properties_4 : order_prop_11_order_weight_and_properties_2 := by
  intro hF hIP ι O f hf hz
  obtain ⟨nonvanishing_log_representation, P, hP, h_bound_56⟩ := hF ι O f hf hz
  have hO : IsOpen O := hf.1
  have hPp : ∀ s ∈ O, ∀ i, P s i = normalized_squared_norm f s i := fun s hs => (h_bound_56 s hs).1
  have hsum : ∀ s ∈ O, HasSum (normalized_squared_norm f s) 1 := fun s hs => (h_bound_56 s hs).2.1
  have hnn : ∀ s ∈ O, ∀ i, 0 ≤ normalized_squared_norm f s i := fun s _ i =>
    div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1 := fun i => by simp
  refine ⟨nonvanishing_log_representation, hsum, fun κ M hκ => ?_, fun o ho =>
    ⟨quadratic_form_contDiff hO hP hPp ho, fun t ht => ⟨?_, fun κ M hκ => ?_, fun hanti hiso => ?_⟩⟩⟩
  · exact ((swap_properties κ M hκ).contDiff.comp_contDiffOn hP).congr fun s hs => linear_functional_composition hPp hκ hs
  · have hessian_zero := (h_bound_56 t ht).2.2
    have hl : 0 ≤ weighted_graph_laplacian (fun t => Real.log (sum_of_squared_norms f t)) t := by simpa using hessian_zero ∅
    have hc := quadratic_form_norm_bound_order_weight_and_properties hO hP hPp hsum hnn ho ht fun A => Real.le_sqrt_of_sq_le (hessian_zero A)
    calc ‖bilinear_form_derivative o (normalized_squared_norm f) t‖ ^ 2 ≤ √(weighted_graph_laplacian (fun t => Real.log (sum_of_squared_norms f t)) t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = _ := Real.sq_sqrt hl
  · have ho' : ∀ i j, |o i j + κ j - κ i| ≤ 1 + 2 * M := fun i j => by
      have := abs_sub (o i j + κ j) (κ i)
      have := abs_add_le (o i j) (κ j)
      linarith [ho i j, hκ i, hκ j]
    rw [quadratic_form_fderiv_composition hO hP hPp ho' ht, quadratic_form_fderiv_composition hO hP hPp ho ht, linear_functional_fderiv_composition hO hP hPp hκ ht]
    ext u
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply]
    have hP1 : swap_properties 1 1 h1 (P t) = 1 := by
      rw [bounded_coefficient_map_apply]
      simpa [hPp t ht] using (hsum t ht).tsum_eq
    rw [bilinear_form_gauge_shift ho hκ ho' h1, sum_of_fderiv_vanishes hO hP hPp hsum h1 ht u, hP1]
    ring
  · rw [quadratic_form_symplectic_value hO hP hPp ho hanti ht, bilinear_map_apply]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ u : ℂ, HasSum (fun j => fderiv ℝ P t u j) 0 := fun u => by
      have h := sum_of_fderiv_vanishes hO hP hPp hsum h1 ht u
      rw [bounded_coefficient_map_apply] at h
      simp only [Pi.one_apply, one_mul] at h
      simpa [h] using (lp1_abs_summable (fderiv ℝ P t u)).of_abs.hasSum
    have frame_derivative_formula : HasSum (fun j => (⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)) 0 :=
      (Complex.hasSum_iff _ _).2 ⟨house_zero_eq_zero_house_function_and_theta_polynomials 1, house_zero_eq_zero_house_function_and_theta_polynomials I⟩
    have key := hIP ι o _ 1 _ ho hiso (h_bound_56 t ht).2.2 frame_derivative_formula
    rw [abs_mul, abs_two]
    linarith

end bounded_height_framework.height_bound_conjectures_2.Order
