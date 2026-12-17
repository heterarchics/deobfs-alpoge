import Proofs.viscosity_solution_equiv
import Proofs.gram_det_continuity

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.gram_determinant.gram_det_continuity

variable {N n : ℕ}

private def cone_coordinate_tuple (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N) (V : Fin n → complex_vector_main_multivariable_approximation N) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.submodule_x δ φ y (V j), ∑ j, normalized_schur_complement y (V j),
    inner_product_of_up_maps_formula (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) / squared_norm_sum_main_multivariable_approximation y ^ (n + 1), φ y)

private lemma cone_scaling (hG : weight_bound_properties) (hC : cone_regularization_property) {C : Cone N n} {y : complex_vector_main_multivariable_approximation N}
    {V : Fin n → complex_vector_main_multivariable_approximation N} {c : ℂ} (hc : c ≠ 0) (h : C.matrix_submodule_retraction y (Fin.cons y V)) :
    C.matrix_submodule_retraction (c • y) (Fin.cons (c • y) (c • V)) := by
  obtain ⟨hy, htan, hli⟩ := h
  have eval2_homogeneous_scaling_compatible_embedding_lifting := ((hC N n C).2.2 y hy).1 c hc
  rw [fin_cons_smul]
  refine ⟨eval2_homogeneous_scaling_compatible_embedding_lifting.1, fun a => ?_, ?_⟩
  · intro j
    have := eval2_homogeneous_scaling_compatible_embedding_lifting.2 _ (htan a) j
    simp only [Pi.smul_apply, dotProduct_smul, this, smul_zero]
  · have hg := ((hG N (n + 1)).1 (Fin.cons y V)).2.1
    have hg' := ((hG N (n + 1)).1 (c • (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N))).2.1
    rw [← hg', gram_det_smul hG]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (hg.mpr hli)

private lemma cone_tuple_scale_invariant (hG : weight_bound_properties) (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (V : Fin n → complex_vector_main_multivariable_approximation N)
    {c : ℂ} (hc : c ≠ 0) : cone_coordinate_tuple C δ φ (c • y) (c • V) = cone_coordinate_tuple C δ φ y V := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have group_convolution_form := ((hb y hy).2 · |>.2.2 c 0 hc)
  have schur_complement_nonneg := fun W : complex_vector_main_multivariable_approximation N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 c 0 hc
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hny := norm_pos_on_sphere hy.1
  simp only [cone_coordinate_tuple, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 c y hc⟩
  · simpa using group_convolution_form (V j)
  · simpa using schur_complement_nonneg (V j)
  · rw [fin_cons_smul, gram_det_smul hG, norm_sq_smul_norm_sq_properties_and_scaling]
    field_simp
    ring

private lemma cone_tuple_continuous (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {p : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation N)} (hp : p.1 ∈ C.cone_set) :
    ContinuousWithinAt (fun q : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation N) => cone_coordinate_tuple C δ φ q.1 q.2)
      {q | q.1 ∈ C.cone_set} p := by
  obtain ⟨⟨H, h_continuous_on, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy : p.1 ≠ 0 := hp.1
  simp only [cone_coordinate_tuple]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have opaque_X_property_from_group_data : ContinuousWithinAt (fun q : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation N) => (H q.1, q.2))
        {q | q.1 ∈ C.cone_set} p :=
      ((h_continuous_on p.1 hp).comp continuousWithinAt_fst fun q hq => hq).prodMk continuousWithinAt_snd
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × (Fin n → complex_vector_main_multivariable_approximation N) =>
        ∑ j, product_upper_set (Matrix.of m.1) (m.2 j) :=
      continuous_finsetSum _ fun j _ =>
        continuous_gram_matrix_eval.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt opaque_X_property_from_group_data).congr (fun q hq => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH q.1 hq).2 (q.2 j)
    · exact Finset.sum_congr rfl fun j _ => (hH p.1 hp).2 (p.2 j)
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have h_lift_preserves_pair : ContinuousAt (fun q : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation N) => (q.1, q.2 j)) p :=
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousAt
    have hj : ContinuousAt ((fun q : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => normalized_schur_complement q.1 q.2) ∘
        fun q : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation N) => (q.1, q.2 j)) p :=
      ContinuousAt.comp (continuous_at_inner_product (V := p.2 j) hy) h_lift_preserves_pair
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    have hcons : Continuous fun q : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation N) =>
        (Fin.cons q.1 q.2 : Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
      Continuous.finCons continuous_fst continuous_snd
    exact ((continuous_map_B.comp hcons).continuousAt).div
      ((norm_continuity.comp continuous_fst).pow (n + 1)).continuousAt
      (pow_ne_zero _ (norm_pos_on_sphere hy).ne')
  · refine ContinuousAt.continuousWithinAt ?_
    have hφc : ContinuousAt φ p.1 :=
      hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact hφc.comp continuous_fst.continuousAt

private lemma cone_tuple_local_surjectivity (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average)
    {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y₀ : complex_vector_main_multivariable_approximation N}
    {V₀ : Fin n → complex_vector_main_multivariable_approximation N} (h₀ : C.matrix_submodule_retraction y₀ (Fin.cons y₀ V₀)) {O : Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 (cone_coordinate_tuple C δ φ y₀ V₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.cone_set → ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ O := by
  have hy₀ : y₀ ∈ C.cone_set := h₀.1
  obtain ⟨-, -, h_extend_poly_y⟩ := hC N n C.toCone
  obtain ⟨-, -, -, eventually_near_zero, hcover⟩ := h_extend_poly_y y₀ hy₀
  obtain ⟨χ, hχ, h_sum_eq_5, hfr⟩ := eventually_near_zero V₀ h₀
  obtain ⟨h_embed_exists, cons_inj_pair⟩ := Fin.cons_injective2 h_sum_eq_5
  set g : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation N) := fun t => (χ t, fun j => fderiv ℂ χ t (standard_basis_vector_main_multivariable_approximation j)) with hg
  have hg0 : g 0 = (y₀, V₀) := by
    simp only [hg, h_embed_exists, Prod.mk.injEq, true_and]
    exact cons_inj_pair
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine hχ.continuousAt.prodMk (tendsto_pi_nhds.2 fun j => ?_)
    exact (hχ.fderiv.continuousAt.clm_apply continuousAt_const).tendsto
  have h_approx_bound_9 : Tendsto g (𝓝 0) (𝓝[{q | q.1 ∈ C.cone_set}] (y₀, V₀)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_iff.2 ⟨hgt, hfr.mono fun t ht => ht.1⟩
  have hmem : ∀ᶠ t in 𝓝 (0 : complex_vector_main_multivariable_approximation n), cone_coordinate_tuple C δ φ (g t).1 (g t).2 ∈ O :=
    ((cone_tuple_continuous hF hφ (p := (y₀, V₀)) hy₀).tendsto.comp h_approx_bound_9) hO
  have hW : {t | C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ cone_coordinate_tuple C δ φ (g t).1 (g t).2 ∈ O} ∈ 𝓝 0 :=
    hfr.and hmem
  have hz := eventually_nhdsWithin_iff.1 (hcover χ 0 hχ h_embed_exists hfr _ hW)
  refine hz.mono fun z hz hzC => ?_
  obtain ⟨t, ⟨htF, t_in_o⟩, c, rfl⟩ := hz hzC
  have hc : c ≠ 0 := by
    rintro rfl
    exact hzC.1 (zero_smul ℂ (χ t))
  refine ⟨c • fun j => fderiv ℂ χ t (standard_basis_vector_main_multivariable_approximation j), cone_scaling hG hC hc htF, ?_⟩
  rw [cone_tuple_scale_invariant hG hF hφ htF.1 _ hc]
  exact t_in_o

private lemma cone_bilinear_form_scaling (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (c : ℂ) (V : complex_vector_main_multivariable_approximation N) :
    C.submodule_x δ φ y (c • V) = ‖c‖ ^ 2 * C.submodule_x δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [product_upper_set, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖c‖ : ℂ) ^ 2) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma cone_bilinear_form_vanishes_on_ray (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (a : ℂ) : C.submodule_x δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  have := cone_bilinear_form_scaling hF (δ := δ) hφ hy 0 0
  simpa using this

private lemma cone_exists_bounded_decomposition (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average)
    {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} (hn : 0 < n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ ∑ j, C.submodule_x δ (fun _ => 0) y (V j) < n := by
  have hφ : smooth_scale_invariant (fun _ : complex_vector_main_multivariable_approximation N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨V₀, v_bound⟩ := ((hC N n C.toCone).2.2 y hy).2.1
  set s := ∑ j, C.submodule_x δ (fun _ => 0) y (V₀ j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (n / (|s| + 1))
  have height_of_pair_u_one : t ^ 2 = n / (|s| + 1) := Real.sq_sqrt (by positivity)
  have h_t_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let d : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => (t : ℂ)
  have det_bound_divisibility : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d, h_t_pos.ne']
  obtain ⟨hli, -⟩ := gram_det_invertible_transform hG v_bound.2.2 _ det_bound_divisibility
  have weighted_monomial_function : (fun a => ∑ b, Matrix.diagonal d a b • (Fin.cons y V₀ : Fin (n + 1) → complex_vector_main_multivariable_approximation N) b) =
      (Fin.cons y fun j => (t : ℂ) • V₀ j : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
    funext a
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun i => ?_) a <;> simp [d]
  refine ⟨fun j => (t : ℂ) • V₀ j, ⟨hy, fun a => ?_, weighted_monomial_function ▸ hli⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using v_bound.2.1 0
    · simpa using cone_smul_second_arg (v_bound.2.1 i.succ) (t : ℂ)
  · have hsum : ∑ j, C.submodule_x δ (fun _ => 0) y ((t : ℂ) • V₀ j) = t ^ 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cone_bilinear_form_scaling hF hφ hy]
      simp [Complex.norm_real, abs_of_pos h_t_pos]
    rw [hsum, height_of_pair_u_one]
    have h1 : n / (|s| + 1) * s ≤ n / (|s| + 1) * |s| :=
      mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
    have h2 : n / (|s| + 1) * |s| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    linarith

private lemma cone_negative_form_implies_membership (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n}
    {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) {V : complex_vector_main_multivariable_approximation N}
    (hV : C.busemann_retraction_structure y V) (hneg : C.submodule_x δ φ y V < 0) : C.good_frame_exists δ φ y := by
  have h_extend_poly_y := (hC N n C.toCone).2.2 y hy
  obtain ⟨V₀, v_bound⟩ := h_extend_poly_y.2.1
  set B : Fin (n + 1) → complex_vector_main_multivariable_approximation N := Fin.cons y V₀ with b_def
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h_extend_poly_y.2.2.1 B v_bound V hV)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have : V = a 0 • y := by
      rw [← ha, Fin.sum_univ_succ]
      simp [B, h]
    rw [this, cone_bilinear_form_vanishes_on_ray hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  set k : Fin (n + 1) := j.succ
  set f := C.submodule_x δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.submodule_x δ φ y (V₀ i)
  set E := Real.exp (-φ y) * squared_norm_sum_main_multivariable_approximation y ^ (n + 1)
  have hg : 0 < inner_product_of_up_maps_formula B := ((hG N (n + 1)).1 B).2.1.mpr v_bound.2.2
  set P := ‖a k‖ ^ 2 * inner_product_of_up_maps_formula B
  have hP : 0 < P := mul_pos (by positivity) hg
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_poly_coeff_nonneg : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have h_log_height_nonneg : 0 ≤ Q := div_nonneg (by positivity) hP.le
  set s := A + Q
  have hs0 : 0 ≤ s := add_nonneg h_poly_coeff_nonneg h_log_height_nonneg
  have approximation_bound_transfer : K + s * f < n := by
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_log_height_nonneg hneg.le
    have hK := le_abs_self K
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [add_mul]; linarith
  have hsP : E < s * P := by
    have : 0 ≤ A * P := mul_nonneg h_poly_coeff_nonneg hP.le
    have hE := le_abs_self E
    rw [add_mul]; linarith
  set t : ℝ := Real.sqrt s
  have height_of_pair_u_one : t ^ 2 = s := Real.sq_sqrt hs0
  let W : Fin n → complex_vector_main_multivariable_approximation N := Function.update V₀ j ((t : ℂ) • V)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i b => if i = k then (t : ℂ) * a b else (1 : Matrix _ _ ℂ) i b
  have hM : M = 1 + Matrix.replicateCol Unit (Pi.single k (1 : ℂ)) * Matrix.replicateRow Unit ((t : ℂ) • a - Pi.single k (1 : ℂ)) := by
    ext i b
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply]
    split_ifs <;> subst_vars <;> first | ring1 | (exfalso; exact ‹¬ _ = _› rfl)
  have det_bound_divisibility : M.det = (t : ℂ) * a k := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have weighted_monomial_function : (fun i => ∑ b, M i b • B b) = (Fin.cons y W : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
    funext i
    by_cases hi : i = k
    · subst hi
      have hk : (Fin.cons y W : Fin (n + 1) → complex_vector_main_multivariable_approximation N) k = (t : ℂ) • V := by simp [W, k]
      simp only [M, ite_true]
      rw [hk, ← ha, Finset.smul_sum]
      simp only [smul_smul]
    · simp only [M, hi, ite_false, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      cases i using Fin.cases with
      | zero => simp [B]
      | succ i' =>
        have : i' ≠ j := fun h => hi (by rw [h])
        simp [B, W, this]
  have h_t_pos : 0 < t := by
    apply Real.sqrt_pos.mpr
    have : 0 < Q := div_pos (by positivity) hP
    linarith
  have h_scalar_det_zero : M.det ≠ 0 := by rw [det_bound_divisibility]; exact mul_ne_zero (by exact_mod_cast h_t_pos.ne') hj
  obtain ⟨hli, gram_det_result⟩ := gram_det_invertible_transform hG v_bound.2.2 M h_scalar_det_zero
  rw [weighted_monomial_function] at hli gram_det_result
  refine ⟨W, ⟨hy, fun i => ?_, hli⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B] using v_bound.2.1 0
    · by_cases h : i' = j
      · subst h; simpa [W] using cone_smul_second_arg hV (t : ℂ)
      · simpa [W, h, B] using v_bound.2.1 i'.succ
  · have h_update_col : (fun i => C.submodule_x δ φ y (W i)) =
        Function.update (fun i => C.submodule_x δ φ y (V₀ i)) j (C.submodule_x δ φ y ((t : ℂ) • V)) := by
      funext i
      exact Function.apply_update (fun _ v => C.submodule_x δ φ y v) V₀ j _ i
    have hsum : ∑ i, C.submodule_x δ φ y (W i) = C.submodule_x δ φ y ((t : ℂ) • V) + K := by
      rw [show ∑ i, C.submodule_x δ φ y (W i) = ∑ i, (fun i => C.submodule_x δ φ y (W i)) i from rfl, h_update_col,
        Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [hsum, cone_bilinear_form_scaling hF hφ hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_t_pos, height_of_pair_u_one]
    linarith
  · rw [gram_det_result, det_bound_divisibility, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_t_pos, height_of_pair_u_one,
      mul_assoc]
    exact hsP


private lemma cone_interior_characterization {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {y : complex_vector_main_multivariable_approximation N}
    (hy : y ∈ C.cone_set) : C.good_frame_exists δ φ y ↔ ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧
      (cone_coordinate_tuple C δ φ y V).1 < n ∧ Real.exp (-(cone_coordinate_tuple C δ φ y V).2.2.2) < (cone_coordinate_tuple C δ φ y V).2.2.1 := by
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation y ^ (n + 1) := pow_pos (norm_pos_on_sphere hy.1) _
  simp only [cone_with_dual_gauss_kernel.good_frame_exists, cone_coordinate_tuple, lt_div_iff₀ hpos]

private lemma exists_eta_exp_bound {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private def eta_open_set (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma eta_open_set_isOpen (m η : ℝ) : IsOpen (eta_open_set m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma eta_open_set_antitone (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → eta_open_set m η ⊆ eta_open_set m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma local_eta_bound_exists {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {y : complex_vector_main_multivariable_approximation N}
    (hy : y ∈ C.cone_set) (h : C.good_frame_exists δ φ y) :
    ∃ η > 0, ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ eta_open_set n η := by
  obtain ⟨V, hV, h1, h2⟩ := (cone_interior_characterization hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exists_eta_exp_bound (b := (cone_coordinate_tuple C δ φ y V).2.1) h1 h2
  exact ⟨η, hη, V, hV, h3, h4⟩

private lemma uniform_eta_from_compact (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average)
    {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {S : Set (complex_vector_main_multivariable_approximation N)}
    (hS : IsCompact S) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.cone_set →
      ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.cone_set →
      ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', eta_bound, ht⟩
    have exists_orthogonal_nilpotent_element : 0 < min η η' := lt_min hη eta_bound
    refine ⟨min η η', exists_orthogonal_nilpotent_element, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_c_exists
      obtain ⟨V, hV, h_subring_refinement⟩ := hy h_c_exists
      exact ⟨V, hV, hmono _ _ exists_orthogonal_nilpotent_element (min_le_left _ _) h_subring_refinement⟩
    · filter_upwards [ht] with y hy h_c_exists
      obtain ⟨V, hV, h_subring_refinement⟩ := hy h_c_exists
      exact ⟨V, hV, hmono _ _ exists_orthogonal_nilpotent_element (min_le_right _ _) h_subring_refinement⟩
  · intro x hx
    obtain ⟨η, hη, V₀, v_bound, h_exists_6⟩ := h x hx
    have homogeneous_form_eval_diophantine_approximation_main_2 := cone_tuple_local_surjectivity hG hC hF hφ v_bound ((hO η).mem_nhds h_exists_6)
    refine ⟨interior {y | y ∈ C.cone_set → ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 homogeneous_form_eval_diophantine_approximation_main_2), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma uniform_eta_from_domain (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average)
    {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.cone_set, squared_norm_sum_main_multivariable_approximation y = 1 → ∃ η > 0, ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.cone_set, ∃ V, C.matrix_submodule_retraction y (Fin.cons y V) ∧ cone_coordinate_tuple C δ φ y V ∈ O η := by
  obtain ⟨η, hη, homogeneous_form_eval_diophantine_approximation_main_2⟩ := uniform_eta_from_compact hG hC hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := norm_pos_on_sphere hy.1
  set r : ℝ := Real.sqrt (squared_norm_sum_main_multivariable_approximation y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_smul_eq : c • y ∈ C.cone_set := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have hnorm : squared_norm_sum_main_multivariable_approximation (c • y) = 1 := by
    rw [norm_sq_smul_norm_sq_properties_and_scaling]
    have : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, hV, h_subring_refinement⟩ := homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhdsSet (c • y) ⟨h_smul_eq, hnorm⟩ h_smul_eq
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have h_eval_pair : c⁻¹ • c • y = y := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • V, ?_, ?_⟩
  · have := cone_scaling hG hC hc' hV
    rwa [h_eval_pair] at this
  · have := cone_tuple_scale_invariant hG hF hφ h_smul_eq V hc' (δ := δ)
    rw [h_eval_pair] at this
    rwa [this]

private lemma constant_shift_invariance (C : cone_with_dual_gauss_kernel N n) (δ a : ℝ) (y V : complex_vector_main_multivariable_approximation N) :
    C.submodule_x δ (fun _ => a) y V = C.submodule_x δ (fun _ => 0) y V := by
  simp [cone_with_dual_gauss_kernel.submodule_x, complex_hessian_quadratic_form_main_multivariable_approximation]

private lemma constant_function_satisfies_condition_main_multivariable_approximation (a : ℝ) : smooth_scale_invariant (fun _ : complex_vector_main_multivariable_approximation N => a) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

private lemma exists_constant_witness (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n}
    (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.global_good_frame_hypothesis δ fun _ => a := by
  obtain ⟨m, hm, cubic_diophantine_bound_for_helper_fn⟩ := uniform_eta_from_domain hG hC hF (C := C) (δ := δ) (constant_function_satisfies_condition_main_multivariable_approximation 0)
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨V, hV, hsum⟩ := cone_exists_bounded_decomposition hG hC hF (δ := δ) hn hy
      have gram_det_result : 0 < inner_product_of_up_maps_formula (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
        ((hG N (n + 1)).1 _).2.1.2 hV.2.2
      have h_ratio_in_oval : 0 < (cone_coordinate_tuple C δ (fun _ => 0) y V).2.2.1 :=
        div_pos gram_det_result (pow_pos (norm_pos_on_sphere hy.1) _)
      exact ⟨_, half_pos h_ratio_in_oval, V, hV, hsum, half_lt_self h_ratio_in_oval⟩)
  refine ⟨-Real.log m, constant_function_satisfies_condition_main_multivariable_approximation _, fun y hy => ?_⟩
  obtain ⟨V, hV, hsum, hlt⟩ := cubic_diophantine_bound_for_helper_fn y hy
  refine (cone_interior_characterization hy).2 ⟨V, hV, ?_, ?_⟩
  · simpa [cone_coordinate_tuple, constant_shift_invariance] using hsum
  · simpa [cone_coordinate_tuple, Real.exp_log hm] using hlt

private lemma perturbation_stability_main_multivariable_approximation (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n}
    {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (h : C.global_good_frame_hypothesis δ φ) : ∀ᶠ δ' in 𝓝 δ, C.global_good_frame_hypothesis δ' φ := by
  obtain ⟨η, hη, cubic_diophantine_bound_for_helper_fn⟩ := uniform_eta_from_domain hG hC hF h.1 (eta_open_set_isOpen n) (eta_open_set_antitone n)
    (fun y hy _ => local_eta_bound_exists hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' h_delta_prime_bound
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨V, hV, h1, h2⟩ := cubic_diophantine_bound_for_helper_fn y hy
  have schur_complement_nonneg : ∀ j, 0 ≤ normalized_schur_complement y (V j) := fun j => ((hG N 0).2 y hy.1).2 (V j) |>.2.1
  have hj : ∀ j, C.submodule_x δ' φ y (V j) ≤ C.submodule_x δ φ y (V j) + η * normalized_schur_complement y (V j) := by
    intro j
    have e : C.submodule_x δ' φ y (V j) = C.submodule_x δ φ y (V j) +
        (δ' - δ) * (C.submodule_x (δ + 1) φ y (V j) - C.submodule_x δ φ y (V j)) := by
      simp only [cone_with_dual_gauss_kernel.submodule_x]; ring
    have a₀ := ((hb₀ y hy).2 (V j)).1
    have a₁ := ((hb₁ y hy).2 (V j)).1
    have k₁ : (δ' - δ) * (C.submodule_x (δ + 1) φ y (V j) - C.submodule_x δ φ y (V j)) ≤
        |δ' - δ| * ((|b₀| + |b₁|) * normalized_schur_complement y (V j)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [schur_complement_nonneg j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * normalized_schur_complement y (V j)) ≤ η * normalized_schur_complement y (V j) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_delta_prime_bound.le (schur_complement_nonneg j)
    linarith
  have hsum : ∑ j, C.submodule_x δ' φ y (V j) ≤ ∑ j, C.submodule_x δ φ y (V j) + η * |∑ j, normalized_schur_complement y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => schur_complement_nonneg j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (cone_interior_characterization hy).2 ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [cone_coordinate_tuple]; linarith)) h2

private lemma scalar_mult_preserves_condition_main_multivariable_approximation (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) {c : ℂ} (hc : c ≠ 0)
    (h : C.good_frame_exists δ φ y) : C.good_frame_exists δ φ (c • y) := by
  obtain ⟨V, hV, h1, h2⟩ := (cone_interior_characterization hy).1 h
  have h_smul_eq : c • y ∈ C.cone_set := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have e := cone_tuple_scale_invariant hG hF hφ hy V hc (δ := δ)
  refine (cone_interior_characterization h_smul_eq).2 ⟨c • V, cone_scaling hG hC hc hV, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma compact_perturbation_bound (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average)
    {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {S : Set (complex_vector_main_multivariable_approximation N)}
    (hSC : S ⊆ C.cone_set) (hS : IsCompact S) (h : ∀ y ∈ S, C.good_frame_exists δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.cone_set → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.busemann_retraction_structure y V → complex_hessian_quadratic_form_main_multivariable_approximation ψ y V ≤ complex_hessian_quadratic_form_main_multivariable_approximation φ y V + η * normalized_schur_complement y V) → C.good_frame_exists δ ψ y := by
  obtain ⟨η, hη, homogeneous_form_eval_diophantine_approximation_main_2⟩ := uniform_eta_from_compact hG hC hF hφ hS (eta_open_set_isOpen n)
    (eta_open_set_antitone n) (fun y hy => local_eta_bound_exists (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with y hy h_c_exists ψ hψ h_main_hypothesis
  obtain ⟨V, hV, h1, h2⟩ := hy h_c_exists
  have schur_complement_nonneg : ∀ j, 0 ≤ normalized_schur_complement y (V j) := fun j => ((hG N 0).2 y h_c_exists.1).2 (V j) |>.2.1
  have hj : ∀ j, C.submodule_x δ ψ y (V j) ≤ C.submodule_x δ φ y (V j) + η * normalized_schur_complement y (V j) := by
    intro j
    have := h_main_hypothesis (V j) (by simpa using hV.2.1 j.succ)
    simp only [cone_with_dual_gauss_kernel.submodule_x]; linarith
  have hsum : ∑ j, C.submodule_x δ ψ y (V j) ≤ ∑ j, C.submodule_x δ φ y (V j) + η * |∑ j, normalized_schur_complement y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => schur_complement_nonneg j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation y ^ (n + 1) := pow_pos (norm_pos_on_sphere h_c_exists.1) _
  refine ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * squared_norm_sum_main_multivariable_approximation y ^ (n + 1) < inner_product_of_up_maps_formula (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
    have := h2; simp only [cone_coordinate_tuple] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem main_theorem_9 : gram_determinant := by
  intro hG hC hF N n C δ hn
  refine ⟨exists_constant_witness hG hC hF δ hn, fun φ hφ => perturbation_stability_main_multivariable_approximation hG hC hF hφ,
    fun φ hφ y hy => ⟨fun c hc h => scalar_mult_preserves_condition_main_multivariable_approximation hG hC hF hφ hy hc h,
      fun V hV hneg => cone_negative_form_implies_membership hG hC hF hφ hy hV hneg⟩,
    fun φ hφ S hSC hS h => compact_perturbation_bound hG hC hF hφ hSC hS h⟩

end bounded_height_framework.main_multivariable_approximation
