import Proofs.braid_monodromy_axioms
import Proofs.roots_continuous_deform
import Proofs.removable_singularity_extension

noncomputable section

open Set Filter Topology Metric Polynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

variable {k d : ℕ}

private def vandermonde_moment_matrix (b : ℂ × ℂ → Fin k → ℂ) (u : integral_data k d) (T : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum

private def bilinear_phase_function (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (u : integral_data k d) (T : ℂ) : Fin k → ℂ :=
  fun a => ((u.F T).roots.map fun Y => e (T, Y) * b (T, Y) a).sum

private theorem det_differentiable_root_continuation_monodromy {A : ℂ → Matrix (Fin k) (Fin k) ℂ} {T₀ : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun T => A T i j) T₀) : DifferentiableAt ℂ (fun T => (A T).det) T₀ := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem matrix_inverse_mul_differentiable {A : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → Fin k → ℂ} {T₀ : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun T => A T i j) T₀) (frame_derivative_formula : ∀ i, DifferentiableAt ℂ (fun T => v T i) T₀)
    (h : (A T₀).det ≠ 0) : DifferentiableAt ℂ (fun T => (A T)⁻¹ *ᵥ v T) T₀ := by
  have hadj : ∀ i j, DifferentiableAt ℂ (fun T => (A T).adjugate i j) T₀ := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine det_differentiable_root_continuation_monodromy fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp
    · simpa [Matrix.updateRow_ne hr] using hA r c
  rw [differentiableAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact (((det_differentiable_root_continuation_monodromy hA).inv h).mul (hadj i j)).mul (frame_derivative_formula j)

private theorem det_bound_by_column_norms {A : Matrix (Fin k) (Fin k) ℂ} {M : ℝ} (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ k.factorial * M ^ k := by
  rw [Matrix.det_apply']
  calc _ ≤ ∑ σ : Equiv.Perm (Fin k), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), M ^ k := by
        gcongr with σ
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
        rw [norm_mul, hs, one_mul, norm_prod]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin k, M := by
              gcongr with i; exact h _ _
          _ = M ^ k := by simp
    _ = _ := by simp [Fintype.card_perm]

private theorem vandermonde_interpolation_bound (u : integral_data k d) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) {T : ℂ} {M : ℝ}
    (hsep : (u.F T).Separable) (total_coeff_degree : (u.F T).natDegree = k) (det_bound_divisibility : (vandermonde_moment_matrix b u T).det ≠ 0)
    (hb : ∀ Y, (u.F T).IsRoot Y → ‖b (T, Y)‖ ≤ M ∧ ‖e (T, Y)‖ ≤ M) :
    (∀ Y, (u.F T).IsRoot Y → e (T, Y) = ∑ a, ((vandermonde_moment_matrix b u T)⁻¹ *ᵥ bilinear_phase_function b e u T) a * b (T, Y) a) ∧
    ∀ a, ‖((vandermonde_moment_matrix b u T)⁻¹ *ᵥ bilinear_phase_function b e u T) a‖ ^ 2 * ‖(vandermonde_moment_matrix b u T).det‖ ≤ ((k.factorial : ℝ) * M ^ k) ^ 2 := by
  set R := (u.F T).roots.toFinset with hR
  have hnd : (u.F T).roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : Fintype.card R = k := by
    rw [Fintype.card_coe, hR, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, total_coeff_degree]
  let σ : Fin k ≃ R := (Fintype.equivFinOfCardEq hcard).symm
  have hsum : ∀ φ : ℂ → ℂ, ((u.F T).roots.map φ).sum = ∑ j, φ (σ j) := by
    intro φ
    have h1 : (u.F T).roots = R.val := by rw [hR, Multiset.toFinset_val, hnd.dedup]
    rw [h1, ← Finset.sum_eq_multiset_sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp σ fun y : R => φ y).symm
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j a => b (T, σ j) a
  let E : Fin k → ℂ := fun j => e (T, σ j)
  have hG : vandermonde_moment_matrix b u T = Bᵀ * B := by
    ext a a'
    simp only [vandermonde_moment_matrix, Matrix.of_apply, hsum, Matrix.mul_apply, Matrix.transpose_apply, B]
  have frame_derivative_formula : bilinear_phase_function b e u T = Bᵀ *ᵥ E := by
    funext a
    simp only [bilinear_phase_function, hsum, Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, E, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h_det_bound_5 : (vandermonde_moment_matrix b u T).det = B.det ^ 2 := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose]; ring
  have hB : B.det ≠ 0 := by
    intro h0; apply det_bound_divisibility; rw [h_det_bound_5, h0]; ring
  have h_bounded_6 : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have det_transpose_is_unit : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hg : (vandermonde_moment_matrix b u T)⁻¹ *ᵥ bilinear_phase_function b e u T = B⁻¹ *ᵥ E := by
    rw [hG, frame_derivative_formula, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ det_transpose_is_unit, Matrix.mul_one]
  rw [hg]
  refine ⟨fun Y hY => ?_, fun a => ?_⟩
  · have h_evals_vanish : Y ∈ R := by
      rw [hR, Multiset.mem_toFinset, Polynomial.mem_roots hsep.ne_zero]; exact hY
    obtain ⟨j, hj⟩ := σ.surjective ⟨Y, h_evals_vanish⟩
    have hY' : Y = (σ j : ℂ) := by rw [hj]
    have h2 : B *ᵥ (B⁻¹ *ᵥ E) = E := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_bounded_6, Matrix.one_mulVec]
    have h3 := congrFun h2 j
    simp only [Matrix.mulVec, dotProduct, B, E, Matrix.of_apply] at h3
    rw [hY', ← h3]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · have h_p_divides : ∀ i j, ‖(B.updateCol a E) i j‖ ≤ M := by
      intro i j
      have hr : (u.F T).IsRoot (σ i : ℂ) := by
        have h' : (σ i : ℂ) ∈ (u.F T).roots.toFinset := (σ i).2
        exact (Polynomial.mem_roots hsep.ne_zero).1 (Multiset.mem_toFinset.1 h')
      by_cases hj : j = a
      · subst hj; simpa [E] using (hb _ hr).2
      · rw [Matrix.updateCol_ne hj]
        exact (norm_le_pi_norm (b (T, σ i)) j).trans (hb _ hr).1
    have hD := det_bound_by_column_norms h_p_divides
    have hga : (B⁻¹ *ᵥ E) a = (B.det)⁻¹ * (B.updateCol a E).det := by
      rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
        Matrix.cramer_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [hga, h_det_bound_5, norm_mul, norm_pow, norm_inv, mul_pow, inv_pow, mul_assoc, mul_comm _ (‖B.det‖ ^ 2),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hB)), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hD 2

theorem vandermonde_section_prop_g_alias : prop_g_implication_root_continuation_monodromy := by
  intro hP k d u O b e c M hk hO hc hu hz det_bound_divisibility
  obtain ⟨-, -, h_theta⟩ := hP k d hk
  obtain ⟨h_nat_degree_bound_3, hfin, -, commutator_in_r, non_splitting_chain⟩ := h_theta u
  have pad_separable : (pad_with_N u.2).Separable := hu.2
  have kernel_nonzero : ∀ T, (u.F T).Separable → (pad_with_N u.2).eval T ≠ 0 := by
    intro T hT h0
    obtain ⟨n, hn, hsum⟩ := hu.1 T
    have hnk : n = k := by
      have := (hn.and (commutator_in_r T hT)).exists
      obtain ⟨r, h1, h2⟩ := this
      exact h1.symm.trans h2
    subst hnk
    have : (pad_with_N u.2).rootMultiplicity T = 0 := by omega
    rw [Polynomial.rootMultiplicity_eq_zero_iff] at this
    exact pad_separable.ne_zero (this h0)
  have h_nonzero_det : ∀ T ∈ O, (u.F T).Separable → (vandermonde_moment_matrix b u T).det ≠ 0 := by
    intro T hT hs h0
    have h1 := det_bound_divisibility T hT hs
    have h2 : (Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det = 0 := h0
    rw [h2, norm_zero] at h1
    have : ‖(pad_with_N u.2).eval T‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc) (norm_nonneg _)
    exact kernel_nonzero T hs (norm_eq_zero.1 this)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ T ∈ O, (u.F T).Separable → ∀ Y, (u.F T).IsRoot Y → ‖b (T, Y)‖ ≤ M ∧ ‖e (T, Y)‖ ≤ M :=
    fun T hT hs Y hY => ⟨(hz (T, Y) ⟨hT, hs, hY⟩).2.1, (hz (T, Y) ⟨hT, hs, hY⟩).2.2.1⟩
  set g : ℂ → Fin k → ℂ := fun T => (vandermonde_moment_matrix b u T)⁻¹ *ᵥ bilinear_phase_function b e u T with hg
  have hgd : DifferentiableOn ℂ g (O \ {T | ¬(u.F T).Separable}) := by
    intro T₀ hT₀
    have hs₀ : (u.F T₀).Separable := not_not.1 hT₀.2
    obtain ⟨W, hW, h_w_prop, Y, h_diff_at_5, h_exp_neg_small⟩ := roots_continuous_deformation_2.roots_continuous_deformation hP hk u hs₀
    set R := (u.F T₀).roots.toFinset with hR
    have h_w_none_eq : W ∈ 𝓝 T₀ := hW.mem_nhds h_w_prop
    have bounded_integral_power_and_root : ∀ y ∈ R, ∀ T ∈ W, (u.F T).IsRoot (Y y T) := by
      intro y hy T hT
      have hm : Y y T ∈ (u.F T).roots := by rw [(h_exp_neg_small T hT).2]; exact Multiset.mem_map_of_mem _ hy
      exact (Polynomial.mem_roots (h_exp_neg_small T hT).1.ne_zero).1 hm
    have h_separation_3 : ∀ y ∈ R, (T₀, Y y T₀) ∈ u.def_X O := fun y hy => ⟨hT₀.1, hs₀, bounded_integral_power_and_root y hy T₀ h_w_prop⟩
    have h_smul_in_poly : ∀ y ∈ R, DifferentiableAt ℂ (fun T => (T, Y y T)) T₀ := fun y hy =>
      differentiableAt_id.prodMk ((h_diff_at_5 y hy).differentiableAt h_w_none_eq)
    have h_abs_le : ∀ y ∈ R, ∀ a, DifferentiableAt ℂ (fun T => b (T, Y y T) a) T₀ := by
      intro y hy a
      have h1 : DifferentiableAt ℂ b (T₀, Y y T₀) := (hz _ (h_separation_3 y hy)).1.differentiableAt
      exact differentiableAt_pi.1 (h1.comp T₀ (h_smul_in_poly y hy)) a
    have ramification_idx_eq : ∀ y ∈ R, ∀ᶠ T in 𝓝 T₀, e (T, Y y T) = e (T₀, Y y T₀) := by
      intro y hy
      have ht : Tendsto (fun T => (T, Y y T)) (𝓝 T₀) (𝓝[u.def_X univ] (T₀, Y y T₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨(h_smul_in_poly y hy).continuousAt.tendsto,
          Filter.mem_of_superset h_w_none_eq fun T hT => ⟨mem_univ _, (h_exp_neg_small T hT).1, bounded_integral_power_and_root y hy T hT⟩⟩
      exact ht.eventually (hz _ (h_separation_3 y hy)).2.2.2
    have sum_mem_2 : ∀ φ : ℂ → ℂ → ℂ, ∀ T ∈ W, ((u.F T).roots.map (φ T)).sum = ∑ y ∈ R, φ T (Y y T) := by
      intro φ T hT
      rw [(h_exp_neg_small T hT).2, Multiset.map_map]
      rfl
    have hA : ∀ a a', DifferentiableAt ℂ (fun T => vandermonde_moment_matrix b u T a a') T₀ := by
      intro a a'
      have hd : DifferentiableAt ℂ (fun T => ∑ y ∈ R, b (T, Y y T) a * b (T, Y y T) a') T₀ :=
        DifferentiableAt.fun_sum fun y hy => (h_abs_le y hy a).mul (h_abs_le y hy a')
      refine hd.congr_of_eventuallyEq (Filter.mem_of_superset h_w_none_eq fun T hT => ?_)
      exact sum_mem_2 (fun T Y => b (T, Y) a * b (T, Y) a') T hT
    have frame_derivative_formula : ∀ a, DifferentiableAt ℂ (fun T => bilinear_phase_function b e u T a) T₀ := by
      intro a
      have hd : DifferentiableAt ℂ (fun T => ∑ y ∈ R, e (T₀, Y y T₀) * b (T, Y y T) a) T₀ :=
        DifferentiableAt.fun_sum fun y hy => (h_abs_le y hy a).const_mul _
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [h_w_none_eq, (Filter.eventually_all_finset R).2 ramification_idx_eq] with T hT h_one_le_t_pow
      rw [bilinear_phase_function, sum_mem_2 (fun T Y => e (T, Y) * b (T, Y) a) T hT]
      exact Finset.sum_congr rfl fun y hy => by rw [h_one_le_t_pow y hy]
    exact (matrix_inverse_mul_differentiable hA frame_derivative_formula (h_nonzero_det T₀ hT₀.1 hs₀)).differentiableWithinAt
  obtain ⟨f, hf, hfg⟩ := removable_singularities.removable_singularities_extension_removable_singularities_3 (K := ((k.factorial : ℝ) * M ^ k) ^ 2) pad_separable hc hO
    hfin hgd (by
      intro T hT a
      have hs : (u.F T).Separable := not_not.1 hT.2
      have h1 := (vandermonde_interpolation_bound u b e hs (h_nat_degree_bound_3 T).2 (h_nonzero_det T hT.1 hs) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure T hT.1 hs)).2 a
      have h2 : c * ‖(pad_with_N u.2).eval T‖ ≤ ‖(vandermonde_moment_matrix b u T).det‖ := det_bound_divisibility T hT.1 hs
      calc c * ‖(pad_with_N u.2).eval T‖ * ‖g T a‖ ^ 2 ≤ ‖(vandermonde_moment_matrix b u T).det‖ * ‖g T a‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [mul_comm]; exact h1)
  refine ⟨f, hf, fun z hz' => ?_⟩
  obtain ⟨h_xj_in_o, hs, bounded_integral_power_and_root⟩ := hz'
  rw [hfg z.1 ⟨h_xj_in_o, not_not.2 hs⟩]
  exact (vandermonde_interpolation_bound u b e hs (h_nat_degree_bound_3 z.1).2 (h_nonzero_det z.1 h_xj_in_o hs) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure z.1 h_xj_in_o hs)).1 z.2 bounded_integral_power_and_root

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
