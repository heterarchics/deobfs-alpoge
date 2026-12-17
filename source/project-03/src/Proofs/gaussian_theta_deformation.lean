module

public import Proofs.deformation_gaussian_theta

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem shift_zero_eq_identity (τ : Matrix (Fin g) (Fin g) ℂ) : tau_deformation_by_basis τ 0 = τ := by
  simp [tau_deformation_by_basis]

private theorem continuous_linear_map_expansion {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : D v = ∑ j, v j * D (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private theorem fderv_at_zero_single_basis {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : derivation_rank_kernel_structure g M}
    {L : (upper_triangle_indices g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) L 0) (p : upper_triangle_indices g) :
    L (Pi.single p 1) = 2 * Real.pi * I * theta_derivative_in_modular_direction M τ c p := by
  have has_deriv_at_smul_single : (fun t : ℂ => theta_series_zero_linear_term M (τ + t • symmetric_single_entry_matrix p) c) =
      (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : upper_triangle_indices g → ℂ) := by
    funext t
    simp [tau_deformation_by_basis, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : upper_triangle_indices g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : upper_triangle_indices g → ℂ)
  have h2 : HasFDerivAt (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : upper_triangle_indices g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← has_deriv_at_smul_single] at hd
  have h_two_pi_i_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [theta_derivative_in_modular_direction, hd.deriv, mul_div_cancel₀ _ h_two_pi_i_ne_zero]

private theorem inl_decomposition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) :
    (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => deformation_map_gaussian_theta_transformations M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * theta_series_zero_linear_term M (tau_deformation_by_basis τ w.1) c := by
  funext w
  simp only [deformation_map_gaussian_theta_transformations, sum_elim_linear_map_gaussian_theta_transformations_3, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, eval_tau_at_c]

private theorem inr_decomposition_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) :
    (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => deformation_map_gaussian_theta_transformations M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ w.1) w.2.1 c := by
  funext w
  simp only [deformation_map_gaussian_theta_transformations, sum_elim_linear_map_gaussian_theta_transformations_3, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem contdiff_from_component {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : derivation_rank_kernel_structure g M, ContDiffOn ℂ 1
      (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (deformation_map_gaussian_theta_transformations M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [inl_decomposition]
    have hmaps : Set.MapsTo
        (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        theta_series_zero_linear_term M (tau_deformation_by_basis τ w.1) c)
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, theta_series_zero_linear_term] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [inr_decomposition_gaussian_theta_transformations]
    have hmaps : Set.MapsTo
        (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ w.1) w.2.1 c)
        (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem fderiv_injective_gaussian_theta_transformations {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : derivation_rank_kernel_structure g M, ContDiffOn ℂ 1
      (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : extended_frame_determinant M τ f ≠ 0)
    {J : Option (Fin g) → derivation_rank_kernel_structure g M} (left_kernel_of_one_minus_eps : extended_jacobian_determinant M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (deformation_map_gaussian_theta_transformations M τ) (0, z₀, 1, 1)) := by
  set w₀ : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : derivation_rank_kernel_structure g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have h_ball_is_open : IsOpen (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (deformation_map_gaussian_theta_transformations M τ) w₀ :=
    ((contdiff_from_component hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (h_ball_is_open.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : derivation_rank_kernel_structure g M,
      DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0 := fun c => by
    have h_lift_preserves_pair : DifferentiableAt ℂ (fun t : upper_triangle_indices g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : upper_triangle_indices g → ℂ) h_lift_preserves_pair
    simpa only [Function.comp_def, id_eq, theta_series_zero_linear_term] using h
  set L := fderiv ℂ (deformation_map_gaussian_theta_transformations M τ) w₀
  have hs : HasFDerivAt (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have h_height_pair_u_one : HasFDerivAt (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have complexification_tensor_lift : ∀ (u : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : derivation_rank_kernel_structure g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0 u.1 +
        theta_series_zero_linear_term M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [inl_decomposition] at h1
    have psi_zero_eq : HasFDerivAt (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c)
        (fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have moller_character_formula := psi_zero_eq.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        theta_series_zero_linear_term M (tau_deformation_by_basis τ w.1) c)
        ((fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using moller_character_formula
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, shift_zero_eq_identity, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : derivation_rank_kernel_structure g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
        theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [inr_decomposition_gaussian_theta_transformations] at h1
    have moller_character_formula := (hφ c z₀).hasFDerivAt.comp w₀ h_height_pair_u_one
    have hd : HasFDerivAt (fun w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
          theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (upper_triangle_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using moller_character_formula
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      shift_zero_eq_identity, one_mul] at h3
    rw [h3]
  have hz : ∀ c : derivation_rank_kernel_structure g M, fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) z₀ =
      (fderiv ℂ (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
        theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (upper_triangle_indices g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (upper_triangle_indices g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) =
        (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
          theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c) ∘ Prod.mk (0 : upper_triangle_indices g → ℂ) := by
      funext z
      simp [shift_zero_eq_identity]
    rw [he]
    exact h.fderiv
  have h_two_pi_i_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (upper_triangle_indices g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have h_submodule_le : (Matrix.of fun a t : Option (upper_triangle_indices g) =>
      t.elim (theta_series_zero_linear_term M τ (f a)) fun p => theta_derivative_in_modular_direction M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := complexification_tensor_lift u (f a)
    rw [hu, continuous_linear_map_expansion] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, theta_derivative_in_modular_direction M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [fderv_at_zero_single_basis (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf h_submodule_le
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have height_of_finite_family_nonneg : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left h_two_pi_i_ne_zero
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have h_special_eigvec : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, height_of_finite_family_nonneg] at h
    have h_linear_map_3 : fderiv ℂ (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
        theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 (J a)) (0, z₀) ((0 : upper_triangle_indices g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
          theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 (J a)) (0, z₀) ((0 : upper_triangle_indices g → ℂ), u.2.1) =
          fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, continuous_linear_map_expansion]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - h_linear_map_3
  have boolean_component_weight := Matrix.eq_zero_of_mulVec_eq_zero left_kernel_of_one_minus_eps h_special_eigvec
  have hr0 : u.2.2.2 = 0 := congrFun boolean_component_weight none
  have norm_nonneg_z : u.2.1 = 0 := funext fun j => congrFun boolean_component_weight (some j)
  exact Prod.ext height_of_finite_family_nonneg (Prod.ext norm_nonneg_z (Prod.ext hs0 hr0))

theorem main_theorem_instance_gaussian_theta_transformations_5 : analytic_to_ramification_implication := by
  intro h_intro_var_53 h_galois_elem formally_smooth_3 g
  obtain ⟨M₁, hM₁, hF⟩ := h_intro_var_53 g
  obtain ⟨M₂, hM₂, morphism_evaluation_at_points⟩ := h_galois_elem g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := formally_smooth_3 g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := morphism_evaluation_at_points M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, contdiff_from_component hC, fderiv_injective_gaussian_theta_transformations hε hC hf left_kernel_of_one_minus_eps⟩

end bounded_height_framework.gaussian_theta_transformations
