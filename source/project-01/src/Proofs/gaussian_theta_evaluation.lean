module

public import Proofs.character_variety_prime_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem upper_triangle_cardinality_formula (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem shift_zero_eq_identity (τ : Matrix (Fin g) (Fin g) ℂ) : tau_deformation_by_basis τ 0 = τ := by
  simp [tau_deformation_by_basis]

private theorem polynomial_evaluation_continuity {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 := by
  simp only [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem finset_nonempty {M : ℕ} {T : Finset (derivation_rank_kernel_structure g M)}
    (hT : good_finset_gaussian_theta_transformations M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem subset_zero_locus_gaussian_theta_transformations_3 (g M : ℕ) :
    character_variety_points g M ⊆ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem aeval_eq_eval_gaussian_theta_transformations {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem aeval_coord_eval_commute {ι : Type} {d : ℕ} (𝒢 : coordinate_change_data ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.coord_change_map x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def phi_function_definition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (upper_triangle_indices g → ℂ)) : derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * theta_series_zero_linear_term M (tau_deformation_by_basis τ w.2) c)
    (fun f => w.1 ^ dimension_formula_g g * extended_frame_determinant M (tau_deformation_by_basis τ w.2) f)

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

private theorem fderiv_formula_exponential {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : derivation_rank_kernel_structure g M}
    (hθ : DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0)
    (v : upper_triangle_indices g → ℂ) :
    fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * theta_derivative_in_modular_direction M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← fderv_at_zero_single_basis hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem injective_fderiv_phi {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : extended_frame_determinant M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (phi_function_definition M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (phi_function_definition M τ) (s, 0)) := by
  set L := fderiv ℂ (phi_function_definition M τ) (s, 0)
  have hcomp : ∀ (c : derivation_rank_kernel_structure g M) (u : ℂ × (upper_triangle_indices g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * theta_derivative_in_modular_direction M τ c p) +
        theta_series_zero_linear_term M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (upper_triangle_indices g → ℂ) =>
        w.1 * theta_series_zero_linear_term M (tau_deformation_by_basis τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (upper_triangle_indices g → ℂ) =>
        theta_series_zero_linear_term M (tau_deformation_by_basis τ w.2) c)
        ((fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (upper_triangle_indices g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (upper_triangle_indices g → ℂ) → upper_triangle_indices g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (upper_triangle_indices g → ℂ)) (s, 0) := hasFDerivAt_snd
        have h_theta_5 : HasFDerivAt (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c)
            (fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (upper_triangle_indices g → ℂ))) := (hθ c).hasFDerivAt
        exact h_theta_5.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (upper_triangle_indices g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, shift_zero_eq_identity] at h3
    rw [h3, fderiv_formula_exponential (hθ c)]
  have h_two_pi_i_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (upper_triangle_indices g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have det_bound_divisibility : (Matrix.of fun a t : Option (upper_triangle_indices g) =>
      t.elim (theta_series_zero_linear_term M τ (f a)) fun p => theta_derivative_in_modular_direction M τ (f a) p).det ≠ 0 := hf
  have h_submodule_le : (Matrix.of fun a t : Option (upper_triangle_indices g) =>
      t.elim (theta_series_zero_linear_term M τ (f a)) fun p => theta_derivative_in_modular_direction M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, theta_derivative_in_modular_direction M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * theta_derivative_in_modular_direction M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility h_submodule_le
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs h_two_pi_i_ne_zero)

private theorem local_containment_zero_locus {M : ℕ}
    (h_frame_nonvanishing_2 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0)
    (hθ : theta_local_analyticity) (hW : smooth_perturbation_property) (theta_deriv_indep : local_parametrization_property_gaussian_theta_transformations)
    {T : Finset (derivation_rank_kernel_structure g M)} (hT : good_finset_gaussian_theta_transformations M T) {d : ℕ}
    (𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_gaussian_theta_transformations_3 g M) (rename Sum.inl (product_of_variables_gaussian_theta_transformations T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ}
    (hy : y ∈ character_variety_points g M) (hD : eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M) ∩ O ⊆ character_variety_points g M := by
  have hy0 := subset_zero_locus_gaussian_theta_transformations_3 g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := finset_nonempty hT
    apply hh
    rw [eval_rename, product_of_variables_gaussian_theta_transformations, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := h_frame_nonvanishing_2 τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (upper_triangle_indices g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (upper_triangle_indices g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, phi_function_definition M τ w ∈ character_variety_points g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (phi_function_definition M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : upper_triangle_indices g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (phi_function_definition M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have complex_sign_to_zmod2 : phi_function_definition M τ (s, 0) = Sum.elim (fun c => s * theta_series_zero_linear_term M τ c)
      (fun f => s ^ dimension_formula_g g * extended_frame_determinant M τ f) := by
    simp only [phi_function_definition, shift_zero_eq_identity]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (upper_triangle_indices g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      upper_triangle_cardinality_formula]
    omega
  obtain ⟨O, hO, h_dim_result⟩ := theta_deriv_indep _ _ _ d 𝒢 h𝒢 (ℂ × (upper_triangle_indices g → ℂ)) hdim
    (phi_function_definition M τ) V (s, 0) hV hw₀ hsmooth
    (injective_fderiv_phi hs hf hθ₀ hΦ)
    (fun w hw => subset_zero_locus_gaussian_theta_transformations_3 g M (hcone w hw)) (by rwa [complex_sign_to_zmod2])
  rw [complex_sign_to_zmod2] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h_dim_result hz
  rw [← hwz]
  exact hcone w hw

private theorem degree_bound_for_containment (h_nontrivial_2 : nontrivial_relation_property) {M : ℕ}
    {h : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_gaussian_theta_transformations_3 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, algebra_map_injective_2⟩ := h_nontrivial_2 g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact algebra_map_injective_2

private theorem global_containment_zero_locus {M : ℕ}
    (h_frame_nonvanishing_2 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0)
    (h_nontrivial_2 : nontrivial_relation_property) (hθ : theta_local_analyticity) (hW : smooth_perturbation_property)
    (h_span_ideal : ∀ x ∈ closure (character_variety_points g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) → x ∈ character_variety_points g M)
    (h_covering_connected : covering_space_connected) (theta_deriv_indep : local_parametrization_property_gaussian_theta_transformations)
    {T : Finset (derivation_rank_kernel_structure g M)} (hT : good_finset_gaussian_theta_transformations M T) {d : ℕ}
    (𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_gaussian_theta_transformations_3 g M) (rename Sum.inl (product_of_variables_gaussian_theta_transformations T))) :
    zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M) ∩ {y | eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0} ⊆
      character_variety_points g M := by
  have hd := degree_bound_for_containment h_nontrivial_2 𝒢 h𝒢
  obtain ⟨h_nat_degree_bound_3, hirr, hD0, hind, -, h_f_eq_enreal, hnum, hsurj, hsep⟩ := id h𝒢
  set auxiliary_structure_for_height_bound := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.field_sum_sq_bound ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected auxiliary_structure_for_height_bound := h_covering_connected d 𝒢.eqn 𝒢.field_sum_sq_bound h_nat_degree_bound_3 hirr hD0 hsep
  have : ConnectedSpace auxiliary_structure_for_height_bound := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ :=
    fun p i => eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) p.1 p.2 / eval p.1 𝒢.field_sum_sq_bound
  have hinv : ∀ y ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M), eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0 →
      inv (𝒢.coord_change_map y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) (𝒢.coord_change_map y) (eval y 𝒢.sep) / eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ auxiliary_structure_for_height_bound, inv p ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M) ∧
      𝒢.coord_change_map (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : auxiliary_structure_for_height_bound => inv p.1 :=
    continuous_pi fun i => ((polynomial_evaluation_continuity _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set auxiliary_structure_for_height_bound := {p | inv p.1 ∈ character_variety_points g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (character_variety_points g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact h_span_ideal _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, h_dim_result⟩ := local_containment_zero_locus h_frame_nonvanishing_2 hθ hW theta_deriv_indep hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact h_dim_result ⟨(hcov q.1 q.2).1, hq⟩
  have kernel_nonzero : S.Nonempty := by
    have hnot := hind 𝒢.field_sum_sq_bound hD0
    simp only [vanishing_ideal_gaussian_theta_transformations_3, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, h_fixed_point_2⟩ := hnot
    rw [aeval_eq_eval_gaussian_theta_transformations, aeval_coord_eval_commute] at h_fixed_point_2
    have norm_nonneg_z := subset_zero_locus_gaussian_theta_transformations_3 g M hz
    refine ⟨⟨(𝒢.coord_change_map z, eval z 𝒢.sep), h_fixed_point_2, h_f_eq_enreal z norm_nonneg_z⟩, ?_⟩
    change inv (𝒢.coord_change_map z, eval z 𝒢.sep) ∈ character_variety_points g M
    rw [hinv z norm_nonneg_z h_fixed_point_2]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left kernel_nonzero.ne_empty
  rintro y ⟨hy, h_approx_growth⟩
  have hmem : (⟨(𝒢.coord_change_map y, eval y 𝒢.sep), h_approx_growth, h_f_eq_enreal y hy⟩ : auxiliary_structure_for_height_bound) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.coord_change_map y, eval y 𝒢.sep) ∈ character_variety_points g M at hmem
  rwa [hinv y hy h_approx_growth] at hmem

theorem hypothesis_chain_leads_to_zero_locus : hypothesis_chain_b_gaussian_theta_transformations := by
  intro h_applied_lemma h_nontrivial_2 h_intro_var_75 hθ hW poly_span_vanishing h_param_3 h_density_property h_covering_connected theta_deriv_indep g
  obtain ⟨M₁, hM₁, h_frame_nonvanishing_2⟩ := h_intro_var_75 g
  obtain ⟨M₂, hM₂, h_span_ideal⟩ := poly_span_vanishing g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM log_height_division_bound x hx ⟨T, hT, hχ⟩ => ?_⟩
  have h_height_div := h_span_ideal M hM (dvd_trans (dvd_mul_left _ _) log_height_division_bound)
  refine h_height_div x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (product_of_variables_gaussian_theta_transformations T) ∉ vanishing_ideal_gaussian_theta_transformations_3 g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [aeval_eq_eval_gaussian_theta_transformations, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := h_param_3 _ _ (h_applied_lemma g M) _ hh
  exact closure_mono (global_containment_zero_locus
    (h_frame_nonvanishing_2 M hM (dvd_trans (dvd_mul_right _ _) log_height_division_bound)) h_nontrivial_2 hθ hW h_height_div h_covering_connected theta_deriv_indep hT 𝒢 h𝒢)
    (h_density_property _ _ _ d 𝒢 (h_applied_lemma g M) h𝒢 hx)

end bounded_height_framework_2.gaussian_theta_transformations
