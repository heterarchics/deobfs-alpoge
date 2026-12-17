module

public import Proofs.jacobian_vanishing_ideal

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

private theorem upper_triangle_cardinality_formula (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  have height_bound_bilinear : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (upper_triangle_indices g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [height_bound_bilinear]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem aeval_eq_eval_gaussian_theta_transformations {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem eval_aeval_composition_gaussian_theta_transformations_6 {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem polynomial_evaluation_continuity {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 := by
  simp only [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem zero_locus_preconnected_gaussian_theta_transformations_3 {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : coordinate_change_data ι d} (unitary_inverse_product : covering_space_connected)
    (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0}) := by
  obtain ⟨h_nat_degree_bound_3, hirr, hD, -, -, bounded_integral_power_and_root, hnum, hlift, hsep⟩ := h𝒢
  have hC := (unitary_inverse_product d 𝒢.eqn 𝒢.field_sum_sq_bound h_nat_degree_bound_3 hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) p.1 p.2 / eval p.1 𝒢.field_sum_sq_bound
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 →
      ψ (𝒢.coord_change_map x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) (𝒢.coord_change_map x) (eval x 𝒢.sep) / eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.field_sum_sq_bound ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.coord_change_map x, eval x 𝒢.sep), ⟨hs, bounded_integral_power_and_root x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (polynomial_evaluation_continuity _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem preconnected_subset_clopen {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (kernel_nonzero : (W ∩ K).Nonempty) : W ⊆ K := by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  let S : Set W := {y | (y : X) ∈ K}
  have hS : IsClopen S := by
    constructor
    · have hSc : S = Subtype.val ⁻¹' closure K := by
        ext y
        exact ⟨fun hy => subset_closure hy, fun hy => hclosed ⟨y.2, hy⟩⟩
      rw [hSc]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨O, hO, h_open_cover⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => h_open_cover ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := kernel_nonzero
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem parametric_set_in_zero_locus (g M : ℕ) :
    parametric_solution_set g M ⊆ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_zero_on_finset {g M : ℕ} {T : Finset (derivation_rank_kernel_structure g M)}
    (hT : good_finset_gaussian_theta_transformations M T) : eval 0 (product_of_variables_gaussian_theta_transformations T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem degree_bound_gaussian_theta_transformations_4 {g M d : ℕ} (pred_trace : ideal_generation_prop)
    {h : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    {𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) d}
    (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_gaussian_theta_transformations_2 g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := pred_trace g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem frechet_derivative_formula {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : derivation_rank_kernel_structure g M) {L : (upper_triangle_indices g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) L 0)
    (v : upper_triangle_indices g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * theta_derivative_in_modular_direction M τ c p) := by
  have h_two_pi_i_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have has_deriv_at_smul_single : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * theta_derivative_in_modular_direction M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : upper_triangle_indices g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : upper_triangle_indices g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : upper_triangle_indices g → ℂ)) =
        fun z => theta_series_zero_linear_term M (τ + z • symmetric_single_entry_matrix p) c := by
      funext z
      simp only [Function.comp, tau_deformation_by_basis]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [theta_derivative_in_modular_direction, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : upper_triangle_indices g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, has_deriv_at_smul_single]

private theorem continuous_linear_map_basis_expansion_gaussian_theta_transformations {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem neighborhood_containment {g M d : ℕ} (eval_homogeneous_scaling_integral_nullstellensatz : theta_local_analyticity)
    (h_smoothness_2 : local_smoothness_prop) (h_pred_trace_3 : local_parametrization_property_gaussian_theta_transformations)
    {h : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    {𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) d}
    (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_gaussian_theta_transformations_2 g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (first_map_eq : ∀ y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (h_second_in_k0 : ∀ y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (det_ratio_eq : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0)
    (h_siegel_height_bound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → derivation_rank_kernel_structure g M, extended_jacobian_determinant M τ z I ≠ 0)
    {x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ} (hxK : x ∈ parametric_solution_set g M)
    (hxD : eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∩ O ⊆ parametric_solution_set g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have h_is_integral_27 := parametric_set_in_zero_locus g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ h_is_integral_27 hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact first_map_eq _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact h_second_in_k0 _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := eval_homogeneous_scaling_integral_nullstellensatz g M τ hτ
  obtain ⟨ε₂, hε₂, eventually_near_zero, h_eps2_prop⟩ := h_smoothness_2 g M τ hτ
  obtain ⟨f, hf⟩ := det_ratio_eq τ hτ
  obtain ⟨K, hK⟩ := h_siegel_height_bound τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : derivation_rank_kernel_structure g M → (upper_triangle_indices g → ℂ) → ℂ :=
    fun c t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c
  let F : derivation_rank_kernel_structure g M → (upper_triangle_indices g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)) →
      derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ := fun w =>
    Sum.elim (w.1.1 • eval_tau_at_c M (tau_deformation_by_basis τ w.2.1))
      (w.1.2 • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ w.2.1) w.2.2 c)
  have h_tau_deform_zero : tau_deformation_by_basis τ 0 = τ := by simp [tau_deformation_by_basis]
  have phi_zero : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • eval_tau_at_c M τ) (r • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z₁ c) := by
    simp only [Φ, h_tau_deform_zero]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h_has_fderiv_4 : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((h_eps2_prop c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have morphism_evaluation_at_points : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have opaque_X_property_from_group_data : HasFDerivAt (fun w : Fin g → ℂ => ((0 : upper_triangle_indices g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (upper_triangle_indices g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (h_has_fderiv_4 c).comp z₁ opaque_X_property_from_group_data
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : upper_triangle_indices g → ℂ), w)) =
        fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c := by
      funext w
      simp [F, h_tau_deform_zero]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using continuous_linear_map_basis_expansion_gaussian_theta_transformations
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (upper_triangle_indices g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have h_nat_degree_le : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have h_has_fderiv_5 : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact h_has_fderiv_5.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))) (h_has_fderiv_4 c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [h_nat_degree_le.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ ratio_le_sum_cross
    have height_bound_bilinear : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun ratio_le_sum_cross (Sum.inl c)
    have h_fderiv_eq_zero : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun ratio_le_sum_cross (Sum.inr c)
    let a : Option (upper_triangle_indices g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (upper_triangle_indices g) =>
        t.elim (theta_series_zero_linear_term M τ (f b)) fun p => theta_derivative_in_modular_direction M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have h_siegel_exists : θ (f b) 0 = theta_series_zero_linear_term M τ (f b) := by simp [θ, h_tau_deform_zero]
      rw [Pi.zero_apply, ← height_bound_bilinear (f b), frechet_derivative_formula (f b) (hdiff (f b)), h_siegel_exists, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have cons_le_sum_pairs : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst cons_le_sum_pairs
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = theta_series_with_shift_gaussian_theta_transformations_3 M τ z₁ (K e) := by simp [F, h_tau_deform_zero]
      rw [Pi.zero_apply, ← h_fderiv_eq_zero (K e), morphism_evaluation_at_points, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have corollary_Q := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun corollary_Q none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun corollary_Q (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((h_eps2_prop c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : upper_triangle_indices g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) := fun w hw =>
    parametric_set_in_zero_locus g M ⟨tau_deformation_by_basis τ w.2.1,
      eventually_near_zero _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((upper_triangle_indices g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      upper_triangle_cardinality_formula, Fintype.card_fin]
    omega
  obtain ⟨O, hO, h_dim_result⟩ := h_pred_trace_3 _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [phi_zero]; exact hxD)
  refine ⟨O, phi_zero ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h_dim_result hy
  exact ⟨tau_deformation_by_basis τ w.2.1,
    eventually_near_zero _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem main_implication_chain_instance_gaussian_theta_transformations : main_implication_3_gaussian_theta_transformations := by
  intro hprime pred_trace det_ratio_eq h_siegel_height_bound eval_homogeneous_scaling_integral_nullstellensatz h_smoothness_2 hclosed h_extra_hypothesis h_second_component_20 unitary_inverse_product h_pred_trace_3 g
  obtain ⟨M₁, hM₁, galois_equiv_result⟩ := det_ratio_eq g
  obtain ⟨M₂, hM₂, h_m2_exists_3⟩ := h_siegel_height_bound g
  obtain ⟨M₃, h_m3_exists, h_subfield_subset⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_m3_exists,
    fun M hM hdvd x hx hχ cone_witt_cond => ?_⟩
  have h_dvd_trans_3 : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have h_dvd_trans_5 : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have m3_dvd_m : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, eval_nonzero_5⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := cone_witt_cond
  have hP := hprime g M
  have heval : ∀ y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ,
      eval y (rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have h_bound_4 : rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c₀) ∉ vanishing_ideal_gaussian_theta_transformations_2 g M :=
    fun hmem => mul_ne_zero eval_nonzero_5 hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := h_extra_hypothesis _ (vanishing_ideal_gaussian_theta_transformations_2 g M) hP _ h_bound_4
  have first_map_eq : ∀ y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ,
      eval y (rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, eval_zero_on_finset hT, zero_mul]
  have h_second_in_k0 : ∀ y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ,
      eval y (rename Sum.inl (product_of_variables_gaussian_theta_transformations T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have zero_locus_subset : zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∩ {y | eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0} ⊆
      parametric_solution_set g M := by
    refine preconnected_subset_clopen (zero_locus_preconnected_gaussian_theta_transformations_3 unitary_inverse_product h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, h_approx_growth⟩, y_hyp⟩
      obtain ⟨O, hO, h_open_cover⟩ := neighborhood_containment eval_homogeneous_scaling_integral_nullstellensatz h_smoothness_2 h_pred_trace_3 h𝒢 (degree_bound_gaussian_theta_transformations_4 pred_trace h𝒢)
        first_map_eq h_second_in_k0 (galois_equiv_result M hM h_dvd_trans_3) (h_m2_exists_3 M hM h_dvd_trans_5) y_hyp h_approx_growth
      exact ⟨O, hO, fun z hz => h_open_cover ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨poly_arg_vanishes, h_approx_growth⟩, mem_hypothesis⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y poly_arg_vanishes h_approx_growth).1
      rw [heval] at hyh
      exact h_subfield_subset M hM m3_dvd_m y mem_hypothesis ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have kernel_nonzero : aeval 𝒢.coord 𝒢.field_sum_sq_bound ∉ vanishing_ideal_gaussian_theta_transformations_2 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [vanishing_ideal_gaussian_theta_transformations_2, mem_vanishingIdeal_iff, not_forall] at kernel_nonzero
      obtain ⟨y, y_hyp, hy⟩ := kernel_nonzero
      refine ⟨y, ⟨parametric_set_in_zero_locus g M y_hyp, ?_⟩, y_hyp⟩
      intro h0
      apply hy
      rw [aeval_eq_eval_gaussian_theta_transformations, eval_aeval_composition_gaussian_theta_transformations_6]
      exact h0
  exact h_subfield_subset M hM m3_dvd_m x (closure_mono zero_locus_subset (h_second_component_20 _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, eval_nonzero_5⟩
    ⟨c₀, hc₀⟩

end bounded_height_framework_2.gaussian_theta_transformations
