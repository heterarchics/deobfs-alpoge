module
public import Proofs.mahler_measure_lattice_reduction

public import Proofs.symplectic_theta_conjecture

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

private theorem subset_zero_locus_gaussian_theta_transformations_2 (g M : ℕ) :
    tau_eigenvalue_span g M ⊆ zeroLocus ℂ (vanishing_ideal_of_tau_set g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_zero_on_finset {g M : ℕ} {T : Finset (derivation_rank_kernel_structure g M)}
    (hT : good_finset_gaussian_theta_transformations M T) : eval 0 (product_of_variables_gaussian_theta_transformations T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem degree_bound_gaussian_theta_transformations_4 {g M d : ℕ} (pred_trace : nonzero_polynomial_in_ideal)
    {h : MvPolynomial (derivation_rank_kernel_structure g M) ℂ} {𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M) d}
    (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_of_tau_set g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := pred_trace g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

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

private theorem local_containment_in_set {g M d : ℕ} (eval_homogeneous_scaling_integral_nullstellensatz : theta_local_analyticity)
    (h_pred_trace_3 : local_parametrization_property_gaussian_theta_transformations) {h : MvPolynomial (derivation_rank_kernel_structure g M) ℂ}
    {𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M) d} (h𝒢 : 𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_of_tau_set g M) h)
    (hd : d ≤ g * (g + 1) / 2 + 1) (h0 : eval 0 h = 0)
    (det_ratio_eq : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0)
    {x : derivation_rank_kernel_structure g M → ℂ} (hxK : x ∈ tau_eigenvalue_span g M)
    (hxD : eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (vanishing_ideal_of_tau_set g M) ∩ O ⊆ tau_eigenvalue_span g M := by
  obtain ⟨τ, hτ, s, rfl⟩ := hxK
  have h_is_integral_27 := subset_zero_locus_gaussian_theta_transformations_2 g M ⟨τ, hτ, s, rfl⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact (h𝒢.2.2.2.2.2.2.1 _ h_is_integral_27 hxD).1 (by rw [zero_smul]; exact h0)
  obtain ⟨ε, hε, eventually_near_zero, hsmooth⟩ := eval_homogeneous_scaling_integral_nullstellensatz g M τ hτ
  obtain ⟨f, hf⟩ := det_ratio_eq τ hτ
  let θ : derivation_rank_kernel_structure g M → (upper_triangle_indices g → ℂ) → ℂ :=
    fun c t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c
  let Φ : ℂ × (upper_triangle_indices g → ℂ) → derivation_rank_kernel_structure g M → ℂ := fun w c => w.1 * θ c w.2
  have h_tau_deform_zero : tau_deformation_by_basis τ 0 = τ := by simp [tau_deformation_by_basis]
  have hΦ : ∀ w, Φ w = w.1 • eval_tau_at_c M (tau_deformation_by_basis τ w.2) := fun w => rfl
  have phi_zero : Φ (s, 0) = s • eval_tau_at_c M τ := by rw [hΦ, h_tau_deform_zero]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt
  have h_two_pi_i_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have has_deriv_at_smul_single : ∀ c p, fderiv ℂ (θ c) 0 (Pi.single p 1) =
      2 * Real.pi * I * theta_derivative_in_modular_direction M τ c p := fun c p => by
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : upper_triangle_indices g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : upper_triangle_indices g → ℂ)
    have hc := (hdiff c).comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : (θ c ∘ fun z : ℂ => z • (Pi.single p 1 : upper_triangle_indices g → ℂ)) =
        fun z => theta_series_zero_linear_term M (τ + z • symmetric_single_entry_matrix p) c := by
      funext z
      simp only [Function.comp, θ, tau_deformation_by_basis]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [theta_derivative_in_modular_direction, hc.deriv]
    field_simp
  have hD : ∀ c (v : upper_triangle_indices g → ℂ), fderiv ℂ (θ c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * theta_derivative_in_modular_direction M τ c p) := fun c v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (Pi.single p (v p) : upper_triangle_indices g → ℂ) = v p • Pi.single p 1 by
      ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, has_deriv_at_smul_single]
  have h_nat_degree_le : HasFDerivAt Φ (ContinuousLinearMap.pi fun c =>
      s • (fderiv ℂ (θ c) 0).comp (ContinuousLinearMap.snd ℂ ℂ (upper_triangle_indices g → ℂ)) +
        θ c 0 • ContinuousLinearMap.fst ℂ ℂ (upper_triangle_indices g → ℂ)) (s, 0) :=
    hasFDerivAt_pi.2 fun c => by
      have h1 : HasFDerivAt (fun w : ℂ × (upper_triangle_indices g → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (upper_triangle_indices g → ℂ)) (s, 0) := hasFDerivAt_fst
      have h2 := (hdiff c).comp ((s, 0) : ℂ × (upper_triangle_indices g → ℂ))
        (hasFDerivAt_snd (𝕜 := ℂ) (p := ((s, 0) : ℂ × (upper_triangle_indices g → ℂ))))
      exact h1.mul h2
  have hinj : Function.Injective (fderiv ℂ Φ (s, 0)) := by
    rw [h_nat_degree_le.fderiv, injective_iff_map_eq_zero]
    rintro ⟨μ, v⟩ ratio_le_sum_cross
    have height_bound_bilinear : ∀ c, s * fderiv ℂ (θ c) 0 v + theta_series_zero_linear_term M τ c * μ = 0 := fun c => by
      have := congrFun ratio_le_sum_cross c
      simpa [θ, h_tau_deform_zero] using this
    let u : Option (upper_triangle_indices g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have hu : (Matrix.of fun a t : Option (upper_triangle_indices g) =>
        t.elim (theta_series_zero_linear_term M τ (f a)) fun p => theta_derivative_in_modular_direction M τ (f a) p) *ᵥ u = 0 := by
      funext a
      rw [Pi.zero_apply, ← height_bound_bilinear (f a), hD, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
        add_comm]
      simp only [of_apply, Option.elim, u]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hf hu
    have hμ : μ = 0 := congrFun hu0 none
    have cons_le_sum_pairs : v = 0 := funext fun p => by
      have := congrFun hu0 (some p)
      simpa [u, hs, Real.pi_ne_zero, I_ne_zero] using this
    rw [hμ, cons_le_sum_pairs]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ Metric.ball 0 ε) :=
    contDiffOn_pi.2 fun c => contDiffOn_fst.mul ((hsmooth c).comp contDiffOn_snd fun w hw => hw.2)
  have hmaps : ∀ w ∈ Set.univ ×ˢ Metric.ball (0 : upper_triangle_indices g → ℂ) ε,
      Φ w ∈ zeroLocus ℂ (vanishing_ideal_of_tau_set g M) := fun w hw =>
    subset_zero_locus_gaussian_theta_transformations_2 g M
      ⟨tau_deformation_by_basis τ w.2, eventually_near_zero _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩
  have hdim : d ≤ Module.finrank ℂ (ℂ × (upper_triangle_indices g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      upper_triangle_cardinality_formula]
    omega
  obtain ⟨O, hO, h_dim_result⟩ := h_pred_trace_3 _ _ h d 𝒢 h𝒢 (ℂ × (upper_triangle_indices g → ℂ)) hdim Φ
    (Set.univ ×ˢ Metric.ball 0 ε) (s, 0) (isOpen_univ.prod Metric.isOpen_ball)
    ⟨trivial, Metric.mem_ball_self hε⟩ hcont hinj hmaps (by rw [phi_zero]; exact hxD)
  refine ⟨O, phi_zero ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h_dim_result hy
  exact ⟨tau_deformation_by_basis τ w.2, eventually_near_zero _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩

theorem product_degree_bound_main_result : height_discriminant_degree_bounds.product_degree_bound_property := by
  intro L₁ L₂ hprime pred_trace det_ratio_eq eval_homogeneous_scaling_integral_nullstellensatz hclosed h_extra_hypothesis h_second_component_20 unitary_inverse_product h_pred_trace_3 g
  obtain ⟨hM₁, galois_equiv_result⟩ := det_ratio_eq g
  obtain ⟨hM₂, h_subfield_subset⟩ := hclosed g
  beta_reduce
  generalize L₁ g = M₁ at hM₁ galois_equiv_result ⊢
  generalize L₂ g = M₂ at hM₂ h_subfield_subset ⊢
  refine ⟨Nat.mul_pos hM₁ hM₂, fun M hM hdvd x hx hχ => ?_⟩
  have h_dvd_trans_3 : M₁ ∣ M := dvd_trans (dvd_mul_right _ _) hdvd
  have h_dvd_trans_5 : M₂ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, eval_nonzero_5⟩ := hχ
  have hP := hprime g M
  have h_bound_4 : product_of_variables_gaussian_theta_transformations T ∉ vanishing_ideal_of_tau_set g M := fun hmem => eval_nonzero_5 (hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := h_extra_hypothesis _ (vanishing_ideal_of_tau_set g M) hP (product_of_variables_gaussian_theta_transformations T) h_bound_4
  have zero_locus_subset : zeroLocus ℂ (vanishing_ideal_of_tau_set g M) ∩ {y | eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0} ⊆
      tau_eigenvalue_span g M := by
    refine preconnected_subset_clopen (zero_locus_preconnected_gaussian_theta_transformations_3 unitary_inverse_product h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, h_approx_growth⟩, y_hyp⟩
      obtain ⟨O, hO, h_open_cover⟩ := local_containment_in_set eval_homogeneous_scaling_integral_nullstellensatz h_pred_trace_3 h𝒢 (degree_bound_gaussian_theta_transformations_4 pred_trace h𝒢)
        (eval_zero_on_finset hT) (galois_equiv_result M hM h_dvd_trans_3) y_hyp h_approx_growth
      exact ⟨O, hO, fun z hz => h_open_cover ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨poly_arg_vanishes, h_approx_growth⟩, mem_hypothesis⟩
      exact h_subfield_subset M hM h_dvd_trans_5 y mem_hypothesis ⟨T, hT, (h𝒢.2.2.2.2.2.2.1 y poly_arg_vanishes h_approx_growth).1⟩
    · have kernel_nonzero : aeval 𝒢.coord 𝒢.field_sum_sq_bound ∉ vanishing_ideal_of_tau_set g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [vanishing_ideal_of_tau_set, mem_vanishingIdeal_iff, not_forall] at kernel_nonzero
      obtain ⟨y, y_hyp, hy⟩ := kernel_nonzero
      refine ⟨y, ⟨subset_zero_locus_gaussian_theta_transformations_2 g M y_hyp, ?_⟩, y_hyp⟩
      intro h0
      apply hy
      rw [aeval_eq_eval_gaussian_theta_transformations, eval_aeval_composition_gaussian_theta_transformations_6]
      exact h0
  exact h_subfield_subset M hM h_dvd_trans_5 x (closure_mono zero_locus_subset (h_second_component_20 _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, eval_nonzero_5⟩

end bounded_height_framework_2.gaussian_theta_transformations
