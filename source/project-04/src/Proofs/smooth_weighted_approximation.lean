import Proofs.viscosity_solution_equiv
import Proofs.hausdorff_null_measure
import Proofs.quadratic_defect_norm_estimates
import Proofs.normalized_matrix_entry_ratio

open MeasureTheory Metric Set Filter Topology Complex Module
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

open normalized_matrix_entry_ratio_2

private lemma contDiff1_sum_finite {N : ℕ} {ι : Type} [Fintype ι] (e : ι → complex_vector_main_multivariable_approximation N → ℝ) (p : ι → ℝ) (y V : complex_vector_main_multivariable_approximation N)
    (he : ∀ i, ContDiffAt ℝ 2 (e i) y) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => ∑ i, p i * e i z) y V = ∑ i, p i * complex_hessian_quadratic_form_main_multivariable_approximation (e i) y V := by
  have hd : ∀ᶠ z in 𝓝 y, ∀ i, DifferentiableAt ℝ (e i) z := by
    rw [eventually_all]
    intro i
    filter_upwards [(he i).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => ∑ i, p i * e i z) =ᶠ[𝓝 y] fun z => ∑ i, p i • fderiv ℝ (e i) z := by
    filter_upwards [hd] with z hz
    exact (HasFDerivAt.fun_sum fun i _ => ((hz i).hasFDerivAt.const_mul (p i))).fderiv
  have h2 : HasFDerivAt (fun z => ∑ i, p i • fderiv ℝ (e i) z) (∑ i, p i • fderiv ℝ (fderiv ℝ (e i)) y) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (p i)
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h1.fderiv_eq, h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib.symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma composition_smoothness {N n : ℕ} {ψ : complex_vector_main_multivariable_approximation N → ℝ} (hψ : smooth_scale_invariant ψ) {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N}
    {t : complex_vector_main_multivariable_approximation n} (hχ : AnalyticAt ℂ χ t) (h0 : χ t ≠ 0) : ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
  ((hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0))).comp t
    ((hχ.contDiffAt (n := ∞)).restrict_scalars ℝ)

private lemma homogeneity_of_fderiv {N : ℕ} {h : complex_vector_main_multivariable_approximation N → ℝ} (hh : smooth_scale_invariant h) {c : ℂ} (hc : c ≠ 0)
    {x : complex_vector_main_multivariable_approximation N} (hx : x ≠ 0) (W : complex_vector_main_multivariable_approximation N) : fderiv ℝ h x W = fderiv ℝ h (c • x) (c • W) := by
  let M : complex_vector_main_multivariable_approximation N →L[ℝ] complex_vector_main_multivariable_approximation N := (c • ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation N)).restrictScalars ℝ
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hd : DifferentiableAt ℝ h (c • x) :=
    ((hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hcx)).differentiableAt (by simp))
  have H : HasFDerivAt (h ∘ M) ((fderiv ℝ h (c • x)).comp M) x :=
    (show HasFDerivAt h (fderiv ℝ h (c • x)) (M x) from hd.hasFDerivAt).comp x M.hasFDerivAt
  have he : h ∘ M = h := funext fun z => by simpa [M] using hh.2 c z hc
  rw [he] at H
  rw [H.fderiv]
  simp [M]

private lemma cone_fderiv_bound {N n : ℕ} (C : Cone N n) {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {t : complex_vector_main_multivariable_approximation n}
    (hF : C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)) (e : complex_vector_main_multivariable_approximation n) : C.busemann_retraction_structure (χ t) (fderiv ℂ χ t e) := by
  intro j
  have he : e = ∑ k, e k • pigeonhole_large_coordinate k := by
    ext m
    simp [pigeonhole_large_coordinate, Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul]
  have := hF.2.1 k.succ j
  simp only [analytic_jacobian_extension, Fin.cons_succ] at this
  rw [this, smul_zero]

private noncomputable def weighted_sum_def_main_multivariable_approximation {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) (y : complex_vector_main_multivariable_approximation N) : ℝ :=
  ∑ i, p i * normalized_matrix_entry_ratio i y

private lemma weighted_sum_has_property_main_multivariable_approximation {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) :
    smooth_scale_invariant (weighted_sum_def_main_multivariable_approximation p) := by
  refine ⟨ContDiffOn.sum fun i _ => contDiffOn_const.mul (ratio_is_contDiff i).1, fun c y hc => ?_⟩
  simp [weighted_sum_def_main_multivariable_approximation, (ratio_is_contDiff _).2 c y hc]

private lemma add_preserves_property_cone_bound_implication_chain {N : ℕ} {f g : complex_vector_main_multivariable_approximation N → ℝ} (hf : smooth_scale_invariant f) (hg : smooth_scale_invariant g) :
    smooth_scale_invariant (f + g) :=
  ⟨hf.1.add hg.1, fun c y hc => by simp [hf.2 c y hc, hg.2 c y hc]⟩

private lemma complex_vector_rank_strictly_less_than_product {n : ℕ} :
    finrank ℝ (complex_vector_main_multivariable_approximation n) < finrank ℝ (ℝ × (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ)) := by
  have h1 : finrank ℝ (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) = finrank ℝ (complex_vector_main_multivariable_approximation n) := by
    rw [← (LinearMap.toContinuousLinearMap : (complex_vector_main_multivariable_approximation n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  rw [Module.finrank_prod, h1, Module.finrank_self]
  omega

private lemma zero_volume_degenerate_set {N n : ℕ} (C : Cone N n) (hC : cone_regularization_property)
    (f : complex_vector_main_multivariable_approximation N → ℝ) (hf : smooth_scale_invariant f)
    (y₀ : complex_vector_main_multivariable_approximation N) (hy₀ : y₀ ∈ C.cone_set) : ∃ S ∈ 𝓝[C.cone_set] y₀, volume {p : Fin N × Fin N × Bool → ℝ |
      ∃ y ∈ C.cone_set ∩ S, f y + weighted_sum_def_main_multivariable_approximation p y = 0 ∧
        ∀ V, C.busemann_retraction_structure y V → fderiv ℝ (f + weighted_sum_def_main_multivariable_approximation p) y V = 0} = 0 := by
  obtain ⟨-, -, hloc⟩ := hC N n C
  obtain ⟨-, ⟨V₀, v_bound⟩, -, embed_extended_into_augmented, hcov⟩ := hloc y₀ hy₀
  obtain ⟨χ, h_chi_2, h_embed_exists, h_embedding_witness⟩ := embed_extended_into_augmented V₀ v_bound
  have h_chi_zero : χ 0 = y₀ := by simpa [analytic_jacobian_extension] using congrFun h_embed_exists 0
  set U := interior {t | AnalyticAt ℂ χ t ∧ C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)}
  have h_bound_39 : U ∈ 𝓝 0 := interior_mem_nhds.2 (h_chi_2.eventually_analyticAt.and h_embedding_witness)
  have hUt : ∀ t ∈ U, AnalyticAt ℂ χ t ∧ C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) := fun t ht =>
    (interior_subset ht : t ∈ {t | AnalyticAt ℂ χ t ∧ C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)})
  refine ⟨{z | ∃ t ∈ U, ∃ c : ℂ, z = c • χ t}, hcov χ 0 h_chi_2 h_chi_zero h_embedding_witness U h_bound_39, ?_⟩
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ t ∈ U, ∀ ψ : complex_vector_main_multivariable_approximation N → ℝ, smooth_scale_invariant ψ → ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
    fun t ht ψ hψ => composition_smoothness hψ (hUt t ht).1 (hUt t ht).2.1.1
  let a : complex_vector_main_multivariable_approximation n → ℝ × (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) := fun t => (f (χ t), fderiv ℝ (f ∘ χ) t)
  let v : Fin N × Fin N × Bool → complex_vector_main_multivariable_approximation n → ℝ × (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) :=
    fun i t => (normalized_matrix_entry_ratio i (χ t), fderiv ℝ (normalized_matrix_entry_ratio i ∘ χ) t)
  let L : complex_vector_main_multivariable_approximation n → (Fin N × Fin N × Bool → ℝ) →L[ℝ] ℝ × (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) :=
    fun t => ∑ i, (ContinuousLinearMap.proj i).smulRight (v i t)
  have h_shift_deriv : ∀ t ∈ U, ∀ p, L t p = (weighted_sum_def_main_multivariable_approximation p (χ t), fderiv ℝ (weighted_sum_def_main_multivariable_approximation p ∘ χ) t) := by
    intro t ht p
    have hd : HasFDerivAt (weighted_sum_def_main_multivariable_approximation p ∘ χ) (∑ i, p i • fderiv ℝ (normalized_matrix_entry_ratio i ∘ χ) t) t :=
      HasFDerivAt.fun_sum fun i _ =>
        (((aeval_homogeneous_scaling_span_integrality_transcendence t ht _ (ratio_is_contDiff i)).differentiableAt (by simp)).hasFDerivAt.const_mul (p i))
    rw [hd.fderiv]
    simp [L, v, weighted_sum_def_main_multivariable_approximation, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t := fun t ht =>
    ((aeval_homogeneous_scaling_span_integrality_transcendence t ht f hf).of_le (by simp)).prodMk ((aeval_homogeneous_scaling_span_integrality_transcendence t ht f hf).fderiv_right (by simp))
  have fatou_component : ∀ i, ∀ t ∈ U, ContDiffAt ℝ 1 (v i) t := fun i t ht =>
    ((aeval_homogeneous_scaling_span_integrality_transcendence t ht _ (ratio_is_contDiff i)).of_le (by simp)).prodMk
      ((aeval_homogeneous_scaling_span_integrality_transcendence t ht _ (ratio_is_contDiff i)).fderiv_right (by simp))
  have hLc : ∀ t ∈ U, ContDiffAt ℝ 1 L t := fun t ht =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (fatou_component i t ht)
  have hsurj : ∀ t ∈ U, Function.Surjective (L t) := by
    intro t ht ⟨r, l⟩
    have hF := (hUt t ht).2
    have hx : χ t ≠ 0 := hF.1.1
    obtain ⟨u, hu⟩ := linear_independent_extension_normalized_matrix_entry_ratio (analytic_jacobian_extension χ t) hF.2.2
      (Fin.cons 0 fun j => (l (pigeonhole_large_coordinate j) : ℂ) - I * l (I • pigeonhole_large_coordinate j))
    have hw : star (star u) ⬝ᵥ χ t = 0 := by simpa [analytic_jacobian_extension] using hu 0
    obtain ⟨q, zero_character_bounded_denominator, h_fourth_component_2⟩ := orthogonal_complement_existence_normalized_matrix_entry_ratio (χ t) (star u) hx hw
    let q₁ : Fin N × Fin N × Bool → ℝ := fun i => if i.1 = i.2.1 ∧ i.2.2 = false then 1 else 0
    have hq₁ : ∀ y, y ≠ 0 → weighted_sum_def_main_multivariable_approximation q₁ y = 1 := fun y hy => by
      rw [← diagonal_ratios_sum_to_one y hy]
      simp [weighted_sum_def_main_multivariable_approximation, q₁, Fintype.sum_prod_type]
    have hL₁ : L t q₁ = (1, 0) := by
      rw [h_shift_deriv t ht]
      have aeval_height_bound_height_valuation_bounds : weighted_sum_def_main_multivariable_approximation q₁ ∘ χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(hUt t ht).1.continuousAt.eventually_ne hx] with s hs
        exact hq₁ _ hs
      rw [aeval_height_bound_height_valuation_bounds.fderiv_eq, hq₁ _ hx]
      simp
    have hL₂ : L t q = (0, l) := by
      rw [h_shift_deriv t ht]
      refine Prod.ext (by simpa [weighted_sum_def_main_multivariable_approximation] using zero_character_bounded_denominator) ?_
      ext e
      have h_q_in_omega_set : DifferentiableAt ℝ (weighted_sum_def_main_multivariable_approximation q) (χ t) :=
        ((weighted_sum_has_property_main_multivariable_approximation q).1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
      have chi_differentiable_at : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
        (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [(h_q_in_omega_set.hasFDerivAt.comp t chi_differentiable_at).fderiv]
      change fderiv ℝ (fun y => ∑ i, q i * normalized_matrix_entry_ratio i y) (χ t) (fderiv ℂ χ t e) = l e
      rw [h_fourth_component_2, star_star]
      have he : e = ∑ k, e k • pigeonhole_large_coordinate k := by
        ext m
        simp [pigeonhole_large_coordinate, Finset.sum_apply, Pi.single_apply]
      have hle : l e = ∑ k, ((e k).re * l (pigeonhole_large_coordinate k) + (e k).im * l (I • pigeonhole_large_coordinate k)) := by
        conv_lhs => rw [he]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : e k • pigeonhole_large_coordinate k = (e k).re • pigeonhole_large_coordinate k + (e k).im • (I • pigeonhole_large_coordinate k) := by
          ext m
          simp only [pigeonhole_large_coordinate, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
          split_ifs <;> simp
        rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hle]
      conv_lhs => rw [he]
      rw [map_sum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      have hk := hu k.succ
      simp only [analytic_jacobian_extension, Fin.cons_succ] at hk
      rw [hk]
      simp [Complex.mul_re]
    refine ⟨r • q₁ + q, ?_⟩
    rw [map_add, map_smul, hL₁, hL₂]
    simp
  refine measure_mono_null ?_ (null_set_affine_preimage.global_null_set_of_affine_preimage U isOpen_interior a L ha hLc hsurj
    complex_vector_rank_strictly_less_than_product)
  rintro p ⟨y, ⟨hy, t, ht, c, rfl⟩, h0, hT⟩
  have hF := (hUt t ht).2
  have hx : χ t ≠ 0 := hF.1.1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (zero_smul ℂ _)
  have hh := add_preserves_property_cone_bound_implication_chain hf (weighted_sum_has_property_main_multivariable_approximation p)
  refine ⟨t, ht, ?_⟩
  have bilinear_form_action_on_basis := ((aeval_homogeneous_scaling_span_integrality_transcendence t ht f hf).differentiableAt (by simp))
  have main_theorem_assembly_3 := ((aeval_homogeneous_scaling_span_integrality_transcendence t ht _ (weighted_sum_has_property_main_multivariable_approximation p)).differentiableAt (by simp))
  have hcomp : (f + weighted_sum_def_main_multivariable_approximation p) ∘ χ = f ∘ χ + weighted_sum_def_main_multivariable_approximation p ∘ χ := rfl
  have h_is_unit_diff : DifferentiableAt ℝ (f + weighted_sum_def_main_multivariable_approximation p) (χ t) :=
    (hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have chi_differentiable_at : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
    (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [h_shift_deriv t ht p]
  refine Prod.ext ?_ ?_
  · have := h0
    rw [hf.2 c _ hc, (weighted_sum_has_property_main_multivariable_approximation p).2 c _ hc] at this
    simpa [a] using this
  · ext e
    have h1 : fderiv ℝ (f ∘ χ) t + fderiv ℝ (weighted_sum_def_main_multivariable_approximation p ∘ χ) t =
        fderiv ℝ ((f + weighted_sum_def_main_multivariable_approximation p) ∘ χ) t := by
      rw [hcomp, fderiv_add bilinear_form_action_on_basis main_theorem_assembly_3]
    have h2 : fderiv ℝ ((f + weighted_sum_def_main_multivariable_approximation p) ∘ χ) t e =
        fderiv ℝ (f + weighted_sum_def_main_multivariable_approximation p) (χ t) (fderiv ℂ χ t e) := by
      rw [(h_is_unit_diff.hasFDerivAt.comp t chi_differentiable_at).fderiv]
      rfl
    have hW := cone_fderiv_bound C hF e
    have hW' := ((hloc (χ t) hF.1).1 c hc).2 _ hW
    have hT' : C.busemann_retraction_structure (c • χ t) (c • fderiv ℂ χ t e) := fun j => by rw [dotProduct_smul, hW' j, smul_zero]
    simp only [a, Prod.snd_add]
    rw [h1, h2, homogeneity_of_fderiv hh hc hx, hT _ hT']
    rfl

theorem main_result_hypothesis_chain : prop_m2_hypothesis_chain := by
  intro hL hG hC N n C f hf η hη
  choose K hK using fun i : Fin N × Fin N × Bool =>
    quadratic_defect_and_norm_estimates.bounded_by_quadratic_defect_and_norm_estimates hL hG _ (ratio_is_contDiff i)
  set ρ := η / (Fintype.card (Fin N × Fin N × Bool) + ∑ i, |K i| + 1) with h_rho_def_3
  have hden : 0 < (Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1 := by positivity
  have hρ : 0 < ρ := div_pos hη hden
  have rho_eta_identity : ((Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1) * ρ = η := by
    rw [h_rho_def_3]
    field_simp
  set submodule_bound_def := {p : Fin N × Fin N × Bool → ℝ | ∃ y ∈ C.cone_set, f y + weighted_sum_def_main_multivariable_approximation p y = 0 ∧
    ∀ V, C.busemann_retraction_structure y V → fderiv ℝ (f + weighted_sum_def_main_multivariable_approximation p) y V = 0}
  have volume_zero : volume submodule_bound_def = 0 := by
    choose! S hS hSn using fun y (hy : y ∈ C.cone_set) => zero_volume_degenerate_set C hC f hf y hy
    obtain ⟨T, hTs, h_continuous_6, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hS
    refine measure_mono_null ?_ ((measure_biUnion_null_iff h_continuous_6).2 fun y₀ hy₀ => hSn y₀ (hTs hy₀))
    rintro p ⟨y, hy, h0, hT⟩
    obtain ⟨y₀, h_mem_iunion_3, hyS⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨y₀, h_mem_iunion_3, y, ⟨hy, hyS⟩, h0, hT⟩
  obtain ⟨p, hp, h_not_in_ball⟩ : ∃ p ∈ ball (0 : Fin N × Fin N × Bool → ℝ) ρ, p ∉ submodule_bound_def := by
    by_contra hcon
    push Not at hcon
    exact (measure_ball_pos volume _ hρ).ne' (measure_mono_null hcon volume_zero)
  have hpi : ∀ i, |p i| ≤ ρ := fun i => by
    have h1 := norm_le_pi_norm p i
    rw [mem_ball, dist_zero_right] at hp
    rw [← Real.norm_eq_abs]
    linarith
  refine ⟨weighted_sum_def_main_multivariable_approximation p, weighted_sum_has_property_main_multivariable_approximation p, fun y hy => ⟨?_, fun V => ?_⟩, fun y hy h0 => ?_⟩
  · calc |weighted_sum_def_main_multivariable_approximation p y| ≤ ∑ i, |p i * normalized_matrix_entry_ratio i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N × Fin N × Bool, ρ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hpi i) (ratio_bounded_by_one i y) (abs_nonneg _) hρ.le).trans_eq (mul_one ρ)
      _ = Fintype.card (Fin N × Fin N × Bool) * ρ := by simp
      _ ≤ η := by
          rw [← rho_eta_identity]
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (K i)]
  · have schur_complement_nonneg : 0 ≤ normalized_schur_complement y V := ((hG N 0).2 y hy).2 V |>.2.1
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ i, ContDiffAt ℝ 2 (normalized_matrix_entry_ratio i) y := fun i =>
      ((ratio_is_contDiff i).1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    change |complex_hessian_quadratic_form_main_multivariable_approximation (fun z => ∑ i, p i * normalized_matrix_entry_ratio i z) y V| ≤ η * normalized_schur_complement y V
    rw [contDiff1_sum_finite _ p y V aeval_homogeneous_scaling_span_integrality_transcendence]
    calc |∑ i, p i * complex_hessian_quadratic_form_main_multivariable_approximation (normalized_matrix_entry_ratio i) y V| ≤ ∑ i, |p i * complex_hessian_quadratic_form_main_multivariable_approximation (normalized_matrix_entry_ratio i) y V| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ * (|K i| * normalized_schur_complement y V) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (hpi i) (((hK i y hy V).trans ?_)) (abs_nonneg _) hρ.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) schur_complement_nonneg
      _ = (∑ i, |K i|) * ρ * normalized_schur_complement y V := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ η * normalized_schur_complement y V := by
          refine mul_le_mul_of_nonneg_right ?_ schur_complement_nonneg
          rw [← rho_eta_identity]
          nlinarith
  · by_contra hcon
    push Not at hcon
    exact h_not_in_ball ⟨y, hy, h0, hcon⟩

end bounded_height_framework.main_multivariable_approximation
