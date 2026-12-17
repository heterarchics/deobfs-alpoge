import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator

open Filter Topology Module

private def int_to_real_linear_map (ι : Type) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun := evaluate_over_D
  map_add' a b := by ext i; simp [evaluate_over_D]
  map_smul' c a := by ext i; simp [evaluate_over_D]

private theorem int_to_real_injective (ι : Type) : Function.Injective (int_to_real_linear_map ι) := by
  intro a b h
  funext i
  have := congrFun h i
  simpa [int_to_real_linear_map, evaluate_over_D] using this

private theorem nonzero_int_vec_norm_ge_one {ι : Type} [Fintype ι] (a : ι → ℤ) (ha : a ≠ 0) : 1 ≤ ‖evaluate_over_D a‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have h1 : (1 : ℝ) ≤ |(a i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  calc (1 : ℝ) ≤ ‖evaluate_over_D a i‖ := by simpa [evaluate_over_D, Real.norm_eq_abs] using h1
    _ ≤ ‖evaluate_over_D a‖ := norm_le_pi_norm (evaluate_over_D a) i

private theorem int_to_real_span_is_top (ι : Type) [Fintype ι] [DecidableEq ι] :
    Submodule.span ℝ (Set.range (evaluate_over_D : (ι → ℤ) → ι → ℝ)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ ι).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  funext j
  by_cases h : j = i
  · subst h; simp [evaluate_over_D]
  · simp [evaluate_over_D, h]

private theorem dense_subgroup_direction_existence {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [ProperSpace C] (Γ : AddSubgroup C) (h : ∀ r : ℝ, 0 < r → ∃ x ∈ Γ, x ≠ 0 ∧ ‖x‖ < r) :
    ∃ w : C, ‖w‖ = 1 ∧ ∀ t : ℝ, ∃ x : ℕ → C, (∀ k, x k ∈ Γ) ∧ Tendsto x atTop (𝓝 (t • w)) := by
  choose γ h_gamma_prop h_diag_bound_2 h_gamma_bound_7 using fun k : ℕ => h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hnorm : Tendsto (fun k => ‖γ k‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => (h_gamma_bound_7 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ k, 0 < ‖γ k‖ := fun k => norm_pos_iff.mpr (h_diag_bound_2 k)
  have hu : ∀ k, ‖γ k‖⁻¹ • γ k ∈ Metric.sphere (0 : C) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : C) 1).tendsto_subseq hu
  refine ⟨w, by simpa using hw, fun t => ?_⟩
  refine ⟨fun k => ⌊t / ‖γ (φ k)‖⌋ • γ (φ k), fun k => Γ.zsmul_mem (h_gamma_prop _) _, ?_⟩
  have hr : Tendsto (fun k => ‖γ (φ k)‖) atTop (𝓝 0) := hnorm.comp hφ.tendsto_atTop
  have hfl : Tendsto (fun k => (⌊t / ‖γ (φ k)‖⌋ : ℝ) * ‖γ (φ k)‖) atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hr
    have hp := hpos (φ k)
    have h1 := (le_div_iff₀ hp).mp (Int.floor_le (t / ‖γ (φ k)‖))
    have h2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / ‖γ (φ k)‖))
    rw [add_mul, one_mul] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (hfl.smul hlim).congr (fun k => ?_)
  rw [Function.comp_apply]
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos (φ k)).ne', mul_one, Int.cast_smul_eq_zsmul]

theorem main_module_assembly : prime_coprime_property := by
  intro ι _ _ U L N hN hL
  classical
  obtain ⟨C, complement_exists_2⟩ := Submodule.exists_isCompl U
  set π : (ι → ℝ) →ₗ[ℝ] C := Submodule.projectionOnto C U complement_exists_2.symm with hπ
  set g : (ι → ℤ) →ₗ[ℤ] C := (π.restrictScalars ℤ).comp (int_to_real_linear_map ι) with g_def
  have hg : ∀ a, g a = π (evaluate_over_D a) := fun a => rfl
  have existence_of_differentiable_determinant_function : ∀ a, g a = 0 ↔ evaluate_over_D a ∈ U := fun a => by
    rw [hg, hπ, Submodule.projectionOnto_apply_eq_zero_iff]
  have key : ∀ a, ((g a : C) : ι → ℝ) = -(Submodule.projectionOnto U C complement_exists_2 (evaluate_over_D a) : ι → ℝ) + evaluate_over_D a := by
    intro a
    rw [hg, eq_neg_add_iff_add_eq]
    have h := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id complement_exists_2) (evaluate_over_D a)
    simpa [hπ] using h
  by_cases hd : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ LinearMap.range g, x ≠ 0 → r ≤ ‖x‖
  · left
    obtain ⟨r, hr, h_remainder_5⟩ := hd
    have h_deformation : Submodule.span ℝ ((LinearMap.range g : Submodule ℤ C) : Set C) = ⊤ := by
      have h_set_eq_singleton : ((LinearMap.range g : Submodule ℤ C) : Set C) = π '' Set.range evaluate_over_D := by
        ext x
        simp only [LinearMap.coe_range, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨evaluate_over_D a, ⟨a, rfl⟩, (hg a).symm⟩
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, hg a⟩
      rw [h_set_eq_singleton, ← Submodule.map_span, int_to_real_span_is_top, Submodule.map_top, hπ,
        Submodule.range_projectionOnto]
    have : DiscreteTopology (LinearMap.range g) :=
      DiscreteTopology.of_forall_le_norm hr fun x hx =>
        h_remainder_5 x x.2 (by simpa using hx)
    have : IsZLattice ℝ (LinearMap.range g) := ⟨h_deformation⟩
    have hrank : finrank ℤ (LinearMap.range g) = finrank ℝ C := ZLattice.rank ℝ _
    have h_ideal_membership_5 : finrank ℤ (LinearMap.range g) + finrank ℤ (LinearMap.ker g) = Fintype.card ι := by
      rw [← g.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank,
        Module.finrank_fintype_fun_eq_card]
    have hdim : finrank ℝ U + finrank ℝ C = Fintype.card ι := by
      rw [Submodule.finrank_add_eq_of_isCompl complement_exists_2, Module.finrank_fintype_fun_eq_card]
    have h_ker_finrank_eq : finrank ℤ (LinearMap.ker g) = finrank ℝ U := by omega
    set s : Set (ι → ℝ) := {x | x ∈ U ∧ ∃ a, x = evaluate_over_D a} with hs
    have h_s_eq_image : s = int_to_real_linear_map ι '' (LinearMap.ker g : Set (ι → ℤ)) := by
      ext x
      simp only [hs, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, existence_of_differentiable_determinant_function]
      constructor
      · rintro ⟨hx, a, rfl⟩; exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a, rfl⟩
    have span_eq_ker_map : Submodule.span ℤ s = (LinearMap.ker g).map (int_to_real_linear_map ι) := by
      rw [h_s_eq_image, ← Submodule.map_span, Submodule.span_eq]
    have hdisc : DiscreteTopology (Submodule.span ℤ s) := by
      refine DiscreteTopology.of_forall_le_norm one_pos fun x hx => ?_
      have hx' : (x : ι → ℝ) ∈ (LinearMap.ker g).map (int_to_real_linear_map ι) := span_eq_ker_map ▸ x.2
      obtain ⟨a, -, ha⟩ := hx'
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hx
        ext1
        simpa using ha.symm
      calc (1 : ℝ) ≤ ‖evaluate_over_D a‖ := nonzero_int_vec_norm_ge_one a ha0
        _ = ‖x‖ := by rw [show evaluate_over_D a = (x : ι → ℝ) from ha]; rfl
    have finrank_eq_3 := Real.finrank_eq_int_finrank_of_discrete hdisc
    have hint : Set.finrank ℤ s = finrank ℝ U := by
      rw [Set.finrank, span_eq_ker_map, ← h_ker_finrank_eq]
      exact ((LinearMap.ker g).equivMapOfInjective _ (int_to_real_injective ι)).finrank_eq.symm
    have hle : Submodule.span ℝ s ≤ U := Submodule.span_le.mpr fun x hx => hx.1
    have heq : Submodule.span ℝ s = U :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [← Set.finrank, finrank_eq_3, hint])
    exact heq.ge
  · right
    push Not at hd
    have : ProperSpace C := FiniteDimensional.proper_real C
    obtain ⟨w, hw1, hw⟩ := dense_subgroup_direction_existence (LinearMap.range g).toAddSubgroup hd
    refine ⟨(w : ι → ℝ), ?_, fun t => ?_⟩
    · intro h_intro_80
      have hmem : (w : ι → ℝ) ∈ U ⊓ C := ⟨h_intro_80, w.2⟩
      rw [complement_exists_2.inf_eq_bot, Submodule.mem_bot] at hmem
      have : w = 0 := Subtype.ext hmem
      simp [this] at hw1
    · obtain ⟨x, h_witness_78, hx⟩ := hw (t / N)
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hlim : Tendsto (fun k => ((N • x k : C) : ι → ℝ)) atTop (𝓝 (t • (w : ι → ℝ))) := by
        have h1 := (continuous_subtype_val.tendsto _).comp (hx.const_smul (N : ℝ))
        convert h1 using 1
        · funext k
          simp [Nat.cast_smul_eq_nsmul]
        · simp [smul_smul, mul_div_cancel₀ t hN']
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      obtain ⟨a, ha⟩ := h_witness_78 k
      refine ⟨_, neg_mem (Submodule.projectionOnto U C complement_exists_2 (evaluate_over_D (N • a))).2, N • a, hL a, ?_⟩
      rw [← key, ← ha, map_nsmul]

end bilinear_form_shift_operator
