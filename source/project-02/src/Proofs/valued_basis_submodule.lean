module
public import Mathlib

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open Module

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem spanning_set_has_v_valued_basis {V ι : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Finite ι] (w : ι → V) (hw : Submodule.span F (Set.range w) = ⊤)
    (n : ℕ) (hn : finrank F V = n) :
    ∃ J : Fin n → ι, LinearIndependent F (w ∘ J) ∧
      ∀ i, ∃ c : Fin n → F, (∀ a, v (c a) ≤ 1) ∧ w i = ∑ a, c a • w (J a) := by
  subst hn
  classical
  obtain ⟨κ, a, ha, lin_indep_prop, linear_indep_witness⟩ := exists_linearIndependent' F w
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let basis_def : Basis κ F V := Basis.mk linear_indep_witness (by rw [lin_indep_prop, hw])
  let eqv : Fin (finrank F V) ≃ κ := (Fintype.equivFinOfCardEq (finrank_eq_card_basis basis_def).symm).symm
  have h_linear_independent_4 : LinearIndependent F (w ∘ (a ∘ eqv)) := linear_indep_witness.comp eqv eqv.injective
  let index_three : Basis (Fin (finrank F V)) F V :=
    Basis.mk h_linear_independent_4 (h_linear_independent_4.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have corollary_Q : ⇑index_three = w ∘ (a ∘ eqv) := Basis.coe_mk _ _
  have : Nonempty (Fin (finrank F V) → ι) := ⟨a ∘ eqv⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Finite.exists_max fun K : Fin (finrank F V) → ι => v (index_three.det (w ∘ K))
  have h1 : index_three.det (w ∘ (a ∘ eqv)) = 1 := by rw [← corollary_Q]; exact index_three.det_self
  have kernel_nonzero : index_three.det (w ∘ J) ≠ 0 := by
    intro h
    have := left_kernel_of_one_minus_eps (a ∘ eqv)
    simp [h1, h] at this
  obtain ⟨h_det, det_nonzero_witness⟩ := (Module.Basis.is_basis_iff_det index_three).2 (isUnit_iff_ne_zero.2 kernel_nonzero)
  refine ⟨J, h_det, fun i => ⟨fun k => (Basis.mk h_det det_nonzero_witness.ge).coord k (w i), fun k => ?_, ?_⟩⟩
  · have hk := LinearMap.congr_fun (index_three.det_smul_mk_coord_eq_det_update h_det det_nonzero_witness.ge k) (w i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply] at hk
    have hc : (Basis.mk h_det det_nonzero_witness.ge).coord k (w i) =
        index_three.det (w ∘ Function.update J k i) * (index_three.det (w ∘ J))⁻¹ := by
      rw [Function.comp_update, eq_mul_inv_iff_mul_eq₀ kernel_nonzero, mul_comm]
      exact hk
    have frame_derivative_formula : v (index_three.det (w ∘ J)) ≠ 0 := (Valuation.ne_zero_iff v).2 kernel_nonzero
    dsimp only
    rw [hc, map_mul, map_inv₀]
    calc v (index_three.det (w ∘ Function.update J k i)) * (v (index_three.det (w ∘ J)))⁻¹
        ≤ v (index_three.det (w ∘ J)) * (v (index_three.det (w ∘ J)))⁻¹ := by
          gcongr
          exact left_kernel_of_one_minus_eps _
      _ = 1 := mul_inv_cancel₀ frame_derivative_formula
  · conv_lhs => rw [← (Basis.mk h_det det_nonzero_witness.ge).sum_repr (w i)]
    simp [Basis.coord_apply]

theorem spanning_set_v_valued_independent_subset {E ι : Type} [AddCommGroup E] [Module F E] [Finite ι] (m : ι → E) :
    ∃ J : Fin (finrank F (Submodule.span F (Set.range m))) → ι, LinearIndependent F (m ∘ J) ∧
      ∀ i, ∃ c : Fin (finrank F (Submodule.span F (Set.range m))) → F,
        (∀ a, v (c a) ≤ 1) ∧ m i = ∑ a, c a • m (J a) := by
  set U := Submodule.span F (Set.range m)
  have : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range m)
  let m' : ι → U := fun i => ⟨m i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hm' : Submodule.span F (Set.range m') = ⊤ := by
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  obtain ⟨J, hli, hc⟩ := spanning_set_has_v_valued_basis v m' hm' _ rfl
  refine ⟨J, hli.map' U.subtype (Submodule.ker_subtype U), fun i => ?_⟩
  obtain ⟨c, hc1, norm_inv_two_complex_le_one⟩ := hc i
  refine ⟨c, hc1, ?_⟩
  have := congrArg Subtype.val norm_inv_two_complex_le_one
  simpa [m'] using this

theorem v_valued_linear_combination_rewrite {E ι : Type} [AddCommGroup E] [Module F E] [Fintype ι] (m : ι → E) :
    ∃ J : Fin (finrank F (Submodule.span F (Set.range m))) → ι, LinearIndependent F (m ∘ J) ∧
      ∀ b : ι → F, (∀ i, v (b i) ≤ 1) → ∃ c : Fin (finrank F (Submodule.span F (Set.range m))) → F,
        (∀ a, v (c a) ≤ 1) ∧ ∑ i, b i • m i = ∑ a, c a • m (J a) := by
  obtain ⟨J, hli, hc⟩ := spanning_set_v_valued_independent_subset v m
  choose c hc1 norm_inv_two_complex_le_one using hc
  refine ⟨J, hli, fun b hb => ⟨fun a => ∑ i, b i * c i a, fun a => ?_, ?_⟩⟩
  · refine v.map_sum_le fun i _ => ?_
    rw [map_mul]
    exact mul_le_one' (hb i) (hc1 i a)
  · conv_lhs => enter [2, i]; rw [norm_inv_two_complex_le_one i]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm

open Classical in
theorem submodule_basis_with_unit_valuation {ι : Type} [Finite ι] (E : Submodule F (ι → F)) :
    ∃ (e : Basis (Fin (finrank F E)) F E) (J : Fin (finrank F E) → ι),
      (∀ a b, (e a : ι → F) (J b) = if a = b then 1 else 0) ∧ ∀ a i, v ((e a : ι → F) i) ≤ 1 := by
  let m : ι → Module.Dual F E := fun i => (LinearMap.proj i : (ι → F) →ₗ[F] F).comp E.subtype
  have hm : Submodule.span F (Set.range m) = ⊤ := by
    have co_intertwining : (Submodule.span F (Set.range m)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_dualCoannihilator] at hx
      rw [Submodule.mem_bot]
      ext i
      simpa [m] using hx (m i) (Submodule.subset_span (Set.mem_range_self i))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span F (Set.range m)), co_intertwining,
      Submodule.dualAnnihilator_bot]
  obtain ⟨J, hli, hc⟩ :=
    spanning_set_has_v_valued_basis v m hm _ (Subspace.dual_finrank_eq (K := F) (V := E))
  let f : Basis (Fin (finrank F E)) F (Module.Dual F E) :=
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp [Subspace.dual_finrank_eq])).ge
  let e : Basis (Fin (finrank F E)) F E := f.dualBasis.map (Module.evalEquiv F E).symm
  have key : ∀ a (φ : Module.Dual F E), φ (e a) = f.dualBasis a φ := by
    intro a φ
    have := LinearEquiv.apply_symm_apply (Module.evalEquiv F E) (f.dualBasis a)
    rw [← this]
    simp [e]
  have left_kernel_of_one_minus_eps : ∀ a b, (e a : ι → F) (J b) = if b = a then 1 else 0 := by
    intro a b
    change m (J b) (e a) = _
    rw [key, ← f.dualBasis_apply_self]
    simp [f]
  refine ⟨e, J, fun a b => ?_, fun a i => ?_⟩
  · rw [left_kernel_of_one_minus_eps]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · obtain ⟨c, hc1, norm_inv_two_complex_le_one⟩ := hc i
    have : (e a : ι → F) i = c a := by
      change m i (e a) = _
      rw [norm_inv_two_complex_le_one]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [show ∀ b, m (J b) (e a) = if b = a then 1 else 0 from fun b => left_kernel_of_one_minus_eps a b]
      simp
    rw [this]
    exact hc1 a

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
