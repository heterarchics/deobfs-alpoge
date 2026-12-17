import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

variable {K : Type} [Field K]

private theorem coeff_vanish_implies_order_bound {x : K⸨X⸩} {M : ℤ} (h : ∀ m < M, x.coeff m = 0) :
    (M : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun j hj => h j (by exact_mod_cast hj)

private theorem automorphism_preserves_order_jacobian_chart_compatibility_lifting_2 {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : graded_automorphism μ Φ) (y : K⸨X⸩) :
    (Φ y).orderTop = y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  have hc : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    refine mul_ne_zero (Units.ne_zero _) ?_
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.2 hy
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
  exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) (coeff_vanish_implies_order_bound h.1)

private theorem infinite_order_implies_zero {x : K⸨X⸩} (h : ∀ M : ℤ, (M : WithTop ℤ) ≤ x.orderTop) : x = 0 := by
  by_contra hx
  have h' := h (x.order + 1)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h'
  have h'' : x.order + 1 ≤ x.order := by exact_mod_cast h'
  omega

private theorem single_eq_pow_single_one (n : ℤ) : (single n (1 : K) : K⸨X⸩) = single 1 1 ^ n := by
  have hpos : ∀ k : ℕ, (single (k : ℤ) (1 : K) : K⸨X⸩) = single 1 1 ^ k := fun k => by
    rw [HahnSeries.single_pow]
    simp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, hpos]
  · rw [zpow_neg, zpow_natCast, ← hpos]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single]
    simp

private theorem order_k_properties {k : ℕ} {y : K⸨X⸩} (hy : leading_term_at_k k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have hc : y.coeff (-(k : ℤ)) ≠ 0 := by
    rw [hy.1]
    exact one_ne_zero
  have hy0 : y ≠ 0 := fun h => hc (by simp [h])
  have ho : y.order = -(k : ℤ) :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ((HahnSeries.le_order_iff_forall hy0).2 hy.2)
  refine ⟨hy0, ho, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, ho, hy.1]

private theorem order_one_coeff_decomposition {u : K⸨X⸩} {c : K} (h1 : u.order = 1) (h2 : u.leadingCoeff = c) :
    u.coeff 1 = c ∧ ∀ n < 1, u.coeff n = 0 := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h1]; exact hn)⟩
  have h := HahnSeries.leadingCoeff_eq (x := u)
  rw [h1] at h
  rw [← h, h2]

private theorem exists_approximating_sequence_for_embedding {Θ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΘ : graded_automorphism (1 : Kˣ) Θ) (z : K⸨X⸩) (M : ℤ) :
    ∃ (s : Finset ℤ) (c : ℤ → K), (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • Θ (single 1 1) ^ n).orderTop := by
  obtain ⟨y, rfl⟩ : ∃ y, z = Θ y := ⟨Θ.symm z, by simp⟩
  refine ⟨Finset.Ico y.order M, fun n => y.coeff n, ?_⟩
  have e : Θ y - ∑ n ∈ Finset.Ico y.order M, y.coeff n • Θ (single 1 1) ^ n =
      Θ (y - ∑ n ∈ Finset.Ico y.order M, single n (y.coeff n)) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_zpow₀, ← single_eq_pow_single_one, ← alg_equiv_smul]
    congr 1
    ext m
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [e]
  refine coeff_vanish_implies_order_bound (hΘ M _ fun m hm => ?_).1
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hmem : m ∈ Finset.Ico y.order M
  · rw [Finset.sum_eq_single_of_mem m hmem]
    · simp
    · intro n _ hn
      simp only [ite_eq_right_iff]
      exact fun h => absurd h.symm hn
  · rw [Finset.sum_eq_zero, sub_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at hmem
      by_contra hle
      exact absurd (hmem (not_lt.1 hle)) (not_le.2 hm)
    · intro n hn
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hn) hmem

private theorem factor_power_series_sum_identity (x y q : K⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) (s : Finset ℤ) (c : ℤ → K) (E E' : ℕ)
    (hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E) :
    x ^ E' * y ^ E * q - ∑ n ∈ s, c n • (x ^ (n + E').toNat * y ^ ((E : ℤ) - n).toNat) =
      x ^ E' * y ^ E * (q - ∑ n ∈ s, c n • (x * y⁻¹) ^ n) := by
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := hs n hn
  have e1 : x ^ (n + E').toNat = x ^ (n + E') := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have e2 : y ^ ((E : ℤ) - n).toNat = y ^ ((E : ℤ) - n) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, e1, e2, zpow_add₀ hx, zpow_sub₀ hy, mul_zpow, inv_zpow,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

private theorem automorphism_uniqueness_from_order_preservation (A : Subalgebra K K⸨X⸩) (ψ₁ ψ₂ : A →ₐ[K] K⸨X⸩)
    (h₁ : ∀ z, (ψ₁ z).orderTop = (z : K⸨X⸩).orderTop) (h₂ : ∀ z, (ψ₂ z).orderTop = (z : K⸨X⸩).orderTop)
    (a b : A) (ha : (a : K⸨X⸩) ≠ 0) (hb : (b : K⸨X⸩) ≠ 0) (hab : ψ₁ a * ψ₂ b = ψ₂ a * ψ₁ b)
    (h_poly_exists : ∀ (z : K⸨X⸩) (M : ℤ), ∃ (s : Finset ℤ) (c : ℤ → K),
      (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop) :
    ψ₁ = ψ₂ := by
  have kernel_nonzero : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ z : A, (z : K⸨X⸩) ≠ 0 → ψ z ≠ 0 := fun ψ hψ z hz h0 => by
    have h := hψ z
    rw [h0, HahnSeries.orderTop_zero] at h
    exact hz (HahnSeries.orderTop_eq_top.1 h.symm)
  have key : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ (z : A) (s : Finset ℤ) (c : ℤ → K) (M : ℤ),
      (M : WithTop ℤ) ≤ ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop →
      (M : WithTop ℤ) ≤ (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n).orderTop := by
    intro ψ hψ z s c M hM
    set E : ℕ := s.sup fun n => n.toNat
    set E' : ℕ := s.sup fun n => (-n).toNat
    have hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E := fun n hn => by
      have h1 : (-n).toNat ≤ E' := Finset.le_sup (f := fun n : ℤ => (-n).toNat) hn
      have h2 : n.toNat ≤ E := Finset.le_sup (f := fun n : ℤ => n.toNat) hn
      omega
    set w : A := a ^ E' * b ^ E * z - ∑ n ∈ s, c n • (a ^ (n + E').toNat * b ^ ((E : ℤ) - n).toNat) with h_w_def_2
    have analytic_at_zero := kernel_nonzero ψ hψ a ha
    have h_sum_bound_3 := kernel_nonzero ψ hψ b hb
    have e1 : (w : K⸨X⸩) = (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E *
        ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n) := by
      rw [← factor_power_series_sum_identity _ _ _ ha hb s c E E' hs, h_w_def_2]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow]
      rw [Algebra.smul_def, smul_eq_algebraMap_mul]
    have e2 : ψ w = ψ a ^ E' * ψ b ^ E * (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n) := by
      rw [← factor_power_series_sum_identity _ _ _ analytic_at_zero h_sum_bound_3 s c E E' hs, h_w_def_2]
      simp only [map_sub, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, map_pow, map_pow, smul_eq_algebraMap_mul]
    set r := (z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n
    set r' := ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n
    by_cases hr' : r' = 0
    · rw [hr', HahnSeries.orderTop_zero]
      exact le_top
    have hD : (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have hD' : ψ a ^ E' * ψ b ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ analytic_at_zero) (pow_ne_zero _ h_sum_bound_3)
    have hw' : ψ w ≠ 0 := by
      rw [e2]
      exact mul_ne_zero hD' hr'
    have hw0 : (w : K⸨X⸩) ≠ 0 := by
      intro h
      apply hw'
      have w_eq_zero : w = 0 := Subtype.ext h
      rw [w_eq_zero, map_zero]
    have hr : r ≠ 0 := by
      intro h
      apply hw0
      rw [e1, h, mul_zero]
    have hwo : (ψ w).order = (w : K⸨X⸩).order := by
      have h := hψ w
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw', ← HahnSeries.order_eq_orderTop_of_ne_zero hw0] at h
      exact_mod_cast h
    have d_def_x : (ψ a ^ E' * ψ b ^ E).order = ((a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E).order := by
      have h := hψ (a ^ E' * b ^ E)
      simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hD', ← HahnSeries.order_eq_orderTop_of_ne_zero hD] at h
      exact_mod_cast h
    rw [e2, e1, HahnSeries.order_mul hD' hr', HahnSeries.order_mul hD hr, d_def_x] at hwo
    have hro : r'.order = r.order := by omega
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr'] 
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr] at hM
    rw [hro]
    exact hM
  refine AlgHom.ext fun z => ?_
  have term_irujzr := kernel_nonzero ψ₁ h₁ b hb
  have h_kernel_nonzero_7 := kernel_nonzero ψ₂ h₂ b hb
  have hτ : ψ₁ a * (ψ₁ b)⁻¹ = ψ₂ a * (ψ₂ b)⁻¹ := by
    field_simp
    linear_combination hab
  apply sub_eq_zero.1
  apply infinite_order_implies_zero
  intro M
  obtain ⟨s, c, hM⟩ := h_poly_exists z M
  have ceiling_quotient_formula := key ψ₁ h₁ z s c M hM
  have degree_formula_local_embedding_approximation := key ψ₂ h₂ z s c M hM
  rw [hτ] at ceiling_quotient_formula
  have h := (HahnSeries.addVal ℤ K).map_sub (ψ₁ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
    (ψ₂ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
  simp only [HahnSeries.addVal_apply, sub_sub_sub_cancel_right] at h
  exact le_trans (le_min ceiling_quotient_formula degree_formula_local_embedding_approximation) h

private theorem mem_sym2_map_iff {A : Subalgebra K K⸨X⸩} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} {x : K⸨X⸩} :
    x ∈ A.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm x ∈ A := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

private theorem scaling_condition_inverse (hS : main_structure_prop) {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : graded_automorphism μ Φ) :
    graded_automorphism μ⁻¹ Φ.symm :=
  (((hS.jacobian_groupoid_props K).2 μ).2 Φ hΦ).1

private theorem scaling_condition_composition (hS : main_structure_prop) {μ ν : Kˣ} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : graded_automorphism μ Φ)
    (hΨ : graded_automorphism ν Ψ) : graded_automorphism (μ * ν) (Φ.trans Ψ) :=
  (((hS.jacobian_groupoid_props K).2 μ).2 Φ hΦ).2.1 ν Ψ hΨ

private theorem existence_of_transformed_curve_under_scaling (hS : main_structure_prop) {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {μ : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : graded_automorphism μ Φ) : ∃ C' : step_function_structure_matrix_step_filtration_foundations K g, C'.good_hypotheses ∧ C'.global_zeta_properties ∧ C.matroid_isomorphism C' μ Φ := by
  obtain ⟨hneg, hr_intro, -⟩ := (hS.h_order_valuation K g C.ring).2 C hC rfl
  have add_order_eq_n : ∀ f : K⸨X⸩, (Φ f).order = f.order := fun f => by
    by_cases hf : f = 0
    · simp [hf]
    · have h := automorphism_preserves_order_jacobian_chart_compatibility_lifting_2 hΦ f
      have hf' : Φ f ≠ 0 := by simpa using hf
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf', ← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h
      exact_mod_cast h
  have hmem : ∀ y, y ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm y ∈ C.ring := fun y => mem_sym2_map_iff
  have h1 : ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≤ 0 := by
    intro f hf
    have h := hneg _ ((hmem f).1 hf)
    rwa [← add_order_eq_n, AlgEquiv.apply_symm_apply] at h
  have h2 : {k : ℕ | ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≠ -k}.encard = g := by
    convert hr_intro using 2
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have h' := h (Φ f) ((hmem _).2 (by simpa using hf))
      rwa [add_order_eq_n] at h'
    · intro h f hf
      have h' := h _ ((hmem f).1 hf)
      rwa [← add_order_eq_n, AlgEquiv.apply_symm_apply] at h'
  obtain ⟨C', frame_derivative_formula, he, hr⟩ := (hS.h_order_valuation K g (C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩))).1 h1 h2
  exact ⟨C', frame_derivative_formula, he, hΦ, hr.symm⟩

private theorem uniqueness_of_transformed_curve (hS : main_structure_prop) (hN : rigidity_property) {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {μ : Kˣ}
    (hg : 0 < g) (h_j_bound_5 : (small g : K) ≠ 0) {C' : step_function_structure_matrix_step_filtration_foundations K g} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩}
    (hΦ : C.matroid_isomorphism C' μ Φ) (hΨ : C.matroid_isomorphism C' μ Ψ) : Φ = Ψ := by
  have hu : IsUnit (small g : K) := h_j_bound_5.isUnit
  obtain ⟨D, h_etale_chart_2, h_sigma_eval_sub, -, hD⟩ := existence_of_transformed_curve_under_scaling hS hC (hS.jacobian_groupoid_props K).1
  obtain ⟨-, ⟨b, D', ⟨⟨-, h_scaling_3, -, Θ, hΘ, -⟩, h_eval_compat_2, -⟩, decomposition_result⟩, -⟩ := hN K g D hg hu h_etale_chart_2 h_sigma_eval_sub
  have ring_mem_iff : ∀ x, x ∈ D'.ring ↔ Θ.symm x ∈ C.ring := fun x => by
    rw [← hΘ.2, mem_sym2_map_iff, ← hD, mem_sym2_map_iff]
    rfl
  have h_ring_equiv_2 : ∀ y, Φ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΦ.2, mem_sym2_map_iff, AlgEquiv.symm_apply_apply]
  have h_ring_equiv : ∀ y, Ψ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΨ.2, mem_sym2_map_iff, AlgEquiv.symm_apply_apply]
  set χ := Θ.symm.trans ((Φ.trans Ψ.symm).trans Θ) with w_def_x
  have hχ : graded_automorphism 1 χ := by
    have h := scaling_condition_composition hS (scaling_condition_inverse hS hΘ.1)
      (scaling_condition_composition hS (scaling_condition_composition hS hΦ.1 (scaling_condition_inverse hS hΨ.1)) hΘ.1)
    simpa using h
  have h_last_cond_3 : D'.ring.map (χ : K⸨X⸩ →ₐ[K] K⸨X⸩) = D'.ring := by
    ext x
    rw [mem_sym2_map_iff, ring_mem_iff, ring_mem_iff]
    have h := h_ring_equiv_2 (Φ.symm (Ψ (Θ.symm x)))
    rw [AlgEquiv.apply_symm_apply, h_ring_equiv] at h
    simpa [w_def_x] using h.symm
  obtain ⟨-, h_cont_diff_3⟩ := (hN K g D' hg hu h_scaling_3 decomposition_result).2.2 D' χ h_eval_compat_2 h_scaling_3 h_eval_compat_2 rfl ⟨hχ, h_last_cond_3⟩
  refine AlgEquiv.ext fun y => ?_
  have h := DFunLike.congr_fun h_cont_diff_3 (Θ y)
  simp only [w_def_x, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.coe_refl, id_eq] at h
  have h' := Θ.injective h
  rw [AlgEquiv.symm_apply_eq] at h'
  exact h'

private theorem extension_of_order_leading_coeff_map (hS : main_structure_prop) {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {μ : Kˣ}
    (ι : C.ring →ₐ[K] K⸨X⸩)
    (hι : ∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) :
    ∃ Φ, graded_automorphism μ Φ ∧ ∀ f, ι f = Φ f.1 := by
  have h_nat_degree_bound_3 := (hS.ring_span_char K g C hC).2.1
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  set a : C.ring := ⟨C.f (2 * g), hmem _⟩ with ha
  set b : C.ring := ⟨C.f (2 * g + 1), hmem _⟩ with hb
  obtain ⟨ha0, hao, implies_hecke_eigenvec_and_sl2_triple_3⟩ := order_k_properties (h_nat_degree_bound_3 (2 * g) le_rfl)
  obtain ⟨corollary_Q, hbo, hbl⟩ := order_k_properties (h_nat_degree_bound_3 (2 * g + 1) (by omega))
  have h_map_ne_zero_2 : ∀ f : C.ring, f.1 ≠ 0 → ι f ≠ 0 := fun f hf h0 => by
    have h := (hι f).2
    rw [h0, HahnSeries.leadingCoeff_zero] at h
    exact mul_ne_zero (zpow_ne_zero _ μ.ne_zero) (HahnSeries.leadingCoeff_ne_zero.2 hf) h.symm
  have order_top_eq : ∀ f : C.ring, (ι f).orderTop = f.1.orderTop := fun f => by
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      simp [this]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← HahnSeries.order_eq_orderTop_of_ne_zero (h_map_ne_zero_2 f hf),
        (hι f).1]
  have h_partition := h_map_ne_zero_2 a ha0
  have residue_map_compat := h_map_ne_zero_2 b corollary_Q
  set t := (a : K⸨X⸩) * (b : K⸨X⸩)⁻¹ with ht
  set t' := ι a * (ι b)⁻¹ with ht'
  have height_of_finite_family_nonneg : t ≠ 0 := mul_ne_zero ha0 (inv_ne_zero corollary_Q)
  have h_t_prime_ne_zero : t' ≠ 0 := mul_ne_zero h_partition (inv_ne_zero residue_map_compat)
  have product_valuation_bound_relation_valuation_construction : t * b = a := inv_mul_cancel_right₀ corollary_Q _
  have inv_mul_cancel_3 : t' * ι b = ι a := inv_mul_cancel_right₀ residue_map_compat _
  have hto : t.order = 1 := by
    have h := HahnSeries.order_mul height_of_finite_family_nonneg corollary_Q
    rw [product_valuation_bound_relation_valuation_construction, hao, hbo] at h
    push_cast at h
    omega
  have main_result_with_hypotheses_padic_matrix_lie_algebra : t.leadingCoeff = 1 := by
    have h := HahnSeries.leadingCoeff_mul t (b : K⸨X⸩)
    rw [product_valuation_bound_relation_valuation_construction, implies_hecke_eigenvec_and_sl2_triple_3, hbl, mul_one] at h
    exact h.symm
  have h_t_prime_order_one : t'.order = 1 := by
    have h := HahnSeries.order_mul h_t_prime_ne_zero residue_map_compat
    rw [inv_mul_cancel_3, (hι a).1, (hι b).1, hao, hbo] at h
    push_cast at h
    omega
  have leading_coeff_eq_3 : t'.leadingCoeff = μ := by
    have h := HahnSeries.leadingCoeff_mul t' (ι b)
    rw [inv_mul_cancel_3, (hι a).2, (hι b).2, hao, hbo, implies_hecke_eigenvec_and_sl2_triple_3, hbl, mul_one, mul_one] at h
    have hμ : (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ μ.ne_zero
    have e : (μ : K) ^ (-((2 * g : ℕ) : ℤ)) = (μ : K) * (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ μ.ne_zero]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact (mul_right_cancel₀ hμ h).symm
  obtain ⟨height_eq_one_when_in_ring, height_of_pair_u_one⟩ := order_one_coeff_decomposition hto main_result_with_hypotheses_padic_matrix_lie_algebra
  obtain ⟨h_t_exists_4, h_decomp_14⟩ := order_one_coeff_decomposition h_t_prime_order_one leading_coeff_eq_3
  obtain ⟨Θ, hΘ, h_theta_6⟩ := (hS.unique_aut_unit_jacobian K 1 t (by simpa using height_eq_one_when_in_ring) height_of_pair_u_one).exists
  obtain ⟨Ψ, hΨ, h_exists_psi⟩ := (hS.unique_aut_unit_jacobian K μ t' h_t_exists_4 h_decomp_14).exists
  have hΦ : graded_automorphism μ (Θ.symm.trans Ψ) := by
    simpa using scaling_condition_composition hS (scaling_condition_inverse hS hΘ) hΨ
  refine ⟨Θ.symm.trans Ψ, hΦ, ?_⟩
  have h_trace_lt_n : (Θ.symm.trans Ψ) t = t' := by
    rw [AlgEquiv.trans_apply, ← h_theta_6, AlgEquiv.symm_apply_apply, h_exists_psi]
  have chosen_prop : (Θ.symm.trans Ψ) (b : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 corollary_Q
  have hab : ι a * (Θ.symm.trans Ψ) b = (Θ.symm.trans Ψ) a * ι b := by
    rw [ht, map_mul, map_inv₀, ht'] at h_trace_lt_n
    field_simp at h_trace_lt_n
    linear_combination -h_trace_lt_n
  have h := automorphism_uniqueness_from_order_preservation C.ring ι (((Θ.symm.trans Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) : K⸨X⸩ →ₐ[K] K⸨X⸩).comp C.ring.val)
    order_top_eq (fun z => by simpa using automorphism_preserves_order_jacobian_chart_compatibility_lifting_2 hΦ z) a b ha0 corollary_Q (by simpa using hab)
    (fun z M => by simpa [h_theta_6] using exists_approximating_sequence_for_embedding hΘ z M)
  intro f
  simpa using DFunLike.congr_fun h f

theorem cond_a_f_g_jacobian_chart_compatibility_lifting_2 : cond_a_f_g_jacobian_chart_compatibility_lifting_3 := by
  intro hS hN K _ g C μ hC
  exact ⟨fun C' Φ Ψ hg hs hΦ hΨ => uniqueness_of_transformed_curve hS hN hC hg hs hΦ hΨ,
    fun Φ hΦ => existence_of_transformed_curve_under_scaling hS hC hΦ, fun ι hι => extension_of_order_leading_coeff_map hS hC ι hι⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
