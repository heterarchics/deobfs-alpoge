module
public import Proofs.valuation_ring_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension

open Polynomial IsLocalRing

public theorem perfect_field_local_artinian_formally_smooth_is_field : perfect_field_local_artinian_is_field := by
  intro k C _ _ _ _ _ _ h_sign_zmod2 formally_smooth_6
  classical
  haveI : Algebra.EssFiniteType k C := h_sign_zmod2
  obtain ⟨n, hn⟩ : IsNilpotent (maximalIdeal C) := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := C)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  have h_is_nilpotent : IsNilpotent (maximalIdeal C) := ⟨n, hn⟩
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  by_contra hbot
  have hsq : maximalIdeal C ^ 2 ≠ maximalIdeal C := by
    intro h2
    apply hbot
    have hk : ∀ j : ℕ, maximalIdeal C ^ (j + 1) = maximalIdeal C := by
      intro j
      induction j with
      | zero => exact pow_one _
      | succ j ih => rw [pow_succ, ih, ← sq, h2]
    rw [← hk n, pow_succ, hn, Ideal.zero_eq_bot, Ideal.bot_mul]
  obtain ⟨x, hxm, hx2⟩ :=
    SetLike.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) hsq)
  haveI : Algebra.EssFiniteType k (ResidueField C) :=
    inferInstanceAs (Algebra.EssFiniteType k (C ⧸ maximalIdeal C))
  let σ : ResidueField C →ₐ[k] C :=
    Algebra.FormallySmooth.lift (maximalIdeal C) h_is_nilpotent (AlgHom.id k (ResidueField C))
  have hσ : ∀ a, residue C (σ a) = a := fun a =>
    Algebra.FormallySmooth.mk_lift (maximalIdeal C) h_is_nilpotent (AlgHom.id k (ResidueField C)) a
  have hmem : ∀ c : C, c - σ (residue C c) ∈ maximalIdeal C := fun c => by
    rw [← residue_eq_zero_iff, map_sub, hσ, sub_self]
  have h_cotangent_ne_zero : (maximalIdeal C).toCotangent ⟨x, hxm⟩ ≠ 0 := by
    rw [Ne, Ideal.toCotangent_eq_zero]
    exact hx2
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ResidueField C) (CotangentSpace C),
      f ((maximalIdeal C).toCotangent ⟨x, hxm⟩) ≠ 0 := by
    by_contra h
    push_neg at h
    exact h_cotangent_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ResidueField C) _).mp h)
  let lam : CotangentSpace C →ₗ[ResidueField C] ResidueField C :=
    (f ((maximalIdeal C).toCotangent ⟨x, hxm⟩))⁻¹ • f
  have is_homogeneous_5 : lam ((maximalIdeal C).toCotangent ⟨x, hxm⟩) = 1 := by
    simp only [lam, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  let cot : C → CotangentSpace C := fun c =>
    (maximalIdeal C).toCotangent ⟨c - σ (residue C c), hmem c⟩
  let δ : C → ResidueField C := fun c => lam (cot c)
  have h_zero_4 : ∀ (u : C) (hu : u ∈ maximalIdeal C), u = 0 →
      (maximalIdeal C).toCotangent ⟨u, hu⟩ = 0 := by
    rintro u hu rfl
    exact map_zero _
  have hδ1 : δ 1 = 0 := by
    simp only [δ, cot]
    rw [h_zero_4 _ _ (by rw [map_one, map_one, sub_self]), map_zero]
  have h_delta_nonneg_2 : δ 0 = 0 := by
    simp only [δ, cot]
    rw [h_zero_4 _ _ (by rw [map_zero, map_zero, sub_self]), map_zero]
  have h_delta_alg_map_zero : ∀ a : k, δ (algebraMap k C a) = 0 := fun a => by
    simp only [δ, cot]
    rw [h_zero_4 _ _ (by rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      AlgHom.commutes, sub_self]), map_zero]
  have h_delta_orthogonality : δ x = 1 := by
    have hx0 : residue C x = 0 := (residue_eq_zero_iff x).mpr hxm
    simp only [δ, cot]
    rw [← is_homogeneous_5]
    congr 2
    ext
    simp [hx0]
  have delta_additive : ∀ c c', δ (c + c') = δ c + δ c' := fun c c' => by
    simp only [δ, cot]
    rw [← map_add, ← map_add]
    congr 2
    ext
    simp only [map_add, Submodule.coe_add]
    ring
  have h_cot_mul : ∀ c c', cot (c * c') = residue C c • cot c' + residue C c' • cot c := fun c c' => by
    have hs : ∀ (a : C) (v : CotangentSpace C), residue C a • v = a • v := fun a v => by
      rw [← ResidueField.algebraMap_eq, algebraMap_smul]
    simp only [cot]
    rw [hs, hs, ← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
    have key : (c * c' - σ (residue C (c * c'))) -
        (c * (c' - σ (residue C c')) + c' * (c - σ (residue C c))) =
        -((c - σ (residue C c)) * (c' - σ (residue C c'))) := by
      rw [map_mul, map_mul]
      ring
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
    rw [key, sq]
    exact neg_mem (Ideal.mul_mem_mul (hmem c) (hmem c'))
  have h_delta_multiplicative : ∀ c c', δ (c * c') = residue C c * δ c' + residue C c' * δ c :=
    fun c c' => by simp only [δ, h_cot_mul, map_add, map_smul, smul_eq_mul]
  let B := (ResidueField C)[X] ⧸ Ideal.span {(X : (ResidueField C)[X]) ^ (n + 1)}
  let I : Ideal B := Ideal.span {Ideal.Quotient.mk _ ((X : (ResidueField C)[X]) ^ 2)}
  have h_nilpotent_2 : IsNilpotent I := by
    refine ⟨n + 1, ?_⟩
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨X ^ (n + 1), by ring⟩
  let π : (ResidueField C)[X] →+* B ⧸ I := (Ideal.Quotient.mk I).comp (Ideal.Quotient.mk _)
  have he : π X ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let α : ResidueField C →+* B ⧸ I := π.comp Polynomial.C
  let φ : C →ₐ[k] B ⧸ I :=
    { toFun := fun c => α (residue C c) + α (δ c) * π X
      map_one' := by simp only [map_one, hδ1, map_zero, zero_mul, add_zero]
      map_mul' := fun c c' => by
        simp only [h_delta_multiplicative, map_mul, map_add]
        linear_combination (-(α (δ c) * α (δ c'))) * he
      map_zero' := by simp only [map_zero, h_delta_nonneg_2, zero_mul, add_zero]
      map_add' := fun c c' => by
        simp only [map_add, delta_additive]
        ring
      commutes' := fun a => by
        simp only [h_delta_alg_map_zero, map_zero, zero_mul, add_zero]
        rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply k B (B ⧸ I), IsScalarTower.algebraMap_apply k (ResidueField C)[X] B,
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, Polynomial.algebraMap_apply]
        rfl }
  let ψ : C →ₐ[k] B := Algebra.FormallySmooth.lift I h_nilpotent_2 φ
  have hψ : ∀ c, Ideal.Quotient.mk I (ψ c) = φ c := fun c => Algebra.FormallySmooth.mk_lift I h_nilpotent_2 φ c
  have h_phi_eval_eq : φ x = Ideal.Quotient.mk I (Ideal.Quotient.mk _ X) := by
    show α (residue C x) + α (δ x) * π X = _
    rw [(residue_eq_zero_iff x).mpr hxm, h_delta_orthogonality, map_zero, map_one, zero_add, one_mul]
    rfl
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp ((hψ x).trans h_phi_eval_eq))
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective t
  have psi_eq_aeval : ψ x = Ideal.Quotient.mk _ (X + q * X ^ 2) := by
    rw [map_add, map_mul, ht]
    ring
  have hxn : x ^ n = 0 := by
    have h := Ideal.pow_mem_pow hxm n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
    exact h
  have h0 : Ideal.Quotient.mk (Ideal.span {(X : (ResidueField C)[X]) ^ (n + 1)})
      ((X + q * X ^ 2) ^ n) = 0 := by
    rw [map_pow, ← psi_eq_aeval, ← map_pow, hxn, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hfac : (X + q * X ^ 2 : (ResidueField C)[X]) ^ n = X ^ n * (1 + q * X) ^ n := by
    rw [show (X + q * X ^ 2 : (ResidueField C)[X]) = X * (1 + q * X) by ring, mul_pow]
  rw [hfac, pow_succ] at h0
  have h3 := (mul_dvd_mul_iff_left (pow_ne_zero n Polynomial.X_ne_zero)).mp h0
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at h3
  simp at h3

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension
