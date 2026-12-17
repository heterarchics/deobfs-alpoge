module
public import Proofs.derivation_valuation_tower_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

private theorem valuation_lt_one_iff_gaussian_theta_transformations {K : Type} [Field K]
    (V : ValuationSubring K) (x : K) : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← V.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

private theorem valuation_comap_lt_one_gaussian_theta_transformations {K M : Type} [Field K] [Field M]
    (V : ValuationSubring M) (f : K →+* M) (x : K) :
    (V.comap f).valuation x < 1 ↔ V.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_gaussian_theta_transformations, valuation_lt_one_iff_gaussian_theta_transformations,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private theorem valuation_subring_comap_exists_gaussian_theta_transformations {K M : Type} [Field K] [Field M] (f : K →+* M)
    (W : ValuationSubring K) : ∃ U : ValuationSubring M, U.comap f = W := by
  obtain ⟨U, h, hloc⟩ := (LocalSubring.map f W.toLocalSubring).exists_le_valuationSubring
  refine ⟨U, le_antisymm (fun x hx => ?_) (fun x hx => h ⟨x, hx, rfl⟩)⟩
  rw [ValuationSubring.mem_comap] at hx
  by_contra hxW
  have hx0 : x ≠ 0 := by rintro rfl; exact hxW W.zero_mem
  have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
  let a : (LocalSubring.map f W.toLocalSubring).toSubring := ⟨f x⁻¹, x⁻¹, hinv, rfl⟩
  have hunit : IsUnit (Subring.inclusion h a) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, ?_⟩
    ext
    simp [a, map_inv₀, hx0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit a hunit).exists_right_inv
  obtain ⟨w, hw, hwb⟩ := b.2
  have hab : f x⁻¹ * f w = 1 := by
    have := congrArg Subtype.val hb
    simpa [a, hwb] using this
  rw [← map_mul, map_eq_one_iff f f.injective, inv_mul_eq_one₀ hx0] at hab
  exact hxW (hab ▸ hw)

private theorem galois_valuation_element_existence (F N : Type) [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (U₁ U₂ : ValuationSubring N)
    (hU : U₁.comap (algebraMap F N) = U₂.comap (algebraMap F N))
    (p : Polynomial F) (y : N) (hp : p.Monic) (h_24 : ∀ i, p.coeff i ∈ U₁.comap (algebraMap F N))
    (hpy : Polynomial.aeval y p = 0) (h₁ : U₁.valuation y < 1) (h₂ : U₂.valuation (1 + y) < 1) :
    ∃ z : N, (∀ τ : N ≃ₐ[F] N, U₁.valuation (τ z) ≤ 1) ∧ U₁.valuation (z - 1) < 1 ∧
      (∀ τ : N ≃ₐ[F] N, τ z ≠ z → U₁.valuation (τ z) < 1) ∧ U₂.valuation z < 1 := by
  classical
  set A := U₁.comap (algebraMap F N) with ha_def_2
  let _ : Algebra A N := ((algebraMap F N).comp A.subtype).toAlgebra
  have : Fintype (N ≃ₐ[F] N) := Fintype.ofFinite _
  have hconj : ∀ (σ : N ≃ₐ[F] N) (x : N), IsIntegral A x → IsIntegral A (σ x) := by
    intro σ x hx
    let σA : N →ₐ[A] N :=
      { (σ : N →+* N) with commutes' := fun a => σ.commutes (a : F) }
    exact hx.map σA
  have param_in_u : ∀ U : ValuationSubring N, U.comap (algebraMap F N) = A → ∀ x : N,
      IsIntegral A x → x ∈ U := by
    intro U h_val_bound_9 x hx
    let ψ : A →+* U := ((algebraMap F N).comp A.subtype).codRestrict U (fun a => by
      have h : (a : F) ∈ U.comap (algebraMap F N) := by rw [h_val_bound_9]; exact a.2
      exact h)
    obtain ⟨q, hq, q_pair⟩ := hx
    have hint : IsIntegral U x := ⟨q.map ψ, hq.map ψ, by rw [Polynomial.eval₂_map]; exact q_pair⟩
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact hu ▸ u.2
  have hy : IsIntegral A y := by
    have hl : p ∈ Polynomial.lifts A.subtype :=
      (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, h_24 n⟩, rfl⟩
    obtain ⟨q, hqp, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
    refine ⟨q, hqm, ?_⟩
    have h := hpy
    rw [Polynomial.aeval_def, ← hqp, Polynomial.eval₂_map] at h
    exact h
  let C := integralClosure A N
  let ψ : (N ≃ₐ[F] N) → (U : ValuationSubring N) → U.comap (algebraMap F N) = A → (C →+* U) :=
    fun σ U h_val_bound_9 => ((σ : N →+* N).comp C.val.toRingHom).codRestrict U
      (fun x => param_in_u U h_val_bound_9 _ (hconj σ _ x.2))
  let J : (N ≃ₐ[F] N) → (U : ValuationSubring N) → U.comap (algebraMap F N) = A → Ideal C :=
    fun σ U h_val_bound_9 => (IsLocalRing.maximalIdeal U).comap (ψ σ U h_val_bound_9)
  have h_mem_iff_4 : ∀ σ U h_val_bound_9 (x : C), x ∈ J σ U h_val_bound_9 ↔ U.valuation (σ x) < 1 :=
    fun σ U h_val_bound_9 x => ValuationSubring.valuation_lt_one_iff U (ψ σ U h_val_bound_9 x)
  have hmax : ∀ σ U h_val_bound_9, (J σ U h_val_bound_9).IsMaximal := by
    intro σ U h_val_bound_9
    have : (J σ U h_val_bound_9).IsPrime := Ideal.comap_isPrime _ _
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A C)
      (fun x => Algebra.IsIntegral.isIntegral (R := A) x) _ ?_
    have hc : (J σ U h_val_bound_9).comap (algebraMap A C) = IsLocalRing.maximalIdeal A := by
      ext a
      rw [Ideal.mem_comap, h_mem_iff_4 σ U h_val_bound_9, ValuationSubring.valuation_lt_one_iff]
      have h := valuation_comap_lt_one_gaussian_theta_transformations U (algebraMap F N) (a : F)
      rw [h_val_bound_9] at h
      rw [h]
      have h2 : σ ((algebraMap A C a : C) : N) = algebraMap F N (a : F) := σ.commutes (a : F)
      rw [h2]
    rw [hc]
    exact IsLocalRing.maximalIdeal.isMaximal A
  let D : Subgroup (N ≃ₐ[F] N) :=
    { carrier := {σ | ∀ x : C, U₁.valuation (σ x) < 1 ↔ U₁.valuation (x : N) < 1}
      mul_mem' := fun {σ τ} hσ hτ x => by
        have h := hσ ⟨τ x, hconj τ _ x.2⟩
        simp only [AlgEquiv.mul_apply] at h ⊢
        rw [h, hτ x]
      one_mem' := fun x => by simp
      inv_mem' := fun {σ} hσ x => by
        have h := hσ ⟨σ⁻¹ x, hconj _ _ x.2⟩
        simp only at h ⊢
        rw [← h, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] }
  have shift_deriv_mem : ∀ σ, σ ∈ D ↔ ∀ x : C, U₁.valuation (σ x) < 1 ↔ U₁.valuation (x : N) < 1 :=
    fun σ => Iff.rfl
  let n₁ := J 1 U₁ rfl
  let K : Option (N ≃ₐ[F] N) → Ideal C :=
    fun o => o.elim (J 1 U₂ hU.symm) (fun τ => if τ ∈ D then ⊤ else J τ U₁ rfl)
  have hcop : ∀ o ∈ (Finset.univ : Finset (Option (N ≃ₐ[F] N))), n₁ ⊔ K o = ⊤ := by
    rintro (_ | τ) -
    · refine Ideal.IsMaximal.coprime_of_ne (hmax 1 U₁ rfl) (hmax 1 U₂ hU.symm) ?_
      intro heq
      have hmem : (1 + ⟨y, hy⟩ : C) ∈ J 1 U₂ hU.symm := by
        rw [h_mem_iff_4 1 U₂ hU.symm]; simpa using h₂
      have tau_maps_into_o : (1 + ⟨y, hy⟩ : C) ∈ n₁ := by rw [heq]; exact hmem
      rw [h_mem_iff_4 1 U₁ rfl] at tau_maps_into_o
      simp only [AlgEquiv.one_apply] at tau_maps_into_o
      have h3 := U₁.valuation.map_sub ((1 + ⟨y, hy⟩ : C) : N) y
      have h4 : U₁.valuation (((1 + ⟨y, hy⟩ : C) : N) - y) = 1 := by simp
      rw [h4] at h3
      exact absurd (lt_of_le_of_lt h3 (max_lt tau_maps_into_o h₁)) (lt_irrefl _)
    · by_cases hτ : τ ∈ D
      · simp [K, hτ]
      · simp only [K, Option.elim, hτ, ite_false]
        refine Ideal.IsMaximal.coprime_of_ne (hmax 1 U₁ rfl) (hmax τ U₁ rfl) ?_
        intro heq
        apply hτ
        intro x
        rw [← h_mem_iff_4 τ U₁ rfl x, ← heq, h_mem_iff_4 1 U₁ rfl x, AlgEquiv.one_apply]
  have htop := Ideal.sup_iInf_eq_top hcop
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : C) ∈ _)
  have h_derivative_bound_4 : ∀ o, b ∈ K o := fun o => by
    have h := (Submodule.mem_iInf _).mp hb o
    exact (Submodule.mem_iInf _).mp h (Finset.mem_univ o)
  have hb1 : U₁.valuation ((b : N) - 1) < 1 := by
    have h : b - 1 ∈ n₁ := by
      have : b - 1 = -a := by rw [← hab]; ring
      rw [this]; exact n₁.neg_mem ha
    have h' := (h_mem_iff_4 1 U₁ rfl _).mp h
    simpa using h'
  have hb2 : b ∈ J 1 U₂ hU.symm := h_derivative_bound_4 none
  have h_growth_bound_11 : ∀ τ, τ ∉ D → b ∈ J τ U₁ rfl := fun τ hτ => by
    have h := h_derivative_bound_4 (some τ)
    simpa [K, hτ] using h
  let tau_power_action : (N ≃ₐ[F] N) → C → C := fun σ x => ⟨σ x, hconj σ _ x.2⟩
  let complex_exponential_at_rational : C := ∏ δ : D, tau_power_action δ b
  have hzC : (complex_exponential_at_rational : N) = ∏ δ : D, (δ : N ≃ₐ[F] N) (b : N) := by
    simp only [complex_exponential_at_rational, tau_power_action]
    rw [SubmonoidClass.coe_finsetProd]
  have eval_depth_eq : ∀ I : Ideal C, b ∈ I → complex_exponential_at_rational ∈ I := by
    intro I hI
    have h1 : tau_power_action (1 : D) b = b := Subtype.ext (by simp [tau_power_action])
    simp only [complex_exponential_at_rational]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : D)), h1]
    exact I.mul_mem_left _ hI
  refine ⟨complex_exponential_at_rational, fun τ => ?_, ?_, fun τ h_nonvanish => ?_, ?_⟩
  · exact (U₁.valuation_le_one_iff _).mpr (param_in_u U₁ rfl _ (hconj τ _ complex_exponential_at_rational.2))
  · have h : complex_exponential_at_rational - 1 ∈ n₁ := by
      rw [← Ideal.Quotient.eq]
      simp only [complex_exponential_at_rational, map_prod, map_one]
      refine Finset.prod_eq_one fun δ _ => ?_
      rw [← map_one (Ideal.Quotient.mk n₁), Ideal.Quotient.eq, h_mem_iff_4 1 U₁ rfl, AlgEquiv.one_apply]
      have hδ := (shift_deriv_mem δ).mp δ.2 (b - 1)
      simp only [tau_power_action, Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one] at hδ ⊢
      exact hδ.mpr hb1
    have h' := (h_mem_iff_4 1 U₁ rfl _).mp h
    simpa using h'
  · by_cases hτ : τ ∈ D
    · exfalso
      apply h_nonvanish
      rw [hzC, map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : D)) _ _
        (fun δ => by simp [AlgEquiv.mul_apply])
    · exact (h_mem_iff_4 τ U₁ rfl complex_exponential_at_rational).mp (eval_depth_eq _ (h_growth_bound_11 τ hτ))
  · have h := (h_mem_iff_4 1 U₂ hU.symm complex_exponential_at_rational).mp (eval_depth_eq _ hb2)
    simpa using h

private theorem galois_descent_integral (F N : Type) [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (U₁ : ValuationSubring N)
    (hA : HenselianLocalRing (U₁.comap (algebraMap F N))) (z : N)
    (hz : ∀ τ : N ≃ₐ[F] N, U₁.valuation (τ z) ≤ 1) (coordinate_satisfies_H : U₁.valuation (z - 1) < 1)
    (h_z_exists : ∀ τ : N ≃ₐ[F] N, τ z ≠ z → U₁.valuation (τ z) < 1) :
    ∃ a : F, algebraMap F N a = z := by
  classical
  set A := U₁.comap (algebraMap F N) with ha_def_2
  have hmem : ∀ τ : N ≃ₐ[F] N, τ • z ∈ U₁ := fun τ => (U₁.valuation_le_one_iff _).1 (hz τ)
  have hr : ∀ q : (N ≃ₐ[F] N) ⧸ MulAction.stabilizer (N ≃ₐ[F] N) z,
      MulAction.ofQuotientStabilizer (N ≃ₐ[F] N) z q ∈ U₁ := by
    intro q
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.ofQuotientStabilizer_mk]
    exact hmem τ
  let r : (N ≃ₐ[F] N) ⧸ MulAction.stabilizer (N ≃ₐ[F] N) z → U₁ := fun q => ⟨_, hr q⟩
  let g₁ : Polynomial U₁ := ∏ q, (Polynomial.X - Polynomial.C (r q))
  have hg₁ : g₁.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hg : g₁.map U₁.subtype = prodXSubSMul (N ≃ₐ[F] N) N z := by
    unfold prodXSubSMul
    rw [Polynomial.map_prod]
    congr 1
    funext q
    simp [r]
  set ρ := IsLocalRing.residue U₁
  set q₀ : (N ≃ₐ[F] N) ⧸ MulAction.stabilizer (N ≃ₐ[F] N) z := QuotientGroup.mk 1
  have hρ : ∀ q, ρ (r q) = if q = q₀ then 1 else 0 := by
    intro q
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
    split_ifs with h
    · rw [← sub_eq_zero, ← map_one ρ, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff]
      have : ((r (QuotientGroup.mk τ) - 1 : U₁) : N) = z - 1 := by
        show MulAction.ofQuotientStabilizer _ z (QuotientGroup.mk τ) - 1 = z - 1
        rw [h, MulAction.ofQuotientStabilizer_mk, one_smul]
      rw [this]
      exact coordinate_satisfies_H
    · rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      have kernel_nonzero : τ • z ≠ z := by
        intro he
        apply h
        rw [QuotientGroup.eq]
        simpa [MulAction.mem_stabilizer_iff] using he
      have := h_z_exists τ kernel_nonzero
      simpa [r, MulAction.ofQuotientStabilizer_mk] using this
  have scaled_eval_bound_2 : g₁.map ρ = ∏ q, (Polynomial.X - Polynomial.C (if q = q₀ then (1 : _) else 0)) := by
    simp only [g₁, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hρ]
  have heval : (g₁.map ρ).eval 1 = 0 := by
    rw [scaled_eval_bound_2, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp)
  have hderiv : (Polynomial.derivative (g₁.map ρ)).eval 1 = 1 := by
    rw [scaled_eval_bound_2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀)]
    rw [Finset.prod_congr rfl
      (g := fun _ => (Polynomial.X : Polynomial (IsLocalRing.ResidueField U₁)))
      (fun q hq => by simp [Finset.ne_of_mem_erase hq]), Finset.prod_const]
    simp [Polynomial.derivative_mul]
  let ι : A →+* U₁ := ((algebraMap F N).comp (algebraMap A F)).codRestrict U₁ (fun a => a.2)
  have hlifts : g₁ ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hc : ((g₁.coeff n : U₁) : N) = (prodXSubSMul (N ≃ₐ[F] N) N z).coeff n := by
      rw [← hg, Polynomial.coeff_map]
      rfl
    obtain ⟨f, hf⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((g₁.coeff n : U₁) : N)).2
      (fun τ => by rw [hc]; exact prodXSubSMul.coeff _ _ z τ n)
    refine ⟨⟨f, ?_⟩, ?_⟩
    · rw [ha_def_2, ValuationSubring.mem_comap, hf]
      exact (g₁.coeff n).2
    · apply Subtype.ext
      exact hf
  obtain ⟨g₀, hg₀, -, h_degree_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts hg₁
  have hmax : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A ↔ ρ (ι a) = 0 := by
    intro a
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact valuation_comap_lt_one_gaussian_theta_transformations U₁ _ _
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (p : Polynomial A) (x : A), ρ (ι (p.eval x)) = ((p.map ι).map ρ).eval (ρ (ι x)) := by
    intro p x
    change (ρ.comp ι) (p.eval x) = ((p.map ι).map ρ).eval ((ρ.comp ι) x)
    rw [Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  obtain ⟨a, ha, -⟩ := hA.is_henselian g₀ h_degree_monic 1 (by
      rw [hmax, homogeneous_form_eval_diophantine_approximation_main_2, map_one, map_one, hg₀]; exact heval) (by
      by_contra hu
      have h0 : g₀.derivative.eval 1 ∈ IsLocalRing.maximalIdeal A := hu
      rw [hmax, homogeneous_form_eval_diophantine_approximation_main_2, map_one, map_one, ← Polynomial.derivative_map, hg₀,
        ← Polynomial.derivative_map, hderiv] at h0
      exact one_ne_zero h0)
  have bounded_integral_power_and_root : g₁.eval (ι a) = 0 := by
    rw [← hg₀, Polynomial.eval_map, Polynomial.eval₂_hom, ha.eq_zero, map_zero]
  simp only [g₁, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at bounded_integral_power_and_root
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 bounded_integral_power_and_root
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  have hq' : algebraMap F N (a : F) = τ z := by
    have := congrArg Subtype.val (sub_eq_zero.1 hq)
    rw [show ((r (QuotientGroup.mk τ) : U₁) : N) = τ z by
      show MulAction.ofQuotientStabilizer (N ≃ₐ[F] N) z (QuotientGroup.mk τ) = τ z
      rw [MulAction.ofQuotientStabilizer_mk, AlgEquiv.smul_def]] at this
    exact this
  refine ⟨a, ?_⟩
  calc algebraMap F N (a : F) = τ.symm (algebraMap F N (a : F)) := (τ.symm.commutes _).symm
    _ = τ.symm (τ z) := by rw [hq']
    _ = z := τ.symm_apply_apply z

private theorem galois_valuation_contradiction (F N : Type) [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (U₁ U₂ : ValuationSubring N)
    (hA : HenselianLocalRing (U₁.comap (algebraMap F N)))
    (hU : U₁.comap (algebraMap F N) = U₂.comap (algebraMap F N))
    (p : Polynomial F) (y : N) (hp : p.Monic) (h_24 : ∀ i, p.coeff i ∈ U₁.comap (algebraMap F N))
    (hpy : Polynomial.aeval y p = 0) (h₁ : U₁.valuation y < 1) (h₂ : U₂.valuation (1 + y) < 1) :
    False := by
  obtain ⟨z, h_mem_u, coordinate_satisfies_H, h_z_exists, hz2⟩ := galois_valuation_element_existence F N U₁ U₂ hU p y hp h_24 hpy h₁ h₂
  obtain ⟨a, rfl⟩ := galois_descent_integral F N U₁ hA _ h_mem_u coordinate_satisfies_H h_z_exists
  have ha : U₁.valuation (algebraMap F N a) < 1 := by
    rw [← valuation_comap_lt_one_gaussian_theta_transformations, hU, valuation_comap_lt_one_gaussian_theta_transformations]; exact hz2
  have h := lt_of_le_of_lt (U₁.valuation.map_sub _ _) (max_lt ha coordinate_satisfies_H)
  rw [sub_sub_cancel, map_one] at h
  exact lt_irrefl _ h

theorem valuation_contradiction_for_unit_root_gaussian_theta_transformations_2 : valuation_contradiction_for_unit_root_gaussian_theta_transformations_3 := by
  intro F Ω _ _ _ W₁ W₂ hA hW p y hp h_24 hpy h₁ h₂
  classical
  have primitive_recursive_primitive_recursive_approximation_3 : IsIntegral F y := ⟨p, hp, by rwa [← Polynomial.aeval_def]⟩
  obtain ⟨g, obtain_g, m, hgm⟩ :=
    (minpoly.irreducible primitive_recursive_primitive_recursive_approximation_3).hasSeparableContraction (ringExpChar F)
  have := expChar_of_injective_algebraMap (algebraMap F Ω).injective (ringExpChar F)
  have hk : ringExpChar F ^ m ≠ 0 := pow_ne_zero _ (expChar_pos F (ringExpChar F)).ne'
  have is_integral_pow : IsIntegral F (y ^ ringExpChar F ^ m) := primitive_recursive_primitive_recursive_approximation_3.pow _
  have h_minpoly_separable : (minpoly F (y ^ ringExpChar F ^ m)).Separable :=
    obtain_g.of_dvd (minpoly.dvd F _ (by rw [← Polynomial.expand_aeval, hgm, minpoly.aeval]))
  have h₁' : W₁.valuation (y ^ ringExpChar F ^ m) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le h₁ hk
  have h₂' : W₂.valuation (1 + y ^ ringExpChar F ^ m) < 1 := by
    have : (1 + y) ^ ringExpChar F ^ m = 1 + y ^ ringExpChar F ^ m := by
      rw [add_pow_expChar_pow, one_pow]
    rw [← this, map_pow]; exact pow_lt_one₀ zero_le h₂ hk
  set A := W₁.comap (algebraMap F Ω) with ha_def_2
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := .of_algebraMap_eq fun _ => rfl
  have hyA : IsIntegral A y := by
    obtain ⟨q, h_lifts_degree, -, q_exists_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap A F)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h_24 n⟩, rfl⟩) hp
    exact ⟨q, q_exists_2, by
      rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, h_lifts_degree, hpy]⟩
  obtain ⟨q', hq_prime, hq'⟩ := hyA.pow (ringExpChar F ^ m)
  have hp' : (q'.map (algebraMap A F)).Monic := hq_prime.map _
  have h_coeff_in_a : ∀ i, (q'.map (algebraMap A F)).coeff i ∈ A := fun i => by
    rw [Polynomial.coeff_map]; exact (q'.coeff i).2
  have aeval_map_eq_zero_2 : Polynomial.aeval (y ^ ringExpChar F ^ m) (q'.map (algebraMap A F)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hq']
  obtain ⟨V₁, hV₁⟩ := valuation_subring_comap_exists_gaussian_theta_transformations (algebraMap Ω (AlgebraicClosure Ω)) W₁
  obtain ⟨V₂, hV₂⟩ := valuation_subring_comap_exists_gaussian_theta_transformations (algebraMap Ω (AlgebraicClosure Ω)) W₂
  let N : IntermediateField F (AlgebraicClosure Ω) := IntermediateField.adjoin F
    ((minpoly F (y ^ ringExpChar F ^ m)).rootSet (AlgebraicClosure Ω))
  have : (minpoly F (y ^ ringExpChar F ^ m)).IsSplittingField F N :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional F N := Polynomial.IsSplittingField.finiteDimensional N
    (minpoly F (y ^ ringExpChar F ^ m))
  have : IsGalois F N := IsGalois.of_separable_splitting_field h_minpoly_separable
  let z : N := ⟨algebraMap Ω (AlgebraicClosure Ω) (y ^ ringExpChar F ^ m),
    IntermediateField.subset_adjoin F _ (by
      rw [Polynomial.mem_rootSet]
      exact ⟨minpoly.ne_zero is_integral_pow, by rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval,
        map_zero]⟩)⟩
  have hz : algebraMap N (AlgebraicClosure Ω) z =
      algebraMap Ω (AlgebraicClosure Ω) (y ^ ringExpChar F ^ m) := rfl
  have hcomap : ∀ (V : ValuationSubring (AlgebraicClosure Ω)) (W : ValuationSubring Ω),
      V.comap (algebraMap Ω (AlgebraicClosure Ω)) = W →
      (V.comap (algebraMap N (AlgebraicClosure Ω))).comap (algebraMap F N) =
        W.comap (algebraMap F Ω) := by
    intro V W hVW
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq F N (AlgebraicClosure Ω),
      IsScalarTower.algebraMap_eq F Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hVW]
  have hc₁ := hcomap V₁ W₁ hV₁
  have hc₂ := hcomap V₂ W₂ hV₂
  refine galois_valuation_contradiction F N (V₁.comap (algebraMap N (AlgebraicClosure Ω)))
    (V₂.comap (algebraMap N (AlgebraicClosure Ω))) (by rw [hc₁]; exact hA)
    (by rw [hc₁, hc₂]; exact hW)
    (q'.map (algebraMap A F)) z hp' (by rw [hc₁]; exact h_coeff_in_a) ?_ ?_ ?_
  · apply (algebraMap N (AlgebraicClosure Ω)).injective
    rw [← Polynomial.aeval_algebraMap_apply, hz, Polynomial.aeval_algebraMap_apply, aeval_map_eq_zero_2,
      map_zero, map_zero]
  · rw [valuation_comap_lt_one_gaussian_theta_transformations, hz, ← valuation_comap_lt_one_gaussian_theta_transformations, hV₁]; exact h₁'
  · rw [valuation_comap_lt_one_gaussian_theta_transformations, map_add, map_one, hz, ← map_one (algebraMap Ω _), ← map_add,
      ← valuation_comap_lt_one_gaussian_theta_transformations, hV₂]; exact h₂'

end bounded_height_framework.gaussian_theta_transformations
