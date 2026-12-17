import Proofs.shift_aeval_commute

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.complex_embedding_hensel_lift

open MvPolynomial V.extended_scheme_height_properties

theorem mv_power_series_hensel {n : ℕ} (p : MvPolynomial ℕ ℤ) (w : ℕ → ℂ) (a : ℂ)
    (u : ℕ → MvPowerSeries (Fin n) ℂ)
    (hu : ∀ l, u l - MvPowerSeries.C (w l) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (h₀ : aeval (cons_nat a w) p = 0) (h₁ : aeval (cons_nat a w) (pderiv 0 p) ≠ 0) :
    ∃ b : MvPowerSeries (Fin n) ℂ, aeval (cons_nat b u) p = 0 ∧ MvPowerSeries.constantCoeff b = a := by
  set I : Ideal (MvPowerSeries (Fin n) ℂ) := Ideal.span (Set.range MvPowerSeries.X)
  have hI : ∀ c ∈ I, MvPowerSeries.constantCoeff c = 0 := by
    intro c hc
    refine (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 ?_ hc
    rintro _ ⟨l, rfl⟩
    simp
  have hw : ∀ l, MvPowerSeries.constantCoeff (u l) = w l := by
    intro l
    have := hI _ (hu l)
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  have hc : (⇑MvPowerSeries.constantCoeff ∘ cons_nat (MvPowerSeries.C a) u) = cons_nat a w := by
    funext l
    cases l with
    | zero => simp
    | succ l => exact hw l
  have hm : (⇑(Ideal.Quotient.mk I) ∘ cons_nat (MvPowerSeries.C a) u) =
      ⇑((Ideal.Quotient.mk I).comp MvPowerSeries.C) ∘ cons_nat a w := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact Ideal.Quotient.eq.2 (hu l)
  have h₁' : (aeval (cons_nat Polynomial.X fun l => Polynomial.C (u l)) p).eval (MvPowerSeries.C a) ∈
      I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_shift_eval_eq, algHom_commutes_aeval_complex_embedding_hensel_lift, hm,
      ← algHom_commutes_aeval_complex_embedding_hensel_lift ((Ideal.Quotient.mk I).comp MvPowerSeries.C), h₀, map_zero]
  have h₂' : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative
      (aeval (cons_nat Polynomial.X fun l => Polynomial.C (u l)) p)).eval (MvPowerSeries.C a))) := by
    refine IsUnit.map _ ?_
    rw [derivative_aeval_shift, aeval_shift_eval_eq, MvPowerSeries.isUnit_iff_constantCoeff,
      algHom_commutes_aeval_complex_embedding_hensel_lift, hc]
    exact isUnit_iff_ne_zero.2 h₁
  obtain ⟨b, hb, hb'⟩ := hensel_lemma_adic_complex_embedding_hensel_lift I _ _ h₁' h₂'
  refine ⟨b, ?_, ?_⟩
  · rw [← aeval_shift_eval_eq]
    exact hb
  · have := hI _ hb'
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this

theorem _root_.bounded_height_framework.computable_polynomial_axioms_and_schanuel.opaque_implication_theorem : complex_embedding_hensel_lift := by
  intro hC N T Q x hT h_degree_le_n hR
  classical
  have : IsDomain (MvPowerSeries (Fin T.length) ℂ) := NoZeroDivisors.to_isDomain _
  let t : Fin T.length → MvPowerSeries (Fin T.length) ℂ :=
    fun l => MvPowerSeries.C (x (T.get l)) + MvPowerSeries.X l
  let u : ℕ → MvPowerSeries (Fin T.length) ℂ := fun l => if h : l < T.length then t ⟨l, h⟩ else 0
  have hu : ∀ l, u l - MvPowerSeries.C (indicator_fin2 T x l) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
    intro l
    by_cases h : l < T.length
    · have hp : indicator_fin2 T x l = x (T.get ⟨l, h⟩) := by simp [indicator_fin2, h]
      simp only [u, h, ↓reduceDIte, hp, t, add_sub_cancel_left]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hp : indicator_fin2 T x l = 0 := by simp [indicator_fin2, h]
      simp [u, h, hp]
  have hcu : (⇑MvPowerSeries.constantCoeff ∘ u) = indicator_fin2 T x := by
    funext l
    by_cases h : l < T.length
    · simp [u, h, t, indicator_fin2]
    · simp [u, h, indicator_fin2]
  have bounded_integral_power_and_root : ∀ i, i < N → i ∉ T → ∃ b : MvPowerSeries (Fin T.length) ℂ,
      aeval (cons_nat b u) (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (Q.getD i [])) = 0 ∧ MvPowerSeries.constantCoeff b = x i := by
    intro i hi h_mem_subring
    obtain ⟨h₀, h₁⟩ := (hR i hi).resolve_left h_mem_subring
    rw [maps_to_val_eq hC] at h₀
    rw [maps_to_val_eq hC, val_X_pderiv hC] at h₁
    exact mv_power_series_hensel _ _ _ u hu h₀ h₁
  choose! φ hφ hφ' using bounded_integral_power_and_root
  let Φ : ℕ → MvPowerSeries (Fin T.length) ℂ := fun i =>
    if h : i ∈ T then t ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h⟩ else φ i
  have h_entry_le_one : ∀ l : Fin T.length, Φ (T.get l) = t l := by
    intro l
    simp only [Φ, List.get_mem, ↓reduceDIte]
    exact congrArg t (Fin.ext (List.get_idxOf hT l))
  have approx_z_exists : indicator_fin2 T Φ = u := by
    funext l
    by_cases h : l < T.length
    · rw [show u l = t ⟨l, h⟩ by simp [u, h], ← h_entry_le_one]
      simp [indicator_fin2, h]
    · simp [indicator_fin2, u, h]
  have hconst : ∀ i < N, MvPowerSeries.constantCoeff (Φ i) = x i := by
    intro i hi
    by_cases h_mem_subring : i ∈ T
    · simp only [Φ, h_mem_subring, ↓reduceDIte, t, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero]
      exact congrArg x (List.idxOf_get _)
    · simp only [Φ, h_mem_subring, ↓reduceDIte]
      exact hφ' i hi h_mem_subring
  have := RingHom.ker_isPrime
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom
  obtain ⟨z, hz⟩ := prime_ideal_complex_point (RingHom.ker
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom)
  have hz' : ∀ f : MvPolynomial ℕ ℤ, aeval z f = 0 ↔ aeval Φ f = 0 := by
    intro f
    rw [← MvPolynomial.aeval_map_algebraMap (A := ℚ) z f, hz, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]
  refine ⟨z, ?_, ?_, ?_⟩
  ·
    rw [good_hypothesis, algebraicIndependent_iff]
    intro g hg
    have h : aeval Φ (rename T.get g) = 0 := by
      have := (hz (rename T.get g)).1 (by rw [aeval_rename]; exact hg)
      simpa using this
    rw [aeval_rename] at h
    have hΦ : Φ ∘ T.get = t := funext h_entry_le_one
    rw [hΦ] at h
    exact (algebraicIndependent_iff.1 (algIndep_C_plus_X fun l => x (T.get l))) g h
  ·
    intro i hi
    by_cases h_mem_subring : i ∈ T
    · exact Or.inl h_mem_subring
    have h_phi_y : Φ i = φ i := by simp [Φ, h_mem_subring]
    refine Or.inr ⟨?_, ?_⟩
    · rw [maps_to_val_eq hC, aeval_shift_list_lookup_bind, hz', ← aeval_shift_list_lookup_bind, approx_z_exists, h_phi_y]
      exact hφ i hi h_mem_subring
    · rw [maps_to_val_eq hC, aeval_shift_list_lookup_bind, Ne, hz', ← aeval_shift_list_lookup_bind, approx_z_exists, val_X_pderiv hC]
      intro h0
      have := congrArg MvPowerSeries.constantCoeff h0
      rw [algHom_commutes_aeval_complex_embedding_hensel_lift, map_zero, prepend_map_commute, hconst i hi, hcu] at this
      have h₂ := ((hR i hi).resolve_left h_mem_subring).2
      rw [maps_to_val_eq hC, val_X_pderiv hC] at h₂
      exact h₂ this
  ·
    intro f hf
    have h : aeval Φ (rename (Fin.val : Fin N → ℕ) f) = 0 := by
      rw [← hz', aeval_rename]
      exact hf
    have := congrArg MvPowerSeries.constantCoeff h
    rw [algHom_commutes_aeval_complex_embedding_hensel_lift, map_zero, aeval_rename] at this
    have h_sum_elim_eq : ((⇑MvPowerSeries.constantCoeff ∘ Φ) ∘ Fin.val) = fun i : Fin N => x i :=
      funext fun i => hconst i i.2
    rwa [h_sum_elim_eq] at this

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.complex_embedding_hensel_lift
