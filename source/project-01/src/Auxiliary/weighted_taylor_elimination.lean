module
public import Auxiliary.mv_poly_weight_bounds
public import Auxiliary.mv_poly_split_var
public import Auxiliary.resultant_valuation_bound
public import Auxiliary.sum_lower_bound_resultant

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace NullstellensatzCertificate

theorem support_exponent_bounded_by_coeff_degree {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (coefficient_true_branch y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [coeff_coeff_extractVariable_eq, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem taylor_expansion_under_weighted_algebra_map {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : derivation_on_polynomial_ring rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    coefficient_true_branch y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((coefficient_true_branch y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have h_y_pow_ne_zero : y ∉ {v | rk v < l} := by simp [hy]
  have div_mul_cancel_2 : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((coefficient_true_branch y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (coefficient_true_branch y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [div_mul_cancel_2, split_var_maps_C_to_C]
    · intro u
      by_cases huy : (u : σ) = y
      · have h_tau_ne_zero : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, h_tau_ne_zero, split_var_maps_X_to_X, extractVariable_of_unsupported_is_constant    h_y_pow_ne_zero hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have h_bool_weight : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (ratio_le_sum_cross : rk v < rk (u : σ)) => (lt_trans ratio_le_sum_cross hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [split_var_maps_other_X_to_C huy, extractVariable_of_unsupported_is_constant h_y_pow_ne_zero h_bool_weight]
  have := congrArg (fun f => f P') this
  simpa using this

end NullstellensatzCertificate

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : mv_polynomial_weight_bounded w N P) (h_sign_map : mv_polynomial_weight_bounded w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ mv_polynomial_weight_bounded w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, derivation_on_polynomial_ring rk τ → mv_polynomial_weight_lower_bound w s (τ P) → mv_polynomial_weight_lower_bound w s (τ Q) → mv_polynomial_weight_lower_bound w s' (τ R) := by
  classical
  have p_in_supported : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        mv_polynomial_weight_bounded w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, derivation_on_polynomial_ring rk τ → mv_polynomial_weight_lower_bound w s (τ P) → mv_polynomial_weight_lower_bound w s (τ Q) → mv_polynomial_weight_lower_bound w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply p_in_supported
    refine supported_mono ?_ hPl
    intro v ratio_le_sum_cross
    simp only [Set.mem_ofPred_eq] at ratio_le_sum_cross ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (NullstellensatzCertificate.coefficient_true_branch y P).natDegree = 0
  · apply p_in_supported
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := NullstellensatzCertificate.support_exponent_bounded_by_coeff_degree u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := NullstellensatzCertificate.natDegree_extractVariable_weighted_bound (y := y) hPN
  have const_in_ideal := NullstellensatzCertificate.natDegree_extractVariable_weighted_bound (y := y) h_sign_map
  set F := NullstellensatzCertificate.coefficient_true_branch y P with hF
  set G := NullstellensatzCertificate.coefficient_true_branch y Q with hG
  have hsum := NullstellensatzCertificate.sum_lower_bound_resultant_weight_bound_2 (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (NullstellensatzCertificate.mv_polynomial_split_var_equiv (k := k) y P) (NullstellensatzCertificate.mv_polynomial_split_var_equiv y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (NullstellensatzCertificate.mv_polynomial_split_var_equiv y).symm h1)
        (by simpa using map_dvd (NullstellensatzCertificate.mv_polynomial_split_var_equiv y).symm h2)
      simpa using hu.map (NullstellensatzCertificate.mv_polynomial_split_var_equiv y)
    have hP' : NullstellensatzCertificate.mv_polynomial_split_var_equiv (k := k) y P ≠ 0 :=
      fun h => hP ((NullstellensatzCertificate.mv_polynomial_split_var_equiv y).injective (h.trans (map_zero _).symm))
    have kernel_nonzero := NullstellensatzCertificate.resultant_nonzero_coprime_resultant_weight_bound hP' hrel
    have r_expression : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (NullstellensatzCertificate.mv_polynomial_split_var_equiv y P) (NullstellensatzCertificate.mv_polynomial_split_var_equiv y Q)) := by
      rw [hF, hG, NullstellensatzCertificate.natDegree_extractVariable_eq, NullstellensatzCertificate.natDegree_extractVariable_eq, NullstellensatzCertificate.mv_polynomial_split_var_hom_eq_map, NullstellensatzCertificate.mv_polynomial_split_var_hom_eq_map,
        Polynomial.resultant_map_map]
      rfl
    rw [r_expression]
    intro h0
    apply kernel_nonzero
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact NullstellensatzCertificate.resultant_subring_membership (supported k {v | rk v < l}).toSubring
      (fun i => NullstellensatzCertificate.coeff_extractVariable_rank_bound hrk hy hPl i) (fun i => NullstellensatzCertificate.coeff_extractVariable_rank_bound hrk hy hQl i) _ _
  ·
    exact NullstellensatzCertificate.resultant_valuation_uniform_bound (fun i => (NullstellensatzCertificate.natDegree_weighted_preserves_bound hPN i).mono (Nat.sub_le _ _))
      (fun i => (NullstellensatzCertificate.natDegree_weighted_preserves_bound h_sign_map i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ aeval_residual_eq h_tau_9
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (NullstellensatzCertificate.coefficient_true_branch y (τ P)) (NullstellensatzCertificate.coefficient_true_branch y (τ Q)) F.natDegree G.natDegree := by
      rw [NullstellensatzCertificate.taylor_expansion_under_weighted_algebra_map hrk hy hτ hPl, NullstellensatzCertificate.taylor_expansion_under_weighted_algebra_map hrk hy hτ hQl, NullstellensatzCertificate.resultant_taylor_shift_invariant_resultant_weight_bound _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact NullstellensatzCertificate.resultant_valuation_sum_bound (fun i => NullstellensatzCertificate.totalDegree_weighted_preserves_bound aeval_residual_eq i) (fun i => NullstellensatzCertificate.totalDegree_weighted_preserves_bound h_tau_9 i) _ _

end valuation_weight_filtration
