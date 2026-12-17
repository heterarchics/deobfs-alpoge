import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open IntermediateField
open scoped Classical NNReal

noncomputable def conj_derivation.conj {Ω : Type} [Field Ω] (γ : Ω ≃+* Ω) (d : Derivation ℤ Ω Ω) : Derivation ℤ Ω Ω :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun c => γ.symm (d (γ c)), map_zero' := by simp, map_add' := by simp }) fun a b => by simp

theorem pullback_weight_submultiplicativity_lattice_reduction_core : pullback_weight_bundle := by
  intro ad nm pa ld G_i_w_is_eval ib L Ω F _ _ _ _ _ _ t ht hg C b d a ha hd q hq
  rcases hd with hd | ⟨hG, hL, hN⟩
  · obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
    exact (G_i_w_is_eval L Ω F t ht hg C.X b S M hM d a hd ha q hq).1
  obtain ⟨r, e, he, hon, hinv⟩ := ib L Ω F t ht hg C b hG
  obtain ⟨S, M, hM, hS, -⟩ := hG
  obtain ⟨lift, θ, hθ, -, -, move⟩ := pa Ω F C.X
  obtain ⟨u0, ⟨w, h_integrability, hw⟩, affine_ratio_map⟩ := (ad.mean L Ω t ht).pair_AD_satisfies C.N b
  have kronecker_delta_index : w ≠ 0 := fun h => by simp [← hw, h, neg_log] at u0
  have kronecker_delta_ne_zero : b.1 w ≠ 0 := by simpa using kronecker_delta_index
  have period_matrix_col0 : b.1 w < 1 := (valuation_pos_iff_lt_one_reduced_basis_valuation kronecker_delta_ne_zero).1 (hw ▸ u0)
  have log : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (algebraMap L Ω c) = 0) → b.1 (δ w) ≤ b.1 w → valuation_log_bounded b.1 δ :=
    fun δ h h' => (ld L Ω t ht b δ w (fun c => ⟨0, by simp [h]⟩) kronecker_delta_index period_matrix_col0 h').1
  have zero : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (algebraMap L Ω c) = 0) → δ w = 0 → ∀ c, δ c = 0 := by
    intro δ h h' c
    by_contra hc
    have c0 : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using fun e : c = 0 => hc (by simp [e]))
    have := log ((c / w / δ c) • δ) (by simp [h]) (by simp [h']) c
    rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc, map_div₀,
      div_le_iff₀ (pos_iff_ne_zero.2 kronecker_delta_ne_zero)] at this
    exact absurd (mul_lt_of_lt_one_right c0 period_matrix_col0) (not_lt.2 this)
  have em : ∀ i, e i ∈ C.X.R 2 0 := fun i => he ▸ Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ i, b.1 (θ d ⟨e i, em i⟩) ≤ 1 := by
    intro i
    by_cases h0 : d w = 0
    · rw [show d = 0 from Derivation.ext (zero d hL h0)]
      simp
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (w / d w) • d := ⟨_, rfl⟩
    have adjoin_map_2 : ∀ c, δ (algebraMap L Ω c) = 0 := by simp [hδ, hL]
    have h_delta_fixes : δ w = w := by simp [hδ, h0]
    obtain ⟨a', ⟨ha', -⟩, -⟩ := lift δ 0
    have lt := (G_i_w_is_eval L Ω F t ht hg C.X b S M hM δ a' (log δ adjoin_map_2 (by rw [h_delta_fixes])) ha' _ (em i)).2
      (fun c => by simp [adjoin_map_2]) hS ((orthonormal_basis_norm_bound hon).1 i).le
    rw [hθ δ a' ha' ⟨e i, em i⟩] at lt
    have mem : θ δ ⟨e i, em i⟩ ∈ C.N.1 := by
      have := ht.char
      have := ht.closed
      have := ht.alg
      have : CharZero C.N.1 := charZero_of_injective_algebraMap (algebraMap L C.N.1).injective
      have : Algebra.IsAlgebraic C.N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) _
      have : IsAlgClosure C.N.1 Ω := ⟨inferInstance, inferInstance⟩
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C.N.1) (θ δ ⟨e i, em i⟩)).2 fun γ => by
        refine (move (C.ρ γ) γ.toRingEquiv (C.aeval_intertwining γ) δ δ (fun c => ?_) _ _ (by simp [hinv, C.fix, C.X.hD])).symm
        have gamma_commutes_w : γ w = w := γ.commutes ⟨w, h_integrability⟩
        have term_oltepc : ∀ c, γ (algebraMap L Ω c) = algebraMap L Ω c := fun c => γ.commutes (algebraMap L C.N.1 c)
        have := zero (conj_derivation.conj γ.toRingEquiv δ - δ) (fun c => by simp [conj_derivation.conj, term_oltepc, adjoin_map_2])
          (by simpa [conj_derivation.conj, gamma_commutes_w, h_delta_fixes, sub_eq_zero] using γ.symm_apply_eq.2 gamma_commutes_w.symm) c
        exact γ.symm_apply_eq.1 (by simpa [conj_derivation.conj, sub_eq_zero] using this)
      exact hy ▸ y.2
    have le : b.1 (θ δ ⟨e i, em i⟩) ≤ b.1 w := by
      by_cases z : b.1 (θ δ ⟨e i, em i⟩) = 0
      · simp [z]
      obtain ⟨m, hm⟩ := affine_ratio_map _ mem
      have m0 : (0 : ℝ) < m := (mul_pos_iff_of_pos_right u0).1 (hm ▸ (valuation_pos_iff_lt_one_reduced_basis_valuation z).2 lt)
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast m0)
      rw [← valuation_antitone_reduced_basis_valuation_3 kronecker_delta_ne_zero z, hm, hw]
      nlinarith
    rw [hδ, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_div₀, div_mul_eq_mul_div,
      div_le_iff₀ (pos_iff_ne_zero.2 (by simpa using h0))] at le
    exact (le_of_mul_le_mul_left le (pos_iff_ne_zero.2 kronecker_delta_ne_zero)).trans (hN w h_integrability period_matrix_col0.le)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq)
  rw [hθ d a ha ⟨_, hq⟩, show (⟨_, hq⟩ : C.X.R 2 0) = ∑ i, c i • ⟨e i, em i⟩ from Subtype.ext (by simp), map_sum]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_right' (key i)).trans ((orthonormal_basis_norm_bound hon).2 c i)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
