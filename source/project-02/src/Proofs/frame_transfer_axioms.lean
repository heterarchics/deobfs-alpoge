import Proofs.flat_derivation_extension
import Proofs.laurent_series_valuation_3
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.frame_kappa_properties

open bounded_height_framework.reduced_basis_valuation

section Regular

variable {K L : Type} [Field K] [Field L] [Algebra K L] [alg_closed_char_zero_with_transcendental_ext K L]

theorem frame_K_nonneg (hL : conjecture_bundle_reduced_basis_valuation) (Y : Frame K L) (P : valuation_subring_data_reduced_basis_valuation K L) (hx : P.upper_tail_sup 0 Y.x) :
    0 ≤ Y.K P := by
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hz := P.valuation_uniformizer_val hL.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hL.h_val_surjective
  have h_valuation_power := hL.frame_k_formula K L Y P P.frame_K_of_other_place hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hDz : P.upper_tail_sup 0 (Y.D P.frame_K_of_other_place) := Or.inr (by omega)
  have h_weyl_norm : ∀ f ∈ P.R, Y.D f ∈ P.R := by
    have h := (hL.h_derivation_coeff_formula K L P P.frame_K_of_other_place (Y.D.restrictScalars ℤ) 0 hz (fun c => by simp)).1
    exact fun f hf => h.mpr ((hL.valuation_ring_char K L P _).mpr hDz) f hf
  have h_tail_sup : ∀ f, P.upper_tail_sup 0 f → P.upper_tail_sup 0 (Y.D f) := fun f hf =>
    (hL.valuation_ring_char K L P _).mp (h_weyl_norm f ((hL.valuation_ring_char K L P f).mpr hf))
  set t := Y.x - algebraMap K L (P.val Y.x) with ht
  have height_eq_one_when_in_ring : P.upper_tail_sup 1 t := P.val_residue_exists hL.val_residue_approx hx
  have h_diff_det : Y.D t = 1 := by rw [ht, map_sub, Y.hD, Y.D.map_algebraMap, sub_zero]
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => by rw [h, map_zero] at h_diff_det; exact zero_ne_one h_diff_det
  have add_order_eq_n : 1 ≤ P.to_fin_conversion t := height_eq_one_when_in_ring.resolve_left height_of_finite_family_nonneg
  rcases add_order_eq_n.lt_or_eq with h2 | h1
  ·
    set w := t / P.frame_K_of_other_place with hw
    have hw0 : w ≠ 0 := div_ne_zero height_of_finite_family_nonneg norm_nonneg_z
    have hw1 : P.upper_tail_sup 1 w := Or.inr (by rw [hw, P.valuation_div_subtracts hM height_of_finite_family_nonneg norm_nonneg_z, hz]; omega)
    have h_const_apply : t = P.frame_K_of_other_place * w := by rw [hw]; field_simp
    have hsum : P.upper_tail_sup 1 (P.frame_K_of_other_place • Y.D w + w • Y.D P.frame_K_of_other_place) := by
      refine hL.multiplicative_to_additive_valuation K L P 1 _ _ ?_ ?_
      · simpa using P.field_valuation_mul hM (Or.inr hz.ge : P.upper_tail_sup 1 P.frame_K_of_other_place) (h_tail_sup w (P.val_mono_valuation_algebraic_properties_3 (by norm_num) hw1))
      · simpa using P.field_valuation_mul hM hw1 hDz
    rw [← Derivation.leibniz, ← h_const_apply, h_diff_det] at hsum
    rcases hsum with h | h
    · exact one_ne_zero h
    · rw [P.height_one_valuation_one hM] at h
      omega
  ·
    have h := hL.frame_k_formula K L Y P t h1.symm
    rw [h_diff_det, P.height_one_valuation_one hM] at h
    omega

end Regular

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] {i : k →+* k'} {j : F →+* F'}

theorem derivation_lift_exists (hA : transfer_properties) (hE : compatible_field_extension i j) (X : Frame k F) :
    ∃ D' : Derivation k' F' F', ∀ f, D' (j f) = j (X.D f) := by
  obtain ⟨-, -, -, -, -, -, -, h_theta_transform⟩ := hA k F k' F' i j hE
  obtain ⟨a, ha, hj⟩ := h_theta_transform 0 (X.D.restrictScalars ℤ) 0 (fun c => by simp) (fun c => by simp)
  have h0 : ∀ c, a (algebraMap k' F' c) = 0 := fun c => by rw [ha c]; simp
  refine ⟨{ toFun := a
            map_add' := map_add a
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h0,
                Algebra.algebraMap_self, mul_zero, add_zero]
            map_one_eq_zero' := a.map_one_eq_zero
            leibniz' := a.leibniz }, fun f => ?_⟩
  exact (hj f).trans (by simp)

omit [IsAlgClosed k'] in
theorem frame_K_invariant_under_embedding (hL : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k' F'] (X : Frame k F) (X' : Frame k' F')
    (hD : ∀ f, X'.D (j f) = j (X.D f)) (P : valuation_subring_data_reduced_basis_valuation k F) (P' : valuation_subring_data_reduced_basis_valuation k' F')
    (h : ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f) : X'.K P' = X.K P := by
  have hz := P.valuation_uniformizer_val hL.h_val_surjective
  have hz' : P'.to_fin_conversion (j P.frame_K_of_other_place) = 1 := by rw [h, hz]
  rw [hL.frame_k_formula k' F' X' P' _ hz', hL.frame_k_formula k F X P _ hz, hD, h]

theorem frame_K_vanishes_on_locus (hL : conjecture_bundle_reduced_basis_valuation) (hA : transfer_properties) (hE : compatible_field_extension i j) (X : Frame k F)
    (X' : Frame k' F') (hx : X'.x = j X.x) (hD : ∀ f, X'.D (j f) = j (X.D f)) (P' : valuation_subring_data_reduced_basis_valuation k' F')
    (h : ∀ f, P'.upper_tail_sup 0 (j f)) : X'.K P' = 0 := by
  obtain ⟨hC', hg, -, -, hPl, surj_witness, -, -⟩ := hA k F k' F' i j hE
  have := hC'
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have valuation_lift_exists : ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃ Q : valuation_subring_data_reduced_basis_valuation k' F', (∀ f, Q.to_fin_conversion (j f) = P.to_fin_conversion f) ∧
      ∀ Q' : valuation_subring_data_reduced_basis_valuation k' F', (∀ f, Q'.to_fin_conversion (j f) = P.to_fin_conversion f) → Q' = Q := surj_witness
  choose φ hφ hu using valuation_lift_exists
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
    ext f
    have hf : P.to_fin_conversion f = Q.to_fin_conversion f := by rw [← hφ P f, ← hφ Q f, hPQ]
    rw [hL.valuation_ring_char k F P f, hL.valuation_ring_char k F Q f]
    simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, hf]
  have hnon : ∀ Q : valuation_subring_data_reduced_basis_valuation k' F', Q ∉ Set.range φ → 0 ≤ X'.K Q := by
    intro Q hQ
    rcases hPl Q with ⟨P, hP⟩ | one_minus_eps_commutes_with_ad
    · exact absurd ⟨P, (hu P Q hP).symm⟩ hQ
    · exact frame_K_nonneg hL X' Q (by rw [hx]; exact one_minus_eps_commutes_with_ad X.x)
  have over_field : ∀ P, X'.K (φ P) = X.K P := fun P => frame_K_invariant_under_embedding hL X X' hD P (φ P) (hφ P)
  set N : divisor_data k' F' := X'.K - Finsupp.mapDomain φ X.K with hN
  have valuation_bound_submodule_2 : ∀ Q, 0 ≤ N Q := by
    intro Q
    by_cases hQ : Q ∈ Set.range φ
    · obtain ⟨P, rfl⟩ := hQ
      simp [hN, Finsupp.mapDomain_apply_of_injective hinj, over_field]
    · simp [hN, Finsupp.mapDomain_of_notMem_range _ _ hQ, hnon Q hQ]
  have total_coeff_degree : N.degree_2 = 0 := by
    rw [hN, divisor_data.degree_sub, hL.rank_formula_3 k' F' X', hg, ← hL.rank_formula_3 k F X]
    unfold divisor_data.degree_2
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact sub_self _
  have hs : ∑ Q ∈ N.support, N Q = 0 := total_coeff_degree
  have theta_nonvanishing : ∀ Q, N Q = 0 := by
    intro Q
    by_contra hQ
    exact hQ ((Finset.sum_eq_zero_iff_of_nonneg fun Q _ => valuation_bound_submodule_2 Q).mp hs Q
      (Finsupp.mem_support_iff.mpr hQ))
  have hP' : P' ∉ Set.range φ := by
    rintro ⟨P, rfl⟩
    have hp0 := P.valuation_uniformizer_is_nonzero hL.h_val_surjective
    rcases h P.frame_K_of_other_place⁻¹ with h0 | h0
    · exact inv_ne_zero hp0 ((map_eq_zero j).mp h0)
    · rw [hφ, P.valuation_inv_negates hM hp0, P.valuation_uniformizer_val hL.h_val_surjective] at h0
      omega
  simpa [hN, Finsupp.mapDomain_of_notMem_range _ _ hP'] using theta_nonvanishing P'

end Ext

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.frame_kappa_properties

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open bounded_height_framework.reduced_basis_valuation frame_kappa_properties

theorem double_implication_chain_result : double_implication_to := by
  intro hL hA k F k' F' _ _ _ _ _ _ _ _ i j hE X
  obtain ⟨hC', -, -, -, -, -, h_reg_cond, -⟩ := hA k F k' F' i j hE
  have := hC'
  obtain ⟨D', hD'⟩ := derivation_lift_exists hA hE X
  let X' : Frame k' F' := ⟨j X.x, D', by rw [hD', X.hD, map_one]⟩
  refine ⟨X', rfl, hD', fun n => ?_⟩
  refine h_reg_cond (n • X.K + 0) (n • X'.K + 0) (fun P P' h => ?_) (fun P' h => ?_)
  · simp [frame_K_invariant_under_embedding hL X X' hD' P P' h]
  · simp [frame_K_vanishes_on_locus hL hA hE X X' rfl hD' P' h]

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
