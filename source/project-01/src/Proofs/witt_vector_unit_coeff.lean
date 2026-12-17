module
public import Proofs.cone_frobenius_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_vector_unit_coeff_zero_mul {t : WittVector p S}
    (ht : t.coeff 0 = 1) (n : ℕ) (w : WittVector p S) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem witt_vector_unit_coeff_one_mul [CharP S p] (hW : witt_vector_coeff_one_property)
    {t : WittVector p S} (ht : t.coeff 0 = 1) (w : WittVector p S) :
    (t * w).coeff 1 = w.coeff 1 + t.coeff 1 * w.coeff 0 ^ p := by
  have h := (hW p S).map_mul t w
  simp only [WittVector.constantCoeff_apply, ht, one_pow, one_mul] at h
  rw [h]
  ring

theorem implies_combined_implication_chain : combined_implication_chain_descent_data_frobenius_lifting := by
  intro hW left_kernel_of_one_minus_eps hL hS 𝒞
  obtain ⟨c, hc⟩ := hL 𝒞
  refine ⟨c, fun p _ k _ _ _ J 𝒮 𝒜 w ⟨ρ⟩ hg h_inv_weight_sq D _ x hx hxJ => ?_⟩
  have existence_special_eigenvector : ∀ j, ∃ (x' : 𝒮.Red →ₐ[k] k) (f : 𝒮.Frame),
      (∀ l, x' (ρ.alg_hom (X l)) = (x j l).coeff 0) ∧ 𝒜.analytic_extension_into_cone (x' : 𝒮.Red →+* k) ∧
        x' (𝒮.red (𝒮.jacobian f)) ≠ 0 := by
    intro j
    obtain ⟨hI, α, hα⟩ := hx j
    obtain ⟨x', -, -, hX, hG, -⟩ := left_kernel_of_one_minus_eps p k 𝒞 J 𝒮 𝒜 ρ k (x j) hI (hxJ j)
    obtain ⟨hreg, f, hf⟩ := ρ.regular x' α (by rw [hG]; exact hα.ne_zero)
    exact ⟨x', f, hX, hreg, hf⟩
  choose x' f hX hreg det_ratio_eq using existence_special_eigenvector
  obtain ⟨P, hP, h_mapped_evaluation⟩ := hS p k 𝒮 𝒜 D (fun _ => k) x'
    (fun j i => (x j (.inl (ρ.good_pair_to_element (f j) i))).coeff 1) f hreg det_ratio_eq
  have hcoeff : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ (P f).coeff I ∈ 𝒮.grade d := by
    intro f I
    refine (hP.coeff_mem f I).imp_right fun ⟨d, hd, hmem⟩ => ⟨d, ?_, hmem⟩
    rw [h_inv_weight_sq] at hd
    exact_mod_cast hd
  choose Q q_is_homogeneous h_aeval_bound_2 h_chosen_2 lin_indep_decomp_result using fun f => hc p k J 𝒮 𝒜 ρ f w (P f) (hcoeff f)
  have opaque_X_property_from_group_data : ∀ f, Function.extend ρ.index Q 0 (ρ.index f) = Q f :=
    ρ.index.injective.extend_apply Q 0
  have hout : ∀ φ, φ ∉ Set.range ρ.index → Function.extend ρ.index Q 0 φ = 0 :=
    fun φ h => Function.extend_apply' _ _ _ h
  refine ⟨Function.extend ρ.index Q 0, fun φ => ?_, fun j => ⟨ρ.index (f j), ?_⟩, ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      rw [opaque_X_property_from_group_data]
      exact ⟨q_is_homogeneous f, h_aeval_bound_2 f, (h_chosen_2 f).trans (hP.totalDegree_le f)⟩
    · rw [hout φ h]
      exact ⟨isWeightedHomogeneous_zero _ _ _, by rw [totalDegree_zero]; exact Nat.zero_le _,
        by rw [weightedTotalDegree_zero]; exact bot_le⟩
  · rw [opaque_X_property_from_group_data, lin_indep_decomp_result (f j) k (x j) (x' j) (hX j)]
    exact h_mapped_evaluation j
  intro A _ _ y hy h_alg_map_mem_2
  obtain ⟨hI, α, hα⟩ := hy
  obtain ⟨xA, δ, hδ, hX', hG, delta_eq_pderiv⟩ := left_kernel_of_one_minus_eps p k 𝒞 J 𝒮 𝒜 ρ A y hI h_alg_map_mem_2
  have hcov := ρ.covers A xA α (by simp only [AlgHom.coe_toRingHom, hG]; exact hα)
  have complex_sign_to_zmod2 : ∀ f, 𝒮.pullback_section_to_ring xA δ f (P f) = ev k _ y (Q f) := by
    intro f
    rw [lin_indep_decomp_result f A y xA hX', torsion_valuation_setup.pullback_section_to_ring]
    congr 1
    funext i
    rw [ρ.frame_eq, delta_eq_pderiv, aeval_X]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ φ, φ ∉ Set.range ρ.index → (aeval y (𝒞.W φ)).coeff 0 ^ (p * 𝒮.dim) = 0 := by
    intro φ h
    rw [← hG, ρ.red_map_eq, ρ.cone_weight_vanish φ h, map_zero]
    exact zero_pow (Nat.mul_pos (Fact.out : p.Prime).pos hg).ne'
  refine ⟨fun φ φ' => ?_, fun φ t ht => ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · by_cases h' : φ' ∈ Set.range ρ.index
      · obtain ⟨f, rfl⟩ := h
        obtain ⟨f', rfl⟩ := h'
        have := hP.cross A xA δ hcov hδ f f'
        rw [complex_sign_to_zmod2, complex_sign_to_zmod2, ρ.jacobian_of_up_G_h, ρ.jacobian_of_up_G_h] at this
        simp only [AlgHom.coe_toRingHom, hG] at this
        rw [opaque_X_property_from_group_data, opaque_X_property_from_group_data]
        exact this
      · rw [hout φ' h', map_zero, mul_zero, house_zero_eq_zero_house_function_and_theta_polynomials φ' h', zero_mul]
    · rw [hout φ h, map_zero, mul_zero, house_zero_eq_zero_house_function_and_theta_polynomials φ h, zero_mul]
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      have h_xa_coeff_zero : ∀ l, xA (ρ.alg_hom (X l)) = (t ^ 𝒞.action_2 l * y l).coeff 0 := fun l => by
        rw [witt_vector_unit_coeff_zero_mul ht, hX']
      rw [opaque_X_property_from_group_data, lin_indep_decomp_result f A _ xA h_xa_coeff_zero, lin_indep_decomp_result f A y xA hX']
      rcases subsingleton_or_nontrivial A with hA | hA
      · exact Subsingleton.elim _ _
      have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
      refine Eq.trans ?_ (hP.translate f A xA (fun i => (y (.inl (ρ.good_pair_to_element f i))).coeff 1)
        (t.coeff 1))
      congr 1
      funext i
      simp only [Cone.action_2, Sum.elim_inl, pow_one, witt_vector_unit_coeff_one_mul hW ht,
        AlgHom.coe_toRingHom, ρ.frame_eq, hG, aeval_X]
    · rw [hout φ h, map_zero, map_zero]

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
