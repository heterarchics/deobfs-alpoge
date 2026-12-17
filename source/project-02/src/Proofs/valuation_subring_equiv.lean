import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace valuation_subring_polynomial_map

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private theorem valuation_subring_equiv_membership (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) (a : F) :
    φ.σ a ∈ (P.map_3 φ).R ↔ a ∈ P.R := by
  change φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  simp

private def valuation_subring_ring_equiv (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) :
    P.R ≃+* (P.map_3 φ).R where
  toFun x := ⟨φ.σ x, (valuation_subring_equiv_membership φ P x).mpr x.2⟩
  invFun y := ⟨φ.σ.symm y, by
    have hy := y.2
    change (y : F') ∈ P.R.comap φ.σ.symm.toRingHom at hy
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

private theorem map_eval_commutes_valuation_subring_polynomial_map (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) (a : F) :
    (P.map_3 φ).maximal_ideal_power_membership_valuation_arithmetic_laurent_series (φ.σ a) = P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series a := by
  unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have house_pow_le_pow_house : ∀ ha : a ∈ P.R, (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n ↔
      valuation_subring_ring_equiv φ P ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal (P.map_3 φ).R ^ n := by
    intro ha
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (valuation_subring_ring_equiv φ P), ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff.symm
  constructor
  · rintro ⟨h, hn⟩
    have ha : a ∈ P.R := (valuation_subring_equiv_membership φ P a).mp h
    exact ⟨ha, (house_pow_le_pow_house ha).mpr hn⟩
  · rintro ⟨ha, hn⟩
    exact ⟨(valuation_subring_equiv_membership φ P a).mpr ha, (house_pow_le_pow_house ha).mp hn⟩

private theorem map_vcoeff_commutes (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) (a : F) :
    (P.map_3 φ).to_fin_conversion (φ.σ a) = P.to_fin_conversion a := by
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  rw [show (φ.σ a)⁻¹ = φ.σ a⁻¹ from (map_inv₀ φ.σ a).symm, map_eval_commutes_valuation_subring_polynomial_map, map_eval_commutes_valuation_subring_polynomial_map]
  simp only [valuation_subring_equiv_membership]

private theorem map_is_root_iff (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) (a : F) :
    (P.map_3 φ).upper_tail_sup n (φ.σ a) ↔ P.upper_tail_sup n a := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
  rw [map_vcoeff_commutes]
  simp

private theorem root_multiplicity_one_unique [alg_closed_char_zero_with_transcendental_ext k F] (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} {c d : k} (hc : P.upper_tail_sup 1 (a - algebraMap k F c))
    (hd : P.upper_tail_sup 1 (a - algebraMap k F d)) : c = d := by
  have h := P.val_sub_valuation_algebraic_properties_3 hM hA hd hc
  have h2 : a - algebraMap k F d - (a - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (P.valuation_algebra_map_one_iff_zero hC h)

private theorem map_val_commutes_with_tau [alg_closed_char_zero_with_transcendental_ext k F] (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) (a : F) :
    (P.map_3 φ).val (φ.σ a) = φ.τ (P.val a) := by
  have hcong : ∀ c : k, (P.map_3 φ).upper_tail_sup 1 (φ.σ a - algebraMap k F' c) ↔
      P.upper_tail_sup 1 (a - algebraMap k F (φ.τ.symm c)) := by
    intro c
    have hs : φ.σ a - algebraMap k F' c = φ.σ (a - algebraMap k F (φ.τ.symm c)) := by
      rw [map_sub, φ.comm, RingEquiv.apply_symm_apply]
    rw [hs, map_is_root_iff]
  unfold valuation_subring_data_reduced_basis_valuation.val
  by_cases h : ∃ c : k, P.upper_tail_sup 1 (a - algebraMap k F c)
  · have h' : ∃ c : k, (P.map_3 φ).upper_tail_sup 1 (φ.σ a - algebraMap k F' c) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨φ.τ c, (hcong _).mpr (by simpa using hc)⟩
    rw [dite_eq_left h, dite_eq_left h',
      root_multiplicity_one_unique hM hA hC P (Classical.choose_spec h) ((hcong _).mp (Classical.choose_spec h'))]
    simp
  · have h' : ¬∃ c : k, (P.map_3 φ).upper_tail_sup 1 (φ.σ a - algebraMap k F' c) :=
      fun ⟨c, hc⟩ => h ⟨_, (hcong c).mp hc⟩
    rw [dite_eq_right h, dite_eq_right h', map_zero]

end valuation_subring_polynomial_map

theorem implication_chain_e_main_result : implication_chain_e_reduced_basis_valuation := by
  intro hM hA hC _ k F F' _ _ _ _ _ _ φ P f
  exact ⟨valuation_subring_polynomial_map.map_vcoeff_commutes φ P f, valuation_subring_polynomial_map.map_val_commutes_with_tau hM hA hC φ P f⟩

end bounded_height_framework.reduced_basis_valuation
