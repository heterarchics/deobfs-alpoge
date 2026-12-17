module
public import Proofs.modular_invariant_axioms
public import Proofs.valuation_power_of_two
public import Proofs.modular_valuation_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

noncomputable def valuation_via_embedding {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma range_restrict_field_equiv_symm_apply {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma valuation_via_embedding_eval {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    valuation_via_embedding ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
  change WithZeroMulInt.toNNReal (e := 2) two_ne_zero
    (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩)) = _
  rw [range_restrict_field_equiv_symm_apply]

private lemma zeta_is_primitive_root_mod_p (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (std_add_char_zmod p) p := by
  have house_pow_le_pow_house : ∀ l : ℕ, std_add_char_zmod p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

theorem valuation_le_one_iff_valuation_height_bounds_5 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    valuation_via_embedding ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := by
  rw [valuation_via_embedding_eval]
  exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two

theorem valuation_is_admissible {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) :
    valuation_from_height_spectrum ιM w' ιM.fieldRange ιM.mem_fieldRange_self (valuation_via_embedding ιM w') := by
  intro x hx
  rw [valuation_via_embedding_eval]
  apply NNReal.coe_injective
  rw [valuation_as_power_of_two w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]

theorem cyclotomic_integrality_criterion {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = std_add_char_zmod p) :
    (∃ ζ : M, IsPrimitiveRoot ζ p) ∧ ∃ A : Subring ℂ, (cyclotomic_subring p : Set ℂ) ⊆ A ∧
      (∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A) ∧
      ∀ z ∈ A, ∃ h : z ∈ ιM.fieldRange, valuation_via_embedding ιM w' ⟨z, h⟩ ≤ 1 := by
  obtain ⟨h_prim, h_extra_hypothesis_7⟩ := hζ
  have house_pow_le_pow_house : h_prim ^ p = 1 :=
    ιM.injective (by rw [map_pow, h_extra_hypothesis_7, (zeta_is_primitive_root_mod_p p).pow_eq_one, map_one])
  refine ⟨⟨h_prim, IsPrimitiveRoot.of_map_of_injective (f := ιM)
    (by rw [h_extra_hypothesis_7]; exact zeta_is_primitive_root_mod_p p) ιM.injective⟩,
    (valuation_via_embedding ιM w').integer.map ιM.fieldRange.subtype, ?_, ?_, ?_⟩
  · have h_v_zeta_eq_one : w'.valuation M h_prim ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, house_pow_le_pow_house, map_one])
    have hmem : std_add_char_zmod p ∈ (valuation_via_embedding ιM w').integer.map ιM.fieldRange.subtype :=
      Subring.mem_map.2 ⟨⟨ιM h_prim, ιM.mem_fieldRange_self h_prim⟩,
        (valuation_le_one_iff_valuation_height_bounds_5 ιM w' h_prim).2 h_v_zeta_eq_one, h_extra_hypothesis_7⟩
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  · intro x hx
    exact Subring.mem_map.2 ⟨⟨ιM x, ιM.mem_fieldRange_self x⟩, (valuation_le_one_iff_valuation_height_bounds_5 ιM w' x).2 hx, rfl⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩

theorem six_p_not_in_valuation_ideal {K L M : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [Field M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (h_norm_bound_12 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with reduction_coordinate_height_dichotomy | hpd
    · have := Nat.le_of_dvd (by norm_num) reduction_coordinate_height_dichotomy
      interval_cases l
      · norm_num at reduction_coordinate_height_dichotomy
      · norm_num at hl
    · exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

theorem finite_set_of_matrices_mod_p {p : ℕ} [Fact p.Prime] (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (h_x_nonneg : perm_preserves_agreement_sets X₀ τ₁ τ₂) (K₀ : ℕ)
    (h_lattice_approx_conclusion : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀)) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = K₀ ∧
      ∀ X ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧ perm_preserves_agreement_sets X τ₁ τ₂ ∧ -X ∉ s := by
  have h_x0_ne_zero_2 : X₀ ≠ 0 := by
    rintro rfl
    simp [perm_preserves_agreement_sets] at h_x_nonneg
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' h_x0_ne_zero_2
  refine ⟨(Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀, ?_, fun X hX => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  rw [Finset.mem_Icc] at hk
  refine ⟨h_lattice_approx_conclusion k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    have : (0 : ℤ) < k := by exact_mod_cast hk.1
    exact mul_pos (pow_pos this 2) h_x_nonneg.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℂ) * h_x_nonneg.2
  · rw [Finset.mem_image]
    rintro ⟨k', hk', h⟩
    rw [Finset.mem_Icc] at hk'
    have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
    rcases smul_eq_zero.1 h' with h'' | h''
    · omega
    · exact h_x0_ne_zero_2 h''

end valuation_height_bounds_4
