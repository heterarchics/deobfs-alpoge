module
public import Proofs.matrix_quadratic_rigidity
public import Proofs.elliptic_lattice_scaling
public import Proofs.frame_determinant
public import Proofs.root_of_unity_valuation
public import Proofs.zmod_sqrt_representative
public import Proofs.frame_valuation_bound
public import Proofs.lattice_torsion_valuation
public import Proofs.lattice_scaling_ring_hom

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem height_one_spectrum_nonneg_on_naturals (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ valuation_log_at w (n : L) := by
  unfold valuation_log_at
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

private theorem height_one_spectrum_mul_iff (w : HeightOneSpectrum (𝓞 L)) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : valuation_log_at w ((x * y : ℕ) : L) = 0 ↔ valuation_log_at w (x : L) = 0 ∧ valuation_log_at w (y : L) = 0 := by
  have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
  have hmul : valuation_log_at w ((x * y : ℕ) : L) = valuation_log_at w (x : L) + valuation_log_at w (y : L) := by
    unfold valuation_log_at
    rw [Nat.cast_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
      ((Valuation.ne_zero_iff _).2 hy'), neg_add]
  have := height_one_spectrum_nonneg_on_naturals w x
  have := height_one_spectrum_nonneg_on_naturals w y
  omega

omit [Fact p.Prime] in
private theorem height_one_spectrum_6pm_zero_decomposition (w : HeightOneSpectrum (𝓞 L)) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (h : valuation_log_at w ((6 * p * m : ℕ) : L) = 0) :
    valuation_log_at w (6 * p : L) = 0 ∧ valuation_log_at w (p : L) = 0 ∧ valuation_log_at w (m : L) = 0 := by
  obtain ⟨h₁, h₂⟩ := (height_one_spectrum_mul_iff w (by positivity) hm).1 h
  have h₃ := ((height_one_spectrum_mul_iff w (by norm_num) hp).1 h₁).2
  refine ⟨?_, h₃, h₂⟩
  simpa using h₁

private theorem coprime_small_nat_to_prime {x : ℕ} (h₀ : 0 < x) (hx : x < p) : Nat.Coprime p x :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ hx)

private theorem relation_one_reflexive (τ : ℍ) : perm_preserves_agreement_sets 1 τ τ :=
  ⟨by simp, by simp⟩

private theorem frame_ring_hom_equality (f : Frame W p L) (h_total_coeff_3 : IntermediateField.adjoin ℚ {j_invariant_variant W} = ⊤)
    (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_x_nonneg : perm_preserves_agreement_sets X₀ (f.τ a) (f.τ b))
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (deficiency_zero : valuation_log_at w (6 * p : L) = 0)
    (h_nilpotent : 0 ≤ valuation_log_at w (a (j_invariant_variant W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) {k : ZMod p} (hS : f.S s a = k • X₀.map ((↑) : ℤ → ZMod p))
    {u v : ℤ} (hu : u ≠ 0) (fatou_component : (v : ZMod p) ≠ 0) (h_val_lt_one_4 : (v : ZMod p) * k = u)
    (hw : valuation_log_at w ((6 * p * (u.natAbs ^ 2 * X₀.det.natAbs) * v.natAbs ^ 2 : ℕ) : L) = 0)
    (hsize : 24 * (u.natAbs ^ 2 * X₀.det.natAbs + v.natAbs ^ 2) < p ^ 2)
    (hcop : Nat.Coprime p (u.natAbs ^ 2 * X₀.det.natAbs * v.natAbs ^ 2)) : a = b := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact fatou_component (by simp)
  obtain ⟨Λ₁, s₁, hs₁, hc₁, hm₁, hW₁⟩ := main_modular_relation_theorem h_x_nonneg hu p
  obtain ⟨Λ₂, s₂, hs₂, hc₂, hm₂, hW₂⟩ := main_modular_relation_theorem (relation_one_reflexive (f.τ a)) hv₀ p
  have hμ₁ : determinant_over_linear_form 1 (f.τ a) = 1 := by simp [determinant_over_linear_form]
  have height_invariance_under_field_embedding : (1 : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [det_one, Int.natAbs_one, mul_one] at hc₂
  simp only [hμ₁, mul_one] at hm₂
  simp only [height_invariance_under_field_embedding, one_mulVec] at hW₂
  have h_span_eq_germ_submodule : ∀ v' : Fin 2 → ZMod p, f.S s a *ᵥ ((v : ZMod p) • v') =
      (u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v') := by
    intro v'
    rw [hS, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, h_val_lt_one_4]
  have hΛ : Λ₁.lattice = Λ₂.lattice := by
    refine lattice_equality_from_congruence f.ι w (f.τ a) (a (j_invariant_variant W)) (f.invariant a) h_nilpotent hs₁ hs₂
      (by rw [hc₁, hc₂]; exact hw) (by linarith) (by rw [hc₁, hc₂]; exact hcop)
      ![fun k' v' => f.ξ b k' ((u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v')),
        fun k' v' => f.ξ a k' ((v : ZMod p) • v')] ?_ ?_ ?_
    · intro k' v'
      simp only [Matrix.cons_val_zero]
      rw [f.eq_scaled_weierstrass, hW₁]
    · intro k' v'
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f.eq_scaled_weierstrass, hW₂]
    · intro k' v' hv'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h := frame_valuation_bound_j_invariant_torsion f w deficiency_zero s a h_nilpotent hs k' (smul_ne_zero fatou_component hv')
      rwa [hsab, h_span_eq_germ_submodule] at h
  have hμ := nonzero_j_invariant_torsion h_x_nonneg
  have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.2 hu
  have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.2 hv₀
  refine lattice_scaling_implies_ring_hom_equality f h_total_coeff_3 a b
    (div_ne_zero (mul_ne_zero hu' hμ) hv' : (u : ℂ) * determinant_over_linear_form X₀ (f.τ a) / v ≠ 0) fun z => ?_
  constructor
  · intro hz
    have h₁ : z / (u * determinant_over_linear_form X₀ (f.τ a)) ∈ Λ₁.lattice := by
      refine (hm₁ _).2 ?_
      convert hz using 1
      field_simp
    rw [hΛ] at h₁
    refine ⟨v * (z / (u * determinant_over_linear_form X₀ (f.τ a))), (hm₂ _).1 h₁, ?_⟩
    field_simp
  · rintro ⟨ω, hω, rfl⟩
    have h₁ : ω / v ∈ Λ₂.lattice := by
      refine (hm₂ _).2 ?_
      convert hω using 1
      field_simp
    rw [← hΛ] at h₁
    convert (hm₁ _).1 h₁ using 1
    field_simp

theorem frame_distinct_homomorphism_bound (f : Frame W p L) (h_total_coeff_3 : IntermediateField.adjoin ℚ {j_invariant_variant W} = ⊤)
    (hp : 1000 ≤ p)
    (a b : F →+* L) (hab : a ≠ b) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_x_nonneg : perm_preserves_agreement_sets X₀ (f.τ a) (f.τ b))
    (hn : 1000 * X₀.det < p) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p ^ 2 ∧ ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L),
      valuation_log_at w (6 * p * M : L) = 0 → 0 ≤ valuation_log_at w (a (j_invariant_variant W)) →
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → (s : L →+* L).comp a = b →
          ¬ is_scalar_matrix ((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) := by
  have hp₀ : p ≠ 0 := by omega
  have hn₀ : 0 < X₀.det := h_x_nonneg.1
  set Y := X₀.map ((↑) : ℤ → ZMod p) with hY
  have det_is_unit : Y.det = (X₀.det : ZMod p) := by
    rw [hY, show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hnp : (X₀.det : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Int.le_of_dvd hn₀ h
    linarith
  have key : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valuation_log_at w (p : L) = 0 →
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → is_scalar_matrix (Y.adjugate * f.S s a) →
      ∃ k : ZMod p, f.S s a = k • Y ∧ k ^ 2 * (X₀.det : ZMod p) = 1 := by
    rintro w s hwp hs ⟨c, hc⟩
    have det_bound_divisibility := frame_galois_det_eq_one f w hwp s a hs
    have h₁ : (X₀.det : ZMod p) • f.S s a = c • Y := by
      have h := congrArg (Y * ·) hc
      simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, det_is_unit, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    have h_intro_var_50 : f.S s a = (c * (X₀.det : ZMod p)⁻¹) • Y := by
      rw [mul_comm, ← smul_smul, ← h₁, smul_smul, inv_mul_cancel₀ hnp, one_smul]
    refine ⟨_, h_intro_var_50, ?_⟩
    rw [h_intro_var_50, Matrix.det_smul, Fintype.card_fin, det_is_unit] at det_bound_divisibility
    exact det_bound_divisibility
  set N := X₀.det.natAbs with hN
  have theta_nonvanishing : (N : ℤ) = X₀.det := Int.natAbs_of_nonneg hn₀.le
  have hN₀ : 0 < N := Int.natAbs_pos.2 hn₀.ne'
  have h_intro_37 : 1000 * N < p := by
    have : ((1000 * N : ℕ) : ℤ) < p := by push_cast; rw [theta_nonvanishing]; exact hn
    exact_mod_cast this
  by_cases hk₀ : ∃ k₀ : ZMod p, k₀ ^ 2 * (X₀.det : ZMod p) = 1
  · obtain ⟨k₀, hk₀⟩ := hk₀
    obtain ⟨u, v, cons_le_sum_pairs, hu2, global_presentation_existence_conjecture_trivial, h_val_lt_one_4⟩ := zmod_sqrt_representative k₀
    have hvp : (v : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have h₁ := Int.le_of_dvd cons_le_sum_pairs h
      have hp' : (1000 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have h_k0_ne_zero : k₀ ≠ 0 := by
      rintro rfl
      simp at hk₀
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at h_val_lt_one_4
      exact mul_ne_zero hvp h_k0_ne_zero h_val_lt_one_4
    set U := u.natAbs with hU
    set V := v.natAbs with hV
    have hU₀ : 0 < U := Int.natAbs_pos.2 hu0
    have v_bound : 0 < V := Int.natAbs_pos.2 cons_le_sum_pairs.ne'
    have threshold_bound_indexing_construction : U ^ 2 ≤ p := by
      have : ((U ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hU, Int.natAbs_sq]; exact hu2
      exact_mod_cast this
    have hV2 : V ^ 2 ≤ p := by
      have : ((V ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hV, Int.natAbs_sq]; exact global_presentation_existence_conjecture_trivial
      exact_mod_cast this
    have hUV : U * V ≤ p := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    refine ⟨N * (U * V), by positivity, by nlinarith, ?_⟩
    intro w s hw h_nilpotent hs hsab eval2_homogeneous_scaling_compatible_embedding_lifting
    have hw' : valuation_log_at w ((6 * p * (N * (U * V)) : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨deficiency_zero, hwp, h_bound_result_3⟩ := height_one_spectrum_6pm_zero_decomposition w hp₀ (by positivity) hw'
    have spectrum_mul_snd := ((height_one_spectrum_mul_iff w hN₀.ne' (by positivity)).1 h_bound_result_3).2
    obtain ⟨k, h_intro_var_50, transfer_prop_a⟩ := key w s hwp hs eval2_homogeneous_scaling_compatible_embedding_lifting
    have degree_le_x : k ^ 2 = k₀ ^ 2 := mul_right_cancel₀ hnp (transfer_prop_a.trans hk₀.symm)
    have core : ∀ u' : ℤ, u'.natAbs = U → (v : ZMod p) * k = u' → False := by
      intro u' hu' valuation_eq_2
      refine hab (frame_ring_hom_equality f h_total_coeff_3 a b h_x_nonneg w s deficiency_zero h_nilpotent hs hsab h_intro_var_50
        (u := u') (Int.natAbs_pos.1 (hu' ▸ hU₀)) hvp valuation_eq_2 ?_ ?_ ?_)
      · rw [hu', ← hN, ← hV, show 6 * p * (U ^ 2 * N) * V ^ 2 = 6 * p * (N * (U * V)) * (U * V) by ring]
        exact (height_one_spectrum_mul_iff w (by positivity) (by positivity)).2 ⟨hw', spectrum_mul_snd⟩
      · rw [hu', ← hN, ← hV]
        have h₁ : U ^ 2 * N ≤ p * N := Nat.mul_le_mul_right _ threshold_bound_indexing_construction
        nlinarith
      · rw [hu', ← hN, ← hV]
        have hUp : U < p := by nlinarith
        have h_pullback_eq : V < p := by nlinarith
        exact ((Nat.Coprime.pow_right 2 (coprime_small_nat_to_prime hU₀ hUp)).mul_right
          (coprime_small_nat_to_prime hN₀ (by omega))).mul_right
          (Nat.Coprime.pow_right 2 (coprime_small_nat_to_prime v_bound h_pullback_eq))
    rcases (Commute.all k k₀).sq_eq_sq_iff_eq_or_eq_neg.1 degree_le_x with rfl | rfl
    · exact core u rfl h_val_lt_one_4
    · exact core (-u) (Int.natAbs_neg u) (by rw [mul_neg, h_val_lt_one_4, Int.cast_neg])
  · refine ⟨N, hN₀, by nlinarith, ?_⟩
    intro w s hw h_nilpotent hs hsab eval2_homogeneous_scaling_compatible_embedding_lifting
    have hw' : valuation_log_at w ((6 * p * N : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨-, hwp, -⟩ := height_one_spectrum_6pm_zero_decomposition w hp₀ hN₀.ne' hw'
    obtain ⟨k, -, transfer_prop_a⟩ := key w s hwp hs eval2_homogeneous_scaling_compatible_embedding_lifting
    exact hk₀ ⟨k, transfer_prop_a⟩

end valuation_height_bounds_4.entropy_structure
