module
public import Proofs.perm_polynomial_valuation
public import Proofs.theta_integrality_sl2z
public import Proofs.sl2z_theta_modular_action
public import Proofs.stabilizer_generators
import Proofs.sl2z_modular_forms
import Proofs.modular_form_congruence
import Proofs.approximation_pair_construction
import Proofs.symmetric_function_factorization
import Proofs.matrix_factorization_finite
import Proofs.q_expansion_conjecture
import Proofs.j_invariant_conjunction
import Proofs.j_invariant_surjectivity
import Proofs.eisenstein_j_invariant_values
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section correlation_vanishing_condition

private theorem symmetric_function_factorization_j_invariant_torsion : symmetric_function_factorization_valuation_height_bounds_5 :=
  symmetric_function_factorization_from_q_expansion single_function_q_expansion_conjecture_valuation_height_bounds_5_2

private theorem j_equals_analytic_j_j_invariant_torsion : j_equals_analytic_j_valuation_height_bounds_5 := conjunction_of_four_results.2.2.2

private lemma sl2z_map_mul_mod_p {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma sl2z_inv_map_mul_mod_p {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← sl2z_map_mul_mod_p, mul_inv_cancel]
  simp

private lemma sl2z_map_mul_inv_mod_p {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← sl2z_map_mul_mod_p, inv_mul_cancel]
  simp

private lemma sl2_zmodp_mulVec_preserves_nonzero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ b ≠ 0 := by
  intro h
  apply hb
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, sl2z_map_mul_inv_mod_p, one_mulVec, mulVec_zero] using this

private lemma equivariant_function_sl2_action (k : Fin 3) {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 2 → ZMod p) (τ : ℍ) :
    scaled_weierstrass_triple k p b (g • τ) = scaled_weierstrass_triple k p ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ := by
  have h := theta_function_sl2z_invariance k p g ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ
  rwa [mulVec_mulVec, sl2z_inv_map_mul_mod_p, one_mulVec] at h

end correlation_vanishing_condition

section section_ctx_5

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma w_nonneg_iff_valuation_le_one (x : L) : 0 ≤ valuation_log_at w x ↔ w.valuation L x ≤ 1 := by
  unfold valuation_log_at
  by_cases hx : w.valuation L x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma w_pos_iff_valuation_lt_one {x : L} (hx : x ≠ 0) : 0 < valuation_log_at w x ↔ w.valuation L x < 1 := by
  have kernel_nonzero : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valuation_log_at
  rw [neg_pos, WithZero.log_lt_iff_lt_exp kernel_nonzero, WithZero.exp_zero]

private lemma with_zero_mult_eq_one_imp_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_of_naturals_bounded (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (n : 𝓞 L)

theorem valuation_two_three_p_eq_one {p : ℕ} (hp : p ≠ 0) (h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have kernel_nonzero : w.valuation L (6 * p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp))
  have reduction_coordinate_height_dichotomy : w.valuation L (6 * p : L) = 1 := by
    unfold valuation_log_at at h_j_pow_eq_w_pow
    rw [← WithZero.exp_log kernel_nonzero, neg_eq_zero.1 h_j_pow_eq_w_pow, WithZero.exp_zero]
  have h2 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast valuation_of_naturals_bounded w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast valuation_of_naturals_bounded w 3
  have h_positivity_bound : w.valuation L (3 * p : L) ≤ 1 := by exact_mod_cast valuation_of_naturals_bounded w (3 * p)
  have h2' : w.valuation L (2 : L) = 1 :=
    with_zero_mult_eq_one_imp_eq_one h2 h_positivity_bound (by rw [← map_mul, show (2 : L) * (3 * p) = 6 * p by ring, reduction_coordinate_height_dichotomy])
  have valuation_three_p : w.valuation L (3 * p : L) = 1 :=
    with_zero_mult_eq_one_imp_eq_one h_positivity_bound h2 (by rw [← map_mul, show (3 * p : L) * 2 = 6 * p by ring, reduction_coordinate_height_dichotomy])
  rw [map_mul] at valuation_three_p
  exact ⟨h2', with_zero_mult_eq_one_imp_eq_one h3 (valuation_of_naturals_bounded w p) valuation_three_p,
    with_zero_mult_eq_one_imp_eq_one (valuation_of_naturals_bounded w p) h3 (by rw [mul_comm]; exact valuation_three_p)⟩

end section_ctx_5

theorem cyclotomic_in_valuation_ring {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    cyclotomic_subring p ≤ (w.valuation L).integer.map ι := by
  unfold cyclotomic_subring
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hι := hζ.map_of_injective ι.injective
  have house_pow_le_pow_house : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one house_pow_le_pow_house
  refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
  change w.valuation L (ζ ^ i) ≤ 1
  rw [map_pow]
  refine pow_le_one' (not_lt.1 fun h => ?_) _
  have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1
  exact lt_irrefl _ h1

section derivation_extension_property_derivation_valuation_extension

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v' : Valuation K ℝ≥0}

private lemma valuation_le_one_iff_j_invariant_torsion (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [group_morphism_eq_of_hom_eq x hx, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos, w_nonneg_iff_valuation_le_one]

private lemma valuation_lt_one_iff_j_invariant_torsion (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ < 1 ↔ w.valuation L x < 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [group_morphism_eq_of_hom_eq x hx, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos, w_pos_iff_valuation_lt_one w hx]

private lemma valuation_eq_one_preserved_j_invariant_torsion (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') {x : L} (hx : w.valuation L x = 1) :
    v' ⟨ι x, hK x⟩ = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [group_morphism_eq_of_hom_eq x hx0]
  simp [valuation_log_at, hx]

private lemma primitive_roots_have_bounded_valuation (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∀ z ∈ cyclotomic_subring p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (cyclotomic_in_valuation_ring (ι := ι) (w := w) hζ hz)
  exact ⟨hK y, (valuation_le_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq y).2 hy⟩

private lemma specific_elements_have_valuation_one (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') {p : ℕ} [Fact p.Prime]
    (h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0) (k : Fin 3) : v' (power_of_twelve_p k p : K) = 1 := by
  obtain ⟨h2, h3, hp⟩ := valuation_two_three_p_eq_one w (Fact.out : p.Prime).ne_zero h_j_pow_eq_w_pow
  have h12 : w.valuation L (12 : L) = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, h2, h3]
    simp
  have hm : w.valuation L (power_of_twelve_p k p : L) = 1 := by
    simp [power_of_twelve_p, h12, hp]
  have e : (power_of_twelve_p k p : K) = ⟨ι (power_of_twelve_p k p : L), hK _⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact valuation_eq_one_preserved_j_invariant_torsion group_morphism_eq_of_hom_eq hm

end derivation_extension_property_derivation_valuation_extension

variable {L : Type} [Field L] [NumberField L]

theorem existence_of_subfield_and_valuation (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), valuation_from_height_spectrum ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → modular_values_in_subfield K p c := by
  have h_tau := main_result_valuation_height_bounds_5_2 symmetric_function_factorization_j_invariant_torsion j_invariant_surjectivity
  obtain ⟨S₀, h_regulator_bound, h_special_j, h_finite_alg⟩ := finite_algebraic_set_for_special_j_values theta_function_sl2z_invariance
    theta_q_expansion_existence_instance h_tau symmetric_function_factorization_j_invariant_torsion vector_q_expansion_conjecture_valuation_height_bounds_5_2 j_equals_analytic_j_j_invariant_torsion p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, special_j_set, special_j_finite_set⟩ := finite_algebraic_set_for_special_j_values theta_function_sl2z_invariance
    theta_q_expansion_existence_instance h_tau symmetric_function_factorization_j_invariant_torsion vector_q_expansion_conjecture_valuation_height_bounds_5_2 j_equals_analytic_j_j_invariant_torsion p (c := 1728)
    (Or.inr rfl)
  have h_pair_4 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_special_j s hs, special_j_set s hs]
  obtain ⟨K, hK, v', hSK, group_morphism_eq_of_hom_eq⟩ := height_one_spectrum_valuation_existence ι w (S₀ ∪ S₁) (h_regulator_bound.union hS₁) h_pair_4
  refine ⟨K, hK, v', group_morphism_eq_of_hom_eq, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_finite_alg γ k a b).1), hSK (Set.mem_union_left _ (h_finite_alg γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (special_j_finite_set γ k a b).1),
      hSK (Set.mem_union_right _ (special_j_finite_set γ k a b).2)⟩

variable {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {j_invariant_from_period_pair : L}
  {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

theorem xi_elements_have_bounded_valuation (hζ : IsPrimitiveRoot ζ p) (h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0)
    (j_ratio_eq : ι j_invariant_from_period_pair = modular_j_invariant_ratio τ) (h_nilpotent : w.valuation L j_invariant_from_period_pair ≤ 1) (hξ : ∀ k b, ι (ξ k b) = scaled_weierstrass_triple k p b τ)
    (k : Fin 3) {b : Fin 2 → ZMod p} (hb : b ≠ 0) : w.valuation L (ξ k b) ≤ 1 := by
  obtain ⟨K, hK, v', group_morphism_eq_of_hom_eq, -⟩ := existence_of_subfield_and_valuation ι w p
  have h₁ : ∀ b, scaled_weierstrass_triple k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, scaled_weierstrass_triple k p b (g • τ) ∈ K := fun g b => by
    rw [equivariant_function_sl2_action]
    exact h₁ _
  have hj : modular_j_invariant_ratio τ ∈ K := by
    rw [← j_ratio_eq]
    exact hK _
  have fatou_component : v' ⟨_, hj⟩ ≤ 1 := by
    have e : (⟨_, hj⟩ : K) = ⟨ι j_invariant_from_period_pair, hK j_invariant_from_period_pair⟩ := Subtype.ext j_ratio_eq.symm
    rw [e]
    exact (valuation_le_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq j_invariant_from_period_pair).2 h_nilpotent
  obtain ⟨g, hg⟩ := sl2z_valuation_bound theta_function_sl2z_invariance theta_q_expansion_existence_instance symmetric_function_factorization_j_invariant_torsion k K v'
    (primitive_roots_have_bounded_valuation group_morphism_eq_of_hom_eq hζ) (specific_elements_have_valuation_one group_morphism_eq_of_hom_eq h_j_pow_eq_w_pow k) h₁ h₀ hj hj fatou_component fatou_component (by simp)
  have h := (hg _ (sl2_zmodp_mulVec_preserves_nonzero g hb)).1
  have e : (⟨_, h₀ g _⟩ : K) = ⟨ι (ξ k b), hK _⟩ :=
    Subtype.ext (by
      change scaled_weierstrass_triple k p _ (g • τ) = ι (ξ k b)
      rw [hξ]
      exact theta_function_sl2z_invariance k p g b τ)
  rw [e] at h
  exact (valuation_le_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq _).1 h

private lemma j_invariant_involution {c : ℕ} (hc : c = 0 ∨ c = 1728) : modular_j_invariant_ratio (special_point_in_upper_half_plane c) = c := by
  rcases hc with rfl | rfl
  · rw [special_point_at_zero_equals_rho, j_invariant_vanishes_at_rho, Nat.cast_zero]
  · have e : special_point_in_upper_half_plane 1728 = UpperHalfPlane.I := by simp [special_point_in_upper_half_plane]
    rw [e, equals_1728, Nat.cast_ofNat]

private lemma integral_element_has_bounded_valuation {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, h_witness_exists, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, h_witness_exists.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

theorem matrix_conjugation_in_sl2z (hp : 7 ≤ p) (hζ : IsPrimitiveRoot ζ p)
    (h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0) (j_ratio_eq : ι j_invariant_from_period_pair = modular_j_invariant_ratio τ) (hξ : ∀ k b, ι (ξ k b) = scaled_weierstrass_triple k p b τ)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (j_invariant_from_period_pair - c) < 1) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_is_pull_family_8 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) :
    ∃ g U : SL(2, ℤ), U ∈ stabilizer_generators c ∧ M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨K, hK, v', group_morphism_eq_of_hom_eq, h_subfield_val⟩ := existence_of_subfield_and_valuation ι w p
  have h_apply := h_subfield_val c hc
  set k := index_select_by_c c with hk
  set τ₀ := special_point_in_upper_half_plane c with h_tau0_nonneg
  have j_invariant_ratio_eq : modular_j_invariant_ratio τ₀ = c := j_invariant_involution hc
  have h₁ : ∀ b, scaled_weierstrass_triple k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, scaled_weierstrass_triple k p b (g • τ₀) ∈ K := fun g b => (h_apply g k b b).1
  have hj₁ : modular_j_invariant_ratio τ ∈ K := by
    rw [← j_ratio_eq]
    exact hK _
  have sieve_bound : modular_j_invariant_ratio τ₀ ∈ K := by
    rw [j_invariant_ratio_eq, ← map_natCast ι c]
    exact hK _
  have h_aeval_eq_submodule : w.valuation L (c : L) ≤ 1 := valuation_of_naturals_bounded w c
  have h_nilpotent : w.valuation L j_invariant_from_period_pair ≤ 1 := by
    have e : j_invariant_from_period_pair = (j_invariant_from_period_pair - c) + c := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hjc.le h_aeval_eq_submodule)
  have hv₁ : v' ⟨_, hj₁⟩ ≤ 1 := by
    have e : (⟨_, hj₁⟩ : K) = ⟨ι j_invariant_from_period_pair, hK j_invariant_from_period_pair⟩ := Subtype.ext j_ratio_eq.symm
    rw [e]
    exact (valuation_le_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq _).2 h_nilpotent
  have hv₀ : v' ⟨_, sieve_bound⟩ ≤ 1 := by
    have e : (⟨_, sieve_bound⟩ : K) = ⟨ι (c : L), hK _⟩ := Subtype.ext (by simp [j_invariant_ratio_eq])
    rw [e]
    exact (valuation_le_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq _).2 h_aeval_eq_submodule
  have hd : v' (⟨_, hj₁⟩ - ⟨_, sieve_bound⟩) < 1 := by
    have e : (⟨_, hj₁⟩ - ⟨_, sieve_bound⟩ : K) = ⟨ι (j_invariant_from_period_pair - c), hK _⟩ :=
      Subtype.ext (by simp [j_ratio_eq, j_invariant_ratio_eq])
    rw [e]
    exact (valuation_lt_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq _).2 hjc
  obtain ⟨g, hg⟩ := sl2z_valuation_bound theta_function_sl2z_invariance theta_q_expansion_existence_instance symmetric_function_factorization_j_invariant_torsion k K v'
    (primitive_roots_have_bounded_valuation group_morphism_eq_of_hom_eq hζ) (specific_elements_have_valuation_one group_morphism_eq_of_hom_eq h_j_pow_eq_w_pow k) h₁ h₀ hj₁ sieve_bound hv₁ hv₀ hd
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set index_type_b_index_type_construction : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with coeff_zero_ne
  have map_mul_inv_eq_one : G * index_type_b_index_type_construction = 1 := sl2z_inv_map_mul_mod_p g
  have h_mul_vec_nonzero : ∀ b, b ≠ 0 → index_type_b_index_type_construction *ᵥ b ≠ 0 := fun b hb => sl2_zmodp_mulVec_preserves_nonzero g⁻¹ hb
  have analyticity_hyp : ∀ b, scaled_weierstrass_triple k p b (g • τ₀) = scaled_weierstrass_triple k p (index_type_b_index_type_construction *ᵥ b) τ₀ :=
    fun b => equivariant_function_sl2_action k g b τ₀
  have hint : ∀ b, b ≠ 0 → w.valuation L (ξ k b) ≤ 1 := by
    intro b hb
    obtain ⟨hle, hlt⟩ := hg b hb
    have e : (⟨ι (ξ k b), hK _⟩ : K) = (⟨_, h₁ b⟩ - ⟨_, h₀ g b⟩) + ⟨_, h₀ g b⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hξ k b)
    have h1 : v' ⟨ι (ξ k b), hK _⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    exact (valuation_le_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq _).1 h1
  have h_approx_bound_7 : ∀ a, a ≠ 0 → v' (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) < 1 := by
    intro a ha
    have e : (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩ : K) = ⟨ι (ξ k (M *ᵥ a) - ξ k a), hK _⟩ :=
      Subtype.ext (by simp [hξ])
    rw [e, valuation_lt_one_iff_j_invariant_torsion group_morphism_eq_of_hom_eq]
    have := hσ _ (hint a ha)
    rwa [h_is_pull_family_8] at this
  have h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1 := by
    obtain ⟨h2, h3, h_submodule_pow_le⟩ := valuation_two_three_p_eq_one w hp0 h_j_pow_eq_w_pow
    have hw : w.valuation L ((6 * p : ℕ) : L) = 1 := by
      push_cast
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, h2, h3, h_submodule_pow_le]
      simp
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    rw [e]
    exact valuation_eq_one_preserved_j_invariant_torsion group_morphism_eq_of_hom_eq hw
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ stabilizer_generators c,
      index_type_b_index_type_construction *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (index_type_b_index_type_construction *ᵥ a) := by
    intro a ha
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨hne', m, hy⟩ := theta_distinct_and_integrality_general single_function_q_expansion_conjecture_valuation_height_bounds_5_2
      (h_mul_vec_nonzero a ha) (h_mul_vec_nonzero _ (hM a ha)) kernel_nonzero
    obtain ⟨-, h_result_2⟩ := hg a ha
    obtain ⟨-, eval_lt_exp⟩ := hg (M *ᵥ a) (hM a ha)
    rw [← analyticity_hyp, ← analyticity_hyp] at hne' hy
    set D : K := ⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₀ g a⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_discr_lt_one : v' D < 1 := by
      have e : D = (⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₁ (M *ᵥ a)⟩) +
          ((⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) + (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_approx_bound_7 a ha) h_result_2)
      rw [Valuation.map_sub_swap]
      exact eval_lt_exp
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_continuous_ext : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (scaled_weierstrass_triple k p (M *ᵥ a) (g • τ₀) - scaled_weierstrass_triple k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_card_sum_bound_2 : v' Y ≤ 1 :=
      integral_element_has_bounded_valuation v' (primitive_roots_have_bounded_valuation group_morphism_eq_of_hom_eq hζ) Y.2 (by rw [h_continuous_ext]; exact hy)
    have h_finite_union_decomp : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have complex_sign_to_zmod2 := congrArg v' h_finite_union_decomp
    rw [map_mul, map_pow, h_not_in_ideal_3, one_pow] at complex_sign_to_zmod2
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left h_card_sum_bound_2 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne complex_sign_to_zmod2
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * index_type_b_index_type_construction := by
    intro U
    rw [sl2z_map_mul_mod_p, sl2z_map_mul_mod_p]
  set μ := (stabilizer_generators c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (stabilizer_card_le_six c)
  obtain ⟨U', h_u_prime_2, hMU⟩ := matrix_factorization_finite_set_holds p μ M 1 hp hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (stabilizer_contains_identity c), by simp [ha]⟩
    · obtain ⟨U, hU, h_all_in_k0⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_all_in_k0, mulVec_mulVec, map_mul_inv_eq_one,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_u_prime_2
  exact ⟨g, U, hU, by rw [hMU, Matrix.mul_one]⟩

end valuation_height_bounds_4.entropy_structure
