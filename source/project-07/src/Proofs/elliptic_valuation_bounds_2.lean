module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.valuation_ramification_sum
public import Proofs.sl2z_valuation_height_bound
public import Proofs.lattice_scaling_invariants_2
public import Proofs.modular_approximation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

section section_ctx_3

private lemma units_le_one_product_eq_one_implies_one {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  exact (mul_lt_one_of_lt_of_le hlt hb).ne h

variable {K : Type*} [Field K] (V : Valuation K ℤᵐ⁰)

private lemma valuation_bound_x12_over_delta2 {c₄ c₆ Δ X : K} (hΔ : Δ ≠ 0) (h_1728_ne_zero : V 1728 = 1)
    (hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (h₁ : V (c₄ ^ 2 * X ^ 2 / Δ) ≤ 1)
    (h₂ : V (c₆ * X ^ 3 / Δ) ≤ 1) : V (X ^ 12 / Δ ^ 2) ≤ 1 := by
  have hd : V Δ ≠ 0 := (Valuation.ne_zero_iff V).2 hΔ
  have key : ∀ y : K, V (y / Δ) ≤ 1 → V y ≤ V Δ := fun y hy =>
    calc V y = V (y / Δ) * V Δ := by rw [← map_mul, div_mul_cancel₀ _ hΔ]
      _ ≤ 1 * V Δ := mul_le_mul_left hy _
      _ = V Δ := one_mul _
  have k₁ := key _ h₁
  have k₂ := key _ h₂
  simp only [map_mul, map_pow] at k₁ k₂
  have hmax : V Δ ≤ max (V c₄ ^ 3) (V c₆ ^ 2) := by
    have h := V.map_sub (c₄ ^ 3) (c₆ ^ 2)
    rwa [← hrel, map_mul, h_1728_ne_zero, one_mul, map_pow, map_pow] at h
  set d := V Δ with d_finrank
  set x := V X with h_def_x
  have modular_difference_expression_derivative : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  have reduction_coordinate_height_dichotomy : x ^ 6 ≤ d := by
    suffices hs : d ^ 2 * x ^ 6 ≤ d ^ 2 * d by
      calc x ^ 6 = (d ^ 2)⁻¹ * (d ^ 2 * x ^ 6) := by rw [inv_mul_cancel_left₀ modular_difference_expression_derivative]
        _ ≤ (d ^ 2)⁻¹ * (d ^ 2 * d) := mul_le_mul_right hs _
        _ = d := by rw [inv_mul_cancel_left₀ modular_difference_expression_derivative]
    rcases le_max_iff.1 hmax with h | h
    · calc d ^ 2 * x ^ 6 ≤ (V c₄ ^ 3) ^ 2 * x ^ 6 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h 2) _
        _ = (V c₄ ^ 2 * x ^ 2) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ d ^ 3 := pow_le_pow_left₀ zero_le k₁ 3
        _ = d ^ 2 * d := pow_succ _ _
    · calc d ^ 2 * x ^ 6 = d * (d * x ^ 6) := by rw [pow_two, mul_assoc]
        _ ≤ d * (V c₆ ^ 2 * x ^ 6) := mul_le_mul_right (mul_le_mul_left h _) _
        _ = d * (V c₆ * x ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ d * d ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le k₂ 2) _
        _ = d ^ 2 * d := mul_comm _ _
  rw [map_div₀, map_pow, map_pow, div_eq_mul_inv, ← h_def_x, ← d_finrank]
  calc x ^ 12 * (d ^ 2)⁻¹ = (x ^ 6) ^ 2 * (d ^ 2)⁻¹ := by rw [← pow_mul]
    _ ≤ d ^ 2 * (d ^ 2)⁻¹ := mul_le_mul_left (pow_le_pow_left₀ zero_le reduction_coordinate_height_dichotomy 2) _
    _ = 1 := mul_inv_cancel₀ modular_difference_expression_derivative

private lemma valuation_bound_difference_x12_over_delta2 {A B D : K} (hA : V (A ^ 12 / D ^ 2) ≤ 1)
    (hB : V (B ^ 12 / D ^ 2) ≤ 1) : V ((A - B) ^ 12 / D ^ 2) ≤ 1 := by
  simp only [map_div₀, map_pow] at hA hB ⊢
  simp only [div_eq_mul_inv] at hA hB ⊢
  rcases le_max_iff.1 (V.map_sub A B) with h | h
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hA
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hB

end section_ctx_3

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_of_p_and_1728_at_special_place {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) :
    w.valuation L (p : L) = 1 ∧ w.valuation L (1728 : L) = 1 := by
  have hp0 : (6 * p : F) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h := valuation_compatibility_algebra_map hwv (6 * p : F)
  rw [le_self_pow_six, mul_zero] at h
  have kernel_nonzero : w.valuation L (algebraMap F L (6 * p : F)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have nonvanishing_log_representation : WithZero.log (w.valuation L (algebraMap F L (6 * p : F))) = 0 := by
    unfold valuation_log_at at h
    omega
  have h1 : w.valuation L (algebraMap F L (6 * p : F)) = 1 := by
    rw [← WithZero.exp_log kernel_nonzero, nonvanishing_log_representation]
    rfl
  rw [map_mul, map_ofNat, map_natCast, map_mul] at h1
  have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
    simpa using w.valuation_le_one (n : 𝓞 L)
  have valuation_bound_6 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast hn 6
  have reduction_coordinate_height_dichotomy : w.valuation L (6 : L) = 1 := units_le_one_product_eq_one_implies_one valuation_bound_6 (hn p) h1
  have hp : w.valuation L (p : L) = 1 :=
    units_le_one_product_eq_one_implies_one (hn p) valuation_bound_6 (by rw [mul_comm]; exact h1)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, reduction_coordinate_height_dichotomy]
  have h2 : w.valuation L (2 : L) = 1 :=
    units_le_one_product_eq_one_implies_one (by exact_mod_cast hn 2) (by exact_mod_cast hn 3) h23
  refine ⟨hp, ?_⟩
  rw [show (1728 : L) = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, reduction_coordinate_height_dichotomy, h2, one_pow,
    one_mul]

private lemma period_pair_omega2_nonzero_valuation_height_bounds_5_4 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma lattice_membership_scaling_by_omega2 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    z ∈ (period_pair_from_tau τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := period_pair_omega2_nonzero_valuation_height_bounds_5_4 Λ
  simp only [PeriodPair.mem_lattice, period_pair_from_tau, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private lemma x_coordinate_difference_image_under_embedding {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : Weierstrass_cyclotomic_data F L W p ι ζ) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ι (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) =
      eta_quotient_ratio p a b P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := period_pair_omega2_nonzero_valuation_height_bounds_5_4 Λ
  obtain ⟨homogeneous_scaling_identity, hG₂, g3_exists⟩ :=
    lattice_scaling_invariants Λ (period_pair_from_tau P.τ) Λ.ω₂ hc (lattice_membership_scaling_by_omega2 hτ)
  rw [WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have delta_ne_zero_4 : discriminant_j_invariant P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [discriminant_j_invariant, eisenstein_g2_scaled, eisenstein_g3_scaled, hG₂, g3_exists, hg₂, hg₃]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : ∀ c : Fin 2 → ZMod p, c ≠ 0 →
      weierstrass_p_at_lattice_point p c P.τ = Λ.ω₂ ^ 2 * (ι ((P.e c).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    intro c hc0
    rw [weierstrass_p_at_lattice_point, homogeneous_scaling_identity, hx c hc0, lattice_point_from_zmod_pair]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  rw [eta_quotient_ratio, hX a ha, hX b hb, delta_ne_zero_4, map_div₀, map_pow, map_pow, map_sub]
  field_simp
  ring

private lemma integral_point_approximation_in_L {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (w : HeightOneSpectrum (𝓞 L)) {y : ℂ} (hy : y ∈ cyclotomic_subring p) :
    ∃ y' : L, ι y' = y ∧ w.valuation L y' ≤ 1 := by
  have hle : cyclotomic_subring p ≤ (w.valuation L).integer.map ι := by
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
  obtain ⟨y', hy', rfl⟩ := Subring.mem_map.1 (hle hy)
  exact ⟨y', rfl, hy'⟩

variable [FiniteDimensional F L] [IsGalois F L]

theorem valuation_bound_shifted_x_coordinate
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities) (h_tau : distinct_vectors_ratio_approximation)
    (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (hj : 0 ≤ valuation_log_at v (j_invariant_variant W)) (a : Fin 2 → ZMod p) (ha : a ≠ 0) :
    w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) ≤ 1 := by
  have h₁ : w.valuation L (algebraMap F L W.c₄ ^ 2 * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 /
      algebraMap F L W.Δ) ≤ 1 :=
    height_one_spectrum_valuation_bound_valuation_height_bounds_5_2 det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv le_self_pow_six hj 1 ha
  have h₂ : w.valuation L (algebraMap F L W.c₆ * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 /
      algebraMap F L W.Δ) ≤ 1 :=
    height_one_spectrum_valuation_bound_valuation_height_bounds_5_2 det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv le_self_pow_six hj 2 ha
  have hrel : (1728 : L) * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have h := congrArg (algebraMap F L) W.c_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using h
  exact valuation_bound_x12_over_delta2 _ ((map_ne_zero _).2 hΔ)
    (valuation_of_p_and_1728_at_special_place hwv le_self_pow_six).2 hrel h₁ h₂

theorem valuation_exact_difference_x_coordinates
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities) (h_tau : distinct_vectors_ratio_approximation)
    (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (hj : 0 ≤ valuation_log_at v (j_invariant_variant W)) (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hab' : a ≠ -b) :
    w.valuation L (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  have h_selector_def := (valuation_of_p_and_1728_at_special_place hwv le_self_pow_six).1
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L := fun x =>
    ((P.e x.1).xRep 0 - (P.e x.2).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (U x) ≤ 1 := by
    intro x h₁ h₂
    have hsub : (P.e x.1).xRep 0 - (P.e x.2).xRep 0 =
        ((P.e x.1).xRep 0 + algebraMap F L W.b₂ / 12) -
          ((P.e x.2).xRep 0 + algebraMap F L W.b₂ / 12) := by ring
    simp only [U]
    rw [hsub]
    exact valuation_bound_difference_x12_over_delta2 _
      (valuation_bound_shifted_x_coordinate det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv le_self_pow_six hj _ h₁)
      (valuation_bound_shifted_x_coordinate det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv le_self_pow_six hj _ h₂)
  obtain ⟨s, k, m, c, y, map_4, hk, hs, -, hy, h_smul_eq, H_product_rule⟩ :=
    existence_of_modular_approximation h_intro_var_14 h_gen_membership p a b ha hb hab hab'
  obtain ⟨y', map_y_eq_y, h_y_prime_exists⟩ := integral_point_approximation_in_L hζ w hy
  set u : L := (∏ x ∈ s, (p : L) ^ 24 * U x) ^ k with hu
  have h_obtained_3 : ι u = c := by
    rw [← H_product_rule P.τ, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (x_coordinate_difference_image_under_embedding hΔ P (hs x hx).1 (hs x hx).2.1)
  have huy : u * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, h_obtained_3, map_y_eq_y, h_smul_eq, map_pow, map_natCast])
  have independent_on_Z : 1 ≤ w.valuation L u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) huy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, h_selector_def, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_y_prime_exists).ne h
  have hvu : w.valuation L u = (∏ x ∈ s, w.valuation L (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, h_selector_def, one_pow, one_mul]
  show w.valuation L (U (a, b)) = 1
  refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
  have hlt' : ∏ x ∈ s, w.valuation L (U x) < 1 := by
    rw [← Finset.mul_prod_erase s _ map_4]
    refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
    have hxs := hs x (Finset.mem_of_mem_erase hx)
    exact hint x hxs.1 hxs.2.1
  have h := pow_lt_one₀ zero_le hlt' hk.ne'
  rw [← hvu] at h
  exact absurd independent_on_Z (not_le.2 h)

end valuation_height_bounds_4
