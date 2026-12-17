module
public import Proofs.bivariate_valuation_bounds
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.q_expansion_conjecture_2
public import Proofs.valuation_ramification_sum
public import Proofs.valuation_from_norm
public import Proofs.sl2_valuation_height_bounds
public import Proofs.additive_character_qparam
public import Proofs.sl2_modular_spectrum

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma std_add_char_is_primitive_root_valuation_height_bounds_5_3 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have house_pow_le_pow_house : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma cyclotomic_ring_hom_into_field {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∃ κ : cyclotomic_subring p →+* L, ∀ z, ι (κ z) = z := by
  have hι : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one (std_add_char_is_primitive_root_valuation_height_bounds_5_3 p).pow_eq_one
  have hle : cyclotomic_subring p ≤ ι.range := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hle z))

private lemma valuation_of_root_of_unity_is_zero {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_orthogonal_nilpotent)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma valuation_p_zero_implies_eta_eq_one {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ}
    (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra kernel_nonzero
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 kernel_nonzero)
  have h_cc_nonzero : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have log_height_bound : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg h_cc_nonzero j
    exact le_add_of_nonneg_left this
  have h_sum_bound_8 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν log_height_bound
  rw [h_sum_bound_8, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma valuation_cross_ratio_congruence {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ : ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z)) {p : ℕ} [Fact p.Prime]
    (hν : ν (p : Ω) = 0) {ω : Ω} (hω : IsPrimitiveRoot ω p) {x₁ x₂ : Ω} {n₁ n₂ : ℕ} {l : ℝ}
    (hx₁ : ν x₁ = ((l * n₁ : ℝ) : WithTop ℝ)) (hx₂ : ν x₂ = ((l * n₂ : ℝ) : WithTop ℝ))
    {c₁ c₂ : ZMod p} (h₁ : σ' x₁ = ω ^ c₁.val * x₁) (h₂ : σ' x₂ = ω ^ c₂.val * x₂) :
    c₁ * n₂ = c₂ * n₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have clopen_constant : x₂ ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hx₂
    exact WithTop.top_ne_coe hx₂
  have h_orthogonal_nilpotent : ω ≠ 0 := hω.ne_zero hp.ne'
  set y := x₁ ^ n₂ * (x₂ ^ n₁)⁻¹ with h_y_def_5
  have hy : ν y = 0 := by
    have x_ne_zero_x : x₁ ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hx₁
      exact WithTop.top_ne_coe hx₁
    have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ x_ne_zero_x) (inv_ne_zero (pow_ne_zero _ clopen_constant))
    have hmul : ν y + ν (x₂ ^ n₁) = ν (x₁ ^ n₂) := by
      rw [← AddValuation.map_mul, h_y_def_5, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ clopen_constant),
        mul_one]
    rw [AddValuation.map_pow, AddValuation.map_pow, hx₁, hx₂, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hmul
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
    rw [← hd, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [← hd, WithTop.coe_eq_zero]
    linear_combination hmul
  set η := ω ^ (c₁.val * n₂) * (ω ^ (c₂.val * n₁))⁻¹ with eta_def
  have h_y_exists_3 : σ' y - y = (η - 1) * y := by
    rw [h_y_def_5, eta_def, map_mul, map_inv₀, map_pow, map_pow, h₁, h₂]
    field_simp
    ring
  have hpos := hσ y (le_of_eq hy.symm)
  rw [h_y_exists_3, AddValuation.map_mul, hy, add_zero] at hpos
  have eta_pow_eq_scale : η ^ p = 1 := by
    rw [eta_def, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ p, mul_comm _ p, pow_mul ω p,
      pow_mul ω p, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  have eta_le_one_2 := valuation_p_zero_implies_eta_eq_one ν hν eta_pow_eq_scale hpos
  rw [eta_def, mul_inv_eq_one₀ (pow_ne_zero _ h_orthogonal_nilpotent)] at eta_le_one_2
  have hdvd : p ∣ c₁.val * n₂ + (p - 1) * (c₂.val * n₁) := by
    have hb : c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = p * (c₂.val * n₁) := by
      calc c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = (1 + (p - 1)) * (c₂.val * n₁) := by ring
        _ = p * (c₂.val * n₁) := by rw [Nat.add_sub_cancel' hp]
    rw [← hω.pow_eq_one_iff_dvd, pow_add, eta_le_one_2, ← pow_add, hb, pow_mul, hω.pow_eq_one, one_pow]
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one] at h0
  linear_combination h0

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_p_maps_to_zero {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : lies_over_height_one w v) {p : ℕ} (hp : p ≠ 0) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) {Ω : Type}
    [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have reduction_coordinate_height_dichotomy : v.valuation F (6 * p : F) = 1 := by
    have kernel_nonzero : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold valuation_log_at at le_self_pow_six
    rw [← WithZero.exp_log kernel_nonzero, neg_eq_zero.1 le_self_pow_six, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have a6_ne_zero : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have h_selector_def : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt a6_ne_zero
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, reduction_coordinate_height_dichotomy] at this
    exact lt_irrefl _ this
  have h_deficiency_zero : valuation_log_at v (p : F) = 0 := by
    unfold valuation_log_at
    rw [h_selector_def, WithZero.log_one, neg_zero]
  have submodule_base_change : valuation_log_at w (p : L) = 0 := by
    have := valuation_compatibility_algebra_map hwv (p : F)
    rwa [map_natCast, h_deficiency_zero, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, submodule_base_change, Int.cast_zero, WithTop.coe_zero] at this

theorem main_valuation_construction_valuation_height_bounds_5
    (det_bound : theta_modular_covariance) (h_w_le_lift : theta_q_expansion_existence) (power_ineq_hy1 : theta_galois_compatibility) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : eta_ratio_q_expansion_pair) (h_intro_var_19 : symmetric_function_factorization_valuation_height_bounds_5) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_3 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : Weierstrass_cyclotomic_data F L W₁ p ι ζ)
    (P₂ : Weierstrass_cyclotomic_data F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (h₁ : 0 < -valuation_log_at v (j_invariant_variant W₁) ∧ -valuation_log_at v (j_invariant_variant W₁) < p)
    (h₂ : 0 < -valuation_log_at v (j_invariant_variant W₂) ∧ -valuation_log_at v (j_invariant_variant W₂) < p)
    (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ)
    (hM₁ : galois_action_on_torsion_valuation_height_bounds_5 P₁.e σ M₁) (hM₂ : galois_action_on_torsion_valuation_height_bounds_5 P₂.e σ M₂) (Λ : ℝ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (ν : AddValuation Ω (WithTop ℝ))
      (κ : cyclotomic_subring p →+* Ω) (x₁ x₂ : Ω) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
      (ε₁ ε₂ r₁ r₂ : ZMod p) (D₀ : ℕ),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ)) ∧
      (∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) ∧
      ν x₁ = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      ν x₂ = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      g₁.det = 1 ∧ g₂.det = 1 ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹) ∧ M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹) ∧
      r₁ * ((-valuation_log_at v (j_invariant_variant W₂) : ℤ) : ZMod p) = r₂ * ((-valuation_log_at v (j_invariant_variant W₁) : ℤ) : ZMod p) ∧
      ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          truncated_bilinear_form_valuation_height_bounds_5 κ (fun a b => ∑ i, ∑ i', m (g₂⁻¹ * ψ * g₁) i i' * β i a * β i' b)
            x₁ x₂ D) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨κ, hκ⟩ := cyclotomic_ring_hom_into_field (ι := ι) hζ
  obtain ⟨Ω, _, _, _, ν, σ', hν, h_valuation_prop_2, card_bound_5, h_cov_result_2⟩ := extension_valuation_sigma_invariance hσ
  obtain ⟨Λ₁, h_lambda1⟩ := main_modular_result det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_19 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset
    h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_3 hΔ₁ hp hζ P₁ hwv le_self_pow_six h₁ σ hσ M₁ hM₁ ν hν σ' h_valuation_prop_2 card_bound_5 κ hκ
  obtain ⟨Λ₂, def_x⟩ := main_modular_result det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_19 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset
    h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_3 delta_ne_zero hp hζ P₂ hwv le_self_pow_six h₂ σ hσ M₂ hM₂ ν hν σ' h_valuation_prop_2 card_bound_5 κ hκ
  obtain ⟨inv_m2_le_inv, h_height_spectrum⟩ := main_theorem_height_one_spectrum det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_19 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset
    h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_3 hΔ₁ delta_ne_zero hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv le_self_pow_six h₁ h₂ ν hν κ hκ Λ
  set Λ' := max Λ₁ (max Λ₂ inv_m2_le_inv) with h_lambda_nonneg_3
  obtain ⟨q₁, x₁, g₁, hq₁, h_g1_property, hx₁, hm₁⟩ := main_existence_theorem_valuation_height_bounds_5_4 det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_19 h_jacobian_comp
    h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_3 hΔ₁ hp hζ P₁ hwv le_self_pow_six h₁ ν hν κ hκ Λ'
  obtain ⟨q₂, x₂, g₂, hq₂, existence_property, hx₂, hm₂⟩ := main_existence_theorem_valuation_height_bounds_5_4 det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_19 h_jacobian_comp
    h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_3 delta_ne_zero hp hζ P₂ hwv le_self_pow_six h₂ ν hν κ hκ Λ'
  obtain ⟨ε₁, c₁, hε₁, bound_c, obtain_last_component_2⟩ := h_lambda1 q₁ x₁ g₁ hq₁ h_g1_property (hm₁.mono (le_max_left _ _))
  obtain ⟨ε₂, c₂, hε₂, h_c_bound_3, obtain_last⟩ := def_x q₂ x₂ g₂ hq₂ existence_property
    (hm₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨D₀, hD⟩ := h_height_spectrum x₁ x₂ g₁ g₂ hx₁ hx₂
    (hm₁.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with h_g1_def
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with h_eq_map
  have det_bound_divisibility : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    intro g
    have h := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h
    exact h.symm
  have hu₁ : IsUnit G₁.det := by rw [det_bound_divisibility g₁]; exact isUnit_one
  have hu₂ : IsUnit G₂.det := by rw [det_bound_divisibility g₂]; exact isUnit_one
  have hinv : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p))⁻¹.det = 1 := by
    intro g
    rw [Matrix.det_nonsing_inv, det_bound_divisibility g, Ring.inverse_one]
  set ω : Ω := algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩)
    with h_with_ctx
  have h_orthogonal_nilpotent_2 : IsPrimitiveRoot (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι) (by rw [hκ]; exact std_add_char_is_primitive_root_valuation_height_bounds_5_3 p)
      ι.injective
  have hω : IsPrimitiveRoot ω p := h_orthogonal_nilpotent_2.map_of_injective (algebraMap L Ω).injective
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hl : ∀ k : ℕ, (((ramification_index_of_height_one (F := F) w : ℝ) * ((k : ℤ) : ℝ) / p : ℝ) : WithTop ℝ) =
      (((ramification_index_of_height_one (F := F) w / p : ℝ) * k : ℝ) : WithTop ℝ) := by
    intro k
    congr 1
    push_cast
    ring
  have h_x1_prop := hx₁
  have hx₂' := hx₂
  rw [hn₁, hl] at h_x1_prop
  rw [hn₂, hl] at hx₂'
  have hc := valuation_cross_ratio_congruence ν σ' h_cov_result_2 (valuation_p_maps_to_zero hwv hpP.ne_zero le_self_pow_six ν hν) hω
    h_x1_prop hx₂' bound_c h_c_bound_3
  have hκν : ∀ z, (0 : WithTop ℝ) ≤ ν (((algebraMap L Ω).comp κ) z) := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact le_of_eq (valuation_of_root_of_unity_is_zero ν hp0 hω.pow_eq_one).symm
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : cyclotomic_subring p) = 0 := rfl
      rw [h, map_zero, AddValuation.map_zero]
      exact le_top
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : cyclotomic_subring p) = 1 := rfl
      rw [h, map_one, AddValuation.map_one]
    | add x y hx hy ihx ihy =>
      have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : cyclotomic_subring p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add]
      exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
    | neg x hx ih =>
      have h : (⟨-x, Subring.neg_mem _ hx⟩ : cyclotomic_subring p) = -⟨x, hx⟩ := rfl
      rw [h, map_neg, AddValuation.map_neg]
      exact ih
    | mul x y hx hy ihx ihy =>
      have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : cyclotomic_subring p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [h, map_mul, AddValuation.map_mul]
      exact add_nonneg ihx ihy
  refine ⟨Ω, inferInstance, inferInstance, ν, (algebraMap L Ω).comp κ, x₁, x₂, G₁⁻¹, G₂⁻¹, ε₁, ε₂,
    c₁, c₂, D₀, hν, hκν, hx₁, hx₂, hinv g₁, hinv g₂, hε₁, hε₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv G₁ hu₁]
    exact obtain_last_component_2
  · rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact obtain_last
  · rw [hn₁, hn₂]
    push_cast
    linear_combination -hc
  · intro D hD'
    rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact hD D hD'

end valuation_height_bounds_4
