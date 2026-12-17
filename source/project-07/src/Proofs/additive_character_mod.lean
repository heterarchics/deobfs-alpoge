module
public import Proofs.valuation_approximation_mono
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
public import Proofs.valuation_ramification_sum
import Proofs.lattice_equiv_j_invariant

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma stdAddChar_is_primitive_root (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have house_pow_le_pow_house : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma add_valuation_root_of_unity_zero {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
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

private lemma add_valuation_p_torsion_trivial {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra kernel_nonzero
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 kernel_nonzero)
  have h_cc_nonzero : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have log_height_bound_2 : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg h_cc_nonzero j
    exact le_add_of_nonneg_left this
  have h_sum_bound_9 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν log_height_bound_2
  rw [h_sum_bound_9, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma qParam_T_action_scales_by_char (p : ℕ) [NeZero p] (m : ℕ) (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T ^ (m : ℤ) • τ : ℍ) : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ m * Function.Periodic.qParam p τ := by
  rw [ModularGroup.coe_T_zpow_smul_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Function.Periodic.qParam,
    Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma modular_transform_beta_shift {p : ℕ} [NeZero p] {f f' : ℍ → ℂ} {β γ : ℕ → ℂ} (m : ℕ)
    (hf : qparam_expansion_property p p f β) (hf' : qparam_expansion_property p p f' γ)
    (he : ∀ τ, f' τ = f (ModularGroup.T ^ (m : ℤ) • τ)) :
    qparam_expansion_property p p f' (fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (m * n)) := by
  refine ⟨hf'.1, fun τ => ?_⟩
  have h := hf.2 (ModularGroup.T ^ (m : ℤ) • τ)
  rw [qParam_T_action_scales_by_char, ← he] at h
  have hp1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  convert h using 1
  · funext n
    beta_reduce
    rw [mul_pow, pow_mul]
    ring
  · rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hp1, one_pow, one_mul]

private lemma SL2Z_reduction_mod_p_multiplicative {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma affine_point_map_x_coord_valuation_height_bounds_5_3 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma sigma_commutes_with_matrix_eval {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : galois_action_on_torsion_valuation_height_bounds_5 e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (hasse_invariant_component e k a) = hasse_invariant_component e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, affine_point_map_x_coord_valuation_height_bounds_5_3]
  fin_cases k <;>
    simp [hasse_invariant_component, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

private lemma tau_equals_j_invariant_valuation_height_bounds_5 (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : Weierstrass_cyclotomic_data F L W p ι ζ) :
    modular_j_invariant_ratio P.τ = ι (algebraMap F L (j_invariant_variant W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have delta_ne_zero_4 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [j_invariant_equality_for_weierstrass_curve left_kernel_of_one_minus_eps _ delta_ne_zero_4 Λ hΛ P.τ hτ]
  simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_of_prime_is_zero {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) {p : ℕ} (hp : p ≠ 0)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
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


theorem weierstrass_sigma_action
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W) ∧ -valuation_log_at v (j_invariant_variant W) < p)
    (σ : L ≃ₐ[F] L) (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : galois_action_on_torsion_valuation_height_bounds_5 P.e σ M) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ' : ∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (card_bound_6 : ∀ z, ν (σ' z) = ν z) (κ : cyclotomic_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) :
    ∃ Λ : ℝ, ∀ (q : F) (x : Ω) (g : SL(2, ℤ)), valuation_log_at v q = -valuation_log_at v (j_invariant_variant W) →
      x ^ p = algebraMap L Ω (algebraMap F L q) → valuation_approximation_condition_valuation_height_bounds_5_3 P.e ν κ x g Λ →
      ∃ ε r : ZMod p, (ε = 1 ∨ ε = -1) ∧
        σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) ^
          (-r).val * x ∧
        M = ε • ((g.1.map ((↑) : ℤ → ZMod p))⁻¹ * !![1, r; 0, 1] * g.1.map ((↑) : ℤ → ZMod p)) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨g_at_base, hg0⟩ : ∃ g_at_base : cyclotomic_subring p,
      g_at_base = ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ := ⟨_, rfl⟩
  obtain ⟨h_z_eq_kappa, h_mem_l⟩ : ∃ z : L, z = κ g_at_base := ⟨_, rfl⟩
  have h_prim_root : IsPrimitiveRoot h_z_eq_kappa p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι)
      (by rw [h_mem_l, hκ, hg0]; exact stdAddChar_is_primitive_root p) ι.injective
  have hω : IsPrimitiveRoot (algebraMap L Ω h_z_eq_kappa) p :=
    h_prim_root.map_of_injective (algebraMap L Ω).injective
  have h_orthogonal_nilpotent : algebraMap L Ω h_z_eq_kappa ≠ 0 := hω.ne_zero hpP.ne_zero
  have rpow_nonneg_bound : ν (p : Ω) = 0 := valuation_of_prime_is_zero hwv hpP.ne_zero le_self_pow_six ν hν
  have h_sigma_fixes_zeta : σ h_z_eq_kappa = h_z_eq_kappa := by
    have hle : w.valuation L h_z_eq_kappa ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : w.valuation L h_z_eq_kappa ^ p = 1 := by rw [← map_pow, h_prim_root.pow_eq_one, map_one]
      exact (one_lt_pow₀ h hpP.ne_zero).ne' h2
    by_contra kernel_nonzero
    have moller_character_formula : σ h_z_eq_kappa - h_z_eq_kappa ≠ 0 := sub_ne_zero.2 kernel_nonzero
    have hpos : 0 < ν (algebraMap L Ω (σ h_z_eq_kappa - h_z_eq_kappa)) := by
      have cons_le_sum_pairs : w.valuation L (σ h_z_eq_kappa - h_z_eq_kappa) ≠ 0 := (Valuation.ne_zero_iff _).2 moller_character_formula
      have hl : WithZero.log (w.valuation L (σ h_z_eq_kappa - h_z_eq_kappa)) < 0 := by
        rw [WithZero.log_lt_iff_lt_exp cons_le_sum_pairs, WithZero.exp_zero]
        exact hσ h_z_eq_kappa hle
      have ho : (0 : ℝ) < (valuation_log_at w (σ h_z_eq_kappa - h_z_eq_kappa) : ℝ) := by
        unfold valuation_log_at
        exact_mod_cast (by omega : (0 : ℤ) < -WithZero.log (w.valuation L (σ h_z_eq_kappa - h_z_eq_kappa)))
      rw [hν _ moller_character_formula]
      exact WithTop.coe_pos.2 ho
    have hpq_result : (σ h_z_eq_kappa) ^ p = 1 := by rw [← map_pow, h_prim_root.pow_eq_one, map_one]
    have hη : algebraMap L Ω (σ h_z_eq_kappa) * (algebraMap L Ω h_z_eq_kappa)⁻¹ = 1 := by
      refine add_valuation_p_torsion_trivial ν rpow_nonneg_bound ?_ ?_
      · rw [mul_pow, ← map_pow, hpq_result, map_one, inv_pow, hω.pow_eq_one, inv_one, mul_one]
      · have e : algebraMap L Ω (σ h_z_eq_kappa) * (algebraMap L Ω h_z_eq_kappa)⁻¹ - 1 =
            algebraMap L Ω (σ h_z_eq_kappa - h_z_eq_kappa) * (algebraMap L Ω h_z_eq_kappa)⁻¹ := by
          rw [map_sub, sub_mul, mul_inv_cancel₀ h_orthogonal_nilpotent]
        rw [e, AddValuation.map_mul, AddValuation.map_inv,
          add_valuation_root_of_unity_zero ν hp0 hω.pow_eq_one, neg_zero, add_zero]
        exact hpos
    rw [mul_inv_eq_one₀ h_orthogonal_nilpotent] at hη
    exact kernel_nonzero ((algebraMap L Ω).injective hη)
  have h_kappa_bound : ∀ z, σ (κ z) = κ z := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [h_mem_l, hg0] at h_sigma_fixes_zeta
      exact h_sigma_fixes_zeta
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : cyclotomic_subring p) = 0 := rfl
      rw [h, map_zero, map_zero]
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : cyclotomic_subring p) = 1 := rfl
      rw [h, map_one, map_one]
    | add y y' hy hy' ih ih' =>
      have h : (⟨y + y', Subring.add_mem _ hy hy'⟩ : cyclotomic_subring p) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
      rw [h, map_add, map_add, ih, ih']
    | neg y hy ih =>
      have h : (⟨-y, Subring.neg_mem _ hy⟩ : cyclotomic_subring p) = -⟨y, hy⟩ := rfl
      rw [h, map_neg, map_neg, ih]
    | mul y y' hy hy' ih ih' =>
      have h : (⟨y * y', Subring.mul_mem _ hy hy'⟩ : cyclotomic_subring p) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
      rw [h, map_mul, map_mul, ih, ih']
  have j_squared_eq_neg_one : j_invariant_variant W ≠ 0 := by
    intro h
    have h1 := boolean_component_weight.1
    rw [h] at h1
    simp [valuation_log_at] at h1
  have j_not_1728 : j_invariant_variant W ≠ 1728 := by
    intro h
    have h1 := boolean_component_weight.1
    rw [h] at h1
    have hle : v.valuation F (1728 : F) ≤ 1 := by
      exact_mod_cast v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F)
    have kernel_nonzero : v.valuation F (1728 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)
    have hl : WithZero.log (v.valuation F (1728 : F)) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp kernel_nonzero, WithZero.exp_zero]
    unfold valuation_log_at at h1
    omega
  have j_ratio_eq := tau_equals_j_invariant_valuation_height_bounds_5 left_kernel_of_one_minus_eps hΔ P
  have hj0 : modular_j_invariant_ratio P.τ ≠ 0 := by
    rw [j_ratio_eq]
    intro h
    exact j_squared_eq_neg_one ((map_eq_zero _).1 ((map_eq_zero _).1 h))
  have h_j_not_1728 : modular_j_invariant_ratio P.τ ≠ 1728 := by
    rw [j_ratio_eq]
    intro h
    apply j_not_1728
    apply (ι.comp (algebraMap F L)).injective
    simp only [RingHom.comp_apply, map_ofNat]
    exact h
  have hL := left_kernel_of_one_minus_eps P.τ
  have hD0 : discriminant_j_invariant P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, j_invariant_ratio, h, div_zero]
  have h_eisenstein_ne_zero : eisenstein_g2_scaled P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, j_invariant_ratio, h]
    simp
  have h_eisenstein_ne_zero_2 : eisenstein_g3_scaled P.τ ≠ 0 := by
    intro h
    apply h_j_not_1728
    have e : discriminant_j_invariant P.τ = eisenstein_g2_scaled P.τ ^ 3 / 1728 := by
      rw [discriminant_j_invariant, h]
      ring
    rw [← hL, j_invariant_ratio, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_eisenstein_ne_zero)]
  have hX : ∀ b b', scaled_weierstrass_triple 0 p b P.τ = scaled_weierstrass_triple 0 p b' P.τ →
      weierstrass_p_at_lattice_point p b P.τ = weierstrass_p_at_lattice_point p b' P.τ := by
    intro b b' h
    simp only [scaled_weierstrass_triple] at h
    have hc : eisenstein_g2_scaled P.τ * eisenstein_g3_scaled P.τ / discriminant_j_invariant P.τ ≠ 0 :=
      div_ne_zero (mul_ne_zero h_eisenstein_ne_zero h_eisenstein_ne_zero_2) hD0
    refine mul_left_cancel₀ hc ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact h
  have h_nonzero_conductor : (power_of_twelve_p 0 p : L) ≠ 0 := Nat.cast_ne_zero.2 (by unfold power_of_twelve_p; positivity)
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ZMod p) → L,
      V = fun b => (power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun b : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => valuation_log_at w (V b.1 - V b.2))).bddAbove
  have b_le_g_sub_u : ∀ b b', valuation_log_at w (V b - V b') ≤ B := fun b b' => hB ⟨(b, b'), rfl⟩
  refine ⟨(B : ℝ) + ((ramification_index_of_height_one (F := F) w * (-valuation_log_at v (j_invariant_variant W)) : ℤ) : ℝ) + 1, ?_⟩
  intro q x g hq hxp hm
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    have h1 := boolean_component_weight.1
    rw [← hq] at h1
    simp [valuation_log_at] at h1
  have h_q_ne_zero : algebraMap F L q ≠ 0 := (map_ne_zero _).2 zero_character_bounded_denominator
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hxp
    exact h_q_ne_zero ((algebraMap L Ω).injective (by rw [← hxp, map_zero]))
  have h_pow_le_one : ν (x ^ p) = ((valuation_log_at w (algebraMap F L q) : ℝ) : WithTop ℝ) := by
    rw [hxp, hν _ h_q_ne_zero]
  have h_order_ge_one : valuation_log_at w (algebraMap F L q) = ramification_index_of_height_one (F := F) w * (-valuation_log_at v (j_invariant_variant W)) := by
    rw [valuation_compatibility_algebra_map hwv, hq]
  have h_sigma_ratio : (σ' x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hxp, hσ', AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 h_q_ne_zero
  obtain ⟨i, hip, hi⟩ := hω.eq_pow_of_pow_eq_one h_sigma_ratio
  have h_val_ge_one : σ' x = algebraMap L Ω h_z_eq_kappa ^ i * x := by rw [hi, div_mul_cancel₀ _ hx0]
  have h_s_c_ne_zero : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hip
  have map_mul_inv_eq_one : g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
    rw [← SL2Z_reduction_mod_p_multiplicative, mul_inv_cancel]
    simp
  have h_inv_mul_self : (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
    rw [← SL2Z_reduction_mod_p_multiplicative, inv_mul_cancel]
    simp
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set index_type_b_index_type_construction := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with coeff_zero_ne
  obtain ⟨t', ht'⟩ : ∃ t' : Matrix (Fin 2) (Fin 2) (ZMod p), t' = !![1, -(i : ZMod p); 0, 1] :=
    ⟨_, rfl⟩
  set Ti := (ModularGroup.T ^ (i : ℤ)).1.map ((↑) : ℤ → ZMod p) with hTi
  have h_tendsto_2 : Ti * t' = 1 := by
    rw [hTi, ModularGroup.coe_T_zpow, ht']
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have g_injective : ∀ b, b ≠ 0 → G *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    rw [← one_mulVec b, ← h_inv_mul_self, ← mulVec_mulVec, h, mulVec_zero]
  have analytic_at_m : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.e_injective_3
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have bounded_dep_constant : ∀ a, a ≠ 0 →
      M *ᵥ a = index_type_b_index_type_construction *ᵥ (t' *ᵥ (G *ᵥ a)) ∨ M *ᵥ a = -(index_type_b_index_type_construction *ᵥ (t' *ᵥ (G *ᵥ a))) := by
    intro a ha
    obtain ⟨a', ha'⟩ : ∃ a', a' = index_type_b_index_type_construction *ᵥ (t' *ᵥ (G *ᵥ a)) := ⟨_, rfl⟩
    rw [← ha']
    have h_g_monotone : G *ᵥ a' = t' *ᵥ (G *ᵥ a) := by rw [ha', mulVec_mulVec, map_mul_inv_eq_one, one_mulVec]
    have w_analytic_at : G *ᵥ a = Ti *ᵥ (G *ᵥ a') := by rw [h_g_monotone, mulVec_mulVec, h_tendsto_2, one_mulVec]
    have h_a_ne_zero : a' ≠ 0 := by
      intro h0
      apply g_injective a ha
      rw [w_analytic_at, h0, mulVec_zero, mulVec_zero]
    obtain ⟨β, h_beta_bound_2, hβ⟩ := h_w_le_lift 0 p (G *ᵥ a) (g_injective a ha)
    obtain ⟨γ, -, hγ⟩ := h_w_le_lift 0 p (G *ᵥ a') (g_injective a' h_a_ne_zero)
    have analyticity_hyp : ∀ τ, (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p (G *ᵥ a') τ =
        (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p (G *ᵥ a) (ModularGroup.T ^ (i : ℤ) • τ) := by
      intro τ
      have h := det_bound 0 p (ModularGroup.T ^ (i : ℤ)) (G *ᵥ a') τ
      rw [← hTi, ← w_analytic_at] at h
      rw [h]
    have hβ' := modular_transform_beta_shift i hβ hγ analyticity_hyp
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ → cyclotomic_subring p, β₀ = fun j => ⟨β j, h_beta_bound_2 j⟩ := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℕ → cyclotomic_subring p, β₁ = fun j => β₀ j * g_at_base ^ (i * j) :=
      ⟨_, rfl⟩
    have h_weakly_holomorphic : qparam_expansion_property p p (fun τ => (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p (G *ᵥ a) τ)
        (fun j => (β₀ j : ℂ)) := by
      rw [hβ₀]
      exact hβ
    have h_beta1_eq : qparam_expansion_property p p (fun τ => (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p (G *ᵥ a') τ)
        (fun j => (β₁ j : ℂ)) := by
      have e : (fun j => (β₁ j : ℂ)) =
          fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (i * n) := by
        funext j
        rw [hβ₁, hβ₀, hg0]
        simp
      rw [e]
      exact hβ'
    obtain ⟨D₀, h_eventually_2⟩ := hm 0 a β₀ ha h_weakly_holomorphic
    obtain ⟨D₁, obtain_extra⟩ := hm 0 a' β₁ h_a_ne_zero h_beta1_eq
    have hE := h_eventually_2 (max D₀ D₁) (le_max_left _ _)
    have h_k_exists := obtain_extra (max D₀ D₁) (le_max_right _ _)
    obtain ⟨S, hS⟩ : ∃ S : Ω,
        S = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₀ j)) * x ^ j := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Ω,
        S' = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₁ j)) * x ^ j := ⟨_, rfl⟩
    rw [← hS] at hE
    rw [← hS'] at h_k_exists
    have h_sigma_in_s : σ' S = S' := by
      rw [hS, hS', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ', h_kappa_bound, h_val_ge_one]
      simp only [hβ₁, map_mul, map_pow, ← h_mem_l]
      ring
    have d_sigma_property : σ' (algebraMap L Ω ((power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a) * x ^ p -
        S) = algebraMap L Ω (V (M *ᵥ a)) * x ^ p - S' := by
      rw [map_sub, h_sigma_in_s, map_mul, map_pow, hσ', h_val_ge_one, map_mul, map_natCast,
        sigma_commutes_with_matrix_eval hM, mul_pow, ← pow_mul, mul_comm i p, pow_mul,
        hω.pow_eq_one, one_pow, one_mul, hV]
    have e : σ' (algebraMap L Ω ((power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a) * x ^ p -
        S) - (algebraMap L Ω ((power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a') * x ^ p - S') =
        algebraMap L Ω (V (M *ᵥ a) - V a') * x ^ p := by
      rw [d_sigma_property, hV]
      simp only [map_sub]
      ring
    have exists_orthogonal_nilpotent_element := AddValuation.map_sub ν
      (σ' (algebraMap L Ω ((power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a) * x ^ p - S))
      (algebraMap L Ω ((power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a') * x ^ p - S')
    rw [card_bound_6, e] at exists_orthogonal_nilpotent_element
    have hdiff := le_trans (le_min hE h_k_exists) exists_orthogonal_nilpotent_element
    have hd : V (M *ᵥ a) - V a' = 0 := by
      by_contra hd
      rw [AddValuation.map_mul, hν _ hd, h_pow_le_one, h_order_ge_one, ← WithTop.coe_add, WithTop.coe_le_coe] at hdiff
      have h2 : ((valuation_log_at w (V (M *ᵥ a) - V a') : ℤ) : ℝ) ≤ B := by exact_mod_cast b_le_g_sub_u (M *ᵥ a) a'
      push_cast at hdiff
      linarith
    have hV0 : hasse_invariant_component P.e 0 (M *ᵥ a) = hasse_invariant_component P.e 0 a' := by
      simp only [hV, sub_eq_zero] at hd
      exact mul_left_cancel₀ h_nonzero_conductor hd
    have hw := congrArg ι hV0
    rw [hasse_invariant_matches_eisenstein hΔ P 0 (analytic_at_m a ha), hasse_invariant_matches_eisenstein hΔ P 0 h_a_ne_zero] at hw
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    exact (h_tau p (M *ᵥ a) a' (analytic_at_m a ha) h_a_ne_zero kernel_nonzero.1 kernel_nonzero.2).1 P.τ (hX _ _ hw)
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    Finset.card_le_two.trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_jacobian_comp p {1, -1} M (index_type_b_index_type_construction * t' * G) (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    · rcases bounded_dep_constant a ha with h | h
      · exact ⟨1, by simp, by rw [h, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩
      · exact ⟨-1, by simp, by rw [h, neg_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩)
  have h_inv_decomposition : G⁻¹ = index_type_b_index_type_construction := Matrix.inv_eq_left_inv h_inv_mul_self
  have hx' : σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ),
      Subring.subset_closure rfl⟩) ^ (-(-(i : ZMod p))).val * x := by
    rw [neg_neg, h_s_c_ne_zero, h_val_ge_one, h_mem_l, hg0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact ⟨1, -(i : ZMod p), Or.inl rfl, hx', by rw [hMU, one_mul, one_smul, h_inv_decomposition, ht']⟩
  · exact ⟨-1, -(i : ZMod p), Or.inr rfl, hx', by
      rw [hMU, neg_one_mul, neg_one_smul, h_inv_decomposition, ht']⟩

end valuation_height_bounds_4
