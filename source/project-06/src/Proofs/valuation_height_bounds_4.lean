module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
public import Proofs.sl2_valuation_height_bounds
public import Proofs.valuation_from_norm
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private theorem valuation_linear_combination_eq_t {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x u E R : Ω} {t Λ : ℝ} (ht : 0 < t) (hx : ν x = t) (hu : ν u = 0)
    (hR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R) (hE : ((Λ : ℝ) : WithTop ℝ) ≤ ν E) (hΛ : t < Λ) :
    ν (u * x + (E + R)) = t := by
  have h_tendsto_sum : ν (u * x) = t := by rw [ν.map_mul, hu, hx, zero_add]
  have h1 : ((t : ℝ) : WithTop ℝ) < Λ := WithTop.coe_lt_coe.2 hΛ
  have h2 : ((t : ℝ) : WithTop ℝ) < ((2 * t : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.2 (by linarith)
  rw [ν.map_add_eq_of_lt_left, h_tendsto_sum]
  rw [h_tendsto_sum]
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h1 hE) (lt_of_lt_of_le h2 hR)) (ν.map_add E R)

private theorem valuation_nat_nonneg_valuation_height_bounds_5_3 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℕ) :
    0 ≤ ν (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (ν.map_add _ _)

private theorem valuation_int_nonneg_valuation_height_bounds_5 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℤ) :
    0 ≤ ν (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using valuation_nat_nonneg_valuation_height_bounds_5_3 ν m
  · simpa [ν.map_neg] using valuation_nat_nonneg_valuation_height_bounds_5_3 ν m

private theorem valuation_mul_zero_implies_factor_zero {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) {a b : K}
    (ha : 0 ≤ ν a) (hb : 0 ≤ ν b) (h : ν (a * b) = 0) : ν a = 0 := by
  rw [ν.map_mul] at h
  exact le_antisymm (calc ν a ≤ ν a + ν b := le_add_of_nonneg_right hb
    _ = 0 := h) ha

private theorem primitive_root_integral_valuation_embedding {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (ν : AddValuation L (WithTop ℝ)) :
    ∃ κ : teichmuller_ring p →+* L, (∀ z, ι (κ z) = z) ∧ ∀ z, 0 ≤ ν (κ z) := by
  have hpp : p.Prime := Fact.out
  have h_valuation_bound_12 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_valuation_bound_12
  have hle : teichmuller_ring p ≤ ι.range := by
    refine (Subring.closure_le).2 ?_
    rintro _ rfl
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have algebra_map_pow_eq_one : ∀ y : ι.range, ι (e.symm y) = y := fun y => by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => algebra_map_pow_eq_one _, fun z => ?_⟩
  have key : ∀ c (hc : c ∈ teichmuller_ring p), ∀ y : L, ι y = c → 0 ≤ ν y := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c hc =>
      intro y hy
      rw [Set.mem_singleton_iff] at hc
      have hyp : y ^ p = 1 := ι.injective (by rw [map_pow, hy, hc, h_valuation_bound_12, map_one])
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hpp.ne_zero] at hyp
        exact zero_ne_one hyp
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 hy0)
      have h := ν.map_pow y p
      rw [hyp, ν.map_one, ← hr, ← WithTop.coe_nsmul] at h
      have hr0 : p • r = 0 := by exact_mod_cast h.symm
      rw [nsmul_eq_mul, mul_eq_zero] at hr0
      rcases hr0 with h0 | h0
      · exact absurd (by exact_mod_cast h0) hpp.ne_zero
      · rw [← hr, h0]
        rfl
    | zero =>
      intro y hy
      rw [ι.injective (by rw [hy, map_zero] : ι y = ι 0), ν.map_zero]
      exact le_top
    | one =>
      intro y hy
      rw [ι.injective (by rw [hy, map_one] : ι y = ι 1), ν.map_one]
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_add, hy₁, hy₂] : ι y = ι (y₁ + y₂))]
      exact le_trans (le_min (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)) (ν.map_add _ _)
    | neg c hc ih =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc
      rw [ι.injective (by rw [hy, map_neg, hy₁] : ι y = ι (-y₁)), ν.map_neg]
      exact ih y₁ hy₁
    | mul c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_mul, hy₁, hy₂] : ι y = ι (y₁ * y₂)), ν.map_mul]
      exact add_nonneg (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)
  exact key z z.2 _ (algebra_map_pow_eq_one _)

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem valuation_compatibility_algebra_map {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (x : F) :
    valuation_log_at w (algebraMap F L x) = ramification_index_of_height_one (F := F) w * valuation_log_at v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold valuation_log_at ramification_index_of_height_one
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

theorem opaque_weierstrass_height_result
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations)
    (h_tau_2 : distinct_j_invariants_and_beta_pair) (h_intro_var_13 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (beta_divisibility : beta_difference_divisibility_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5)
    (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    [FiniteDimensional F L] [IsGalois F L] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W) ∧ -valuation_log_at v (j_invariant_variant W) < p) :
    ∃ a b : Fin 2 → ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
      (p : ℤ) * valuation_log_at w (hasse_invariant_component P.e 0 a - hasse_invariant_component P.e 0 b) =
        (p - 1) * valuation_log_at w (algebraMap F L (j_invariant_variant W)) := by
  have hpp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hpp.one_lt⟩
  have hN : 0 < ramification_index_of_height_one (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h1 : valuation_fixed_by_galois_valuation_height_bounds_5 w (1 : L ≃ₐ[F] L) := fun x _ => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨Ω, _, _, _, ν, -, hν, -⟩ := extension_valuation_sigma_invariance h1
  set ν' : AddValuation L (WithTop ℝ) := ν.comap (algebraMap L Ω) with hν'
  have h_nu_prime_eq : ∀ y, ν' y = ν (algebraMap L Ω y) := fun y => rfl
  have h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0 := by
    have h := valuation_compatibility_algebra_map hwv (6 * p : F)
    rw [map_mul, map_ofNat, map_natCast, le_self_pow_six, mul_zero] at h
    exact h
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h_not_in_ideal_3 : ν' (6 * p : L) = 0 := by
    rw [h_nu_prime_eq, hν _ (mul_ne_zero (by norm_num) hpL), h_j_pow_eq_w_pow]
    simp
  have h2 : ν' (2 : L) = 0 := by
    refine valuation_mul_zero_implies_factor_zero ν' (by exact_mod_cast valuation_nat_nonneg_valuation_height_bounds_5_3 ν' 2)
      (by exact_mod_cast valuation_nat_nonneg_valuation_height_bounds_5_3 ν' (3 * p)) ?_
    rw [← h_not_in_ideal_3]
    congr 1
    push_cast
    ring
  have h_selector_def : ν' (p : L) = 0 := by
    refine valuation_mul_zero_implies_factor_zero ν' (valuation_nat_nonneg_valuation_height_bounds_5_3 ν' p) (by exact_mod_cast valuation_nat_nonneg_valuation_height_bounds_5_3 ν' 6) ?_
    rw [← h_not_in_ideal_3]
    congr 1
    ring
  have valuation_at_zero : ν' (12 * p : L) = 0 := by
    rw [show (12 * p : L) = 2 * (6 * p) by ring, ν'.map_mul, h2, h_not_in_ideal_3, zero_add]
  obtain ⟨κ, hκ, hκν⟩ := primitive_root_integral_valuation_embedding (ι := ι) hζ ν'
  set ht_result_2 : ℂ := ZMod.stdAddChar (1 : ZMod p) with h_valuation_bound_12
  have mem_cyclotomic : ht_result_2 ∈ teichmuller_ring p := Subring.subset_closure (Set.mem_singleton _)
  set z₁ : teichmuller_ring p := ⟨ht_result_2, mem_cyclotomic⟩ with hz₁
  set η : L := κ z₁ with hη
  have h_iota_eta_eq : ι η = ht_result_2 := hκ z₁
  have h_pow_eq_one : ht_result_2 ^ p = 1 := by
    rw [h_valuation_bound_12, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_ne_one : ht_result_2 ≠ 1 := by
    rw [h_valuation_bound_12, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)
  have eta_pow_eq_scale : η ^ p = 1 := ι.injective (by rw [map_pow, h_iota_eta_eq, h_pow_eq_one, map_one])
  have eta_le_one_2 : 1 - η ≠ 0 := fun h => h_ne_one (by rw [← h_iota_eta_eq, ← sub_eq_zero.1 h, map_one])
  have hsum : ∑ k ∈ Finset.range p, η ^ k = 0 := by
    have h := mul_neg_geom_sum η p
    rw [eta_pow_eq_scale, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left eta_le_one_2
  have h_geometric_sum_eq_p : (1 - η) * ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range k, η ^ j = p := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have h_nu_eta_nonneg : 0 ≤ ν' η := hκν z₁
  have h_nu_one_minus_eta : ν' (1 - η) = 0 := by
    refine valuation_mul_zero_implies_factor_zero ν' (le_trans (le_min (by simp) h_nu_eta_nonneg) (ν'.map_sub _ _))
      ?_ (by rw [h_geometric_sum_eq_p, h_selector_def])
    refine ν'.map_le_sum fun k _ => ν'.map_le_sum fun j _ => ?_
    rw [ν'.map_pow]
    exact nsmul_nonneg h_nu_eta_nonneg j
  obtain ⟨c, hc0, hcd, hL⟩ := beta_divisibility p (by omega)
  have eq_3_x : ν' (c : L) = 0 := by
    obtain ⟨d₀, hd₀⟩ := hcd
    refine valuation_mul_zero_implies_factor_zero ν' (valuation_int_nonneg_valuation_height_bounds_5 ν' c) (valuation_int_nonneg_valuation_height_bounds_5 ν' d₀) ?_
    rw [← Int.cast_mul, ← hd₀]
    push_cast
    exact valuation_at_zero
  set t : ℝ := (ramification_index_of_height_one (F := F) w : ℝ) * ((-valuation_log_at v (j_invariant_variant W) : ℤ) : ℝ) / p with ht
  have h_t_pos : 0 < t := div_pos (mul_pos (by exact_mod_cast hN) (Int.cast_pos.2 boolean_component_weight.1))
    (by exact_mod_cast hpp.pos)
  obtain ⟨-, x, g, -, -, h_pow_le_one, hM⟩ := main_existence_result_valuation_height_bounds_5_4 det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps
    h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ hp hζ P hwv le_self_pow_six boolean_component_weight.1 ν hν κ hκ (t + 1)
  have is_unit_preserved_under_ring_map : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix M := fun M => rfl
  have h_destruct_2 : (g.1.map ((↑) : ℤ → ZMod p)) * ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) = 1 := by
    rw [is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, map_one]
  have h_rk_apply : ∀ a₀ : Fin 2 → ZMod p, (g.1.map ((↑) : ℤ → ZMod p)).mulVec
      (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a₀) = a₀ := fun a₀ => by
    rw [Matrix.mulVec_mulVec, h_destruct_2, Matrix.one_mulVec]
  have kernel_nonzero : ∀ s : ZMod p, (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![s, -1]) ≠ 0 := by
    intro s h
    have h' := h_rk_apply ![s, -1]
    rw [h, Matrix.mulVec_zero] at h'
    exact (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0)) (by simpa using (congrFun h' 1).symm)
  have hne' : ∀ s : ZMod p, (![s, -1] : Fin 2 → ZMod p) ≠ 0 := fun s h => by
    simpa using congrFun h 1
  set a := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![0, -1] with ha
  set b := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![1, -1] with hb
  obtain ⟨β, hβ, h_beta_prop⟩ := h_w_le_lift 0 p ![0, -1] (hne' 0)
  obtain ⟨β', hβ', h_witness_34⟩ := h_w_le_lift 0 p ![1, -1] (hne' 1)
  obtain ⟨l_pos, complexification_tensor_lift⟩ := hL 0 1 β β' h_beta_prop h_witness_34
  set B : ℕ → teichmuller_ring p := fun i => ⟨β i, hβ i⟩ with hB
  set B' : ℕ → teichmuller_ring p := fun i => ⟨β' i, hβ' i⟩ with hB'
  obtain ⟨D₁, obtain_extra⟩ := hM 0 a B (kernel_nonzero 0) (by rw [h_rk_apply]; exact h_beta_prop)
  obtain ⟨D₂, d_bound⟩ := hM 0 b B' (kernel_nonzero 1) (by rw [h_rk_apply]; exact h_witness_34)
  set m := max D₁ D₂ with hm
  have h_approx_condition := obtain_extra (m + 1) (by omega)
  have h_prob_indep_bound := d_bound (m + 1) (by omega)
  have hB0 : B 0 - B' 0 = 0 := by
    rw [sub_eq_zero]
    exact Subtype.ext l_pos
  have hB1 : B 1 - B' 1 = (c : teichmuller_ring p) * (1 - z₁) := by
    apply Subtype.ext
    simp only [B, B', z₁, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubringClass.coe_intCast]
    rw [complexification_tensor_lift, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rfl
  set f : ℕ → Ω := fun i => algebraMap L Ω (κ (B i - B' i)) * x ^ i with hf
  set u : Ω := algebraMap L Ω (κ (B 1 - B' 1)) with hu
  set R : Ω := ∑ i ∈ Finset.range m, f (i + 1 + 1) with hR
  have hsplit : ∑ i ∈ Finset.range (m + 1 + 1), f i = u * x + R := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f, hB0, map_zero, zero_mul, add_zero, zero_add, pow_one]
    ring
  set d : L := hasse_invariant_component P.e 0 a - hasse_invariant_component P.e 0 b with hd
  have h_wm_formula : (power_of_twelve_p 0 p : L) = 12 * p := by simp [power_of_twelve_p]
  have fiber_product_construction : algebraMap L Ω ((power_of_twelve_p 0 p : L) * d) * x ^ p =
      u * x + ((algebraMap L Ω ((power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B i)) * x ^ i) -
        (algebraMap L Ω ((power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 b) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B' i)) * x ^ i) + R) := by
    rw [← add_assoc, add_comm (u * x), add_assoc, ← hsplit]
    simp only [f, map_sub, sub_mul, Finset.sum_sub_distrib, hd, mul_sub]
    ring
  have valuation_compat : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R := by
    refine ν.map_le_sum fun i _ => ?_
    simp only [f]
    rw [ν.map_mul, ν.map_pow, h_pow_le_one, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc ((2 * t : ℝ) : WithTop ℝ) ≤ (((i + 1 + 1 : ℕ) : ℝ) * t : ℝ) := by
          refine WithTop.coe_le_coe.2 ?_
          push_cast
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (hκν _)
  have nu_map_le_sub := ν.map_le_sub h_approx_condition h_prob_indep_bound
  have nu_u_zero : ν u = 0 := by
    rw [hu, ← h_nu_prime_eq, hB1, map_mul, map_intCast, map_sub, map_one, ν'.map_mul, eq_3_x, zero_add]
    exact h_nu_one_minus_eta
  have complex_sign_to_zmod2 := valuation_linear_combination_eq_t ν h_t_pos h_pow_le_one nu_u_zero valuation_compat nu_map_le_sub (by linarith : t < t + 1)
  rw [← fiber_product_construction, ν.map_mul, ν.map_pow, h_pow_le_one, ← h_nu_prime_eq, ν'.map_mul, h_wm_formula, valuation_at_zero, zero_add] at complex_sign_to_zmod2
  have moller_character_formula : d ≠ 0 := by
    rintro h0
    rw [h0, ν'.map_zero, WithTop.top_add] at complex_sign_to_zmod2
    exact WithTop.top_ne_coe complex_sign_to_zmod2
  rw [h_nu_prime_eq, hν d moller_character_formula, ← WithTop.coe_nsmul, ← WithTop.coe_add] at complex_sign_to_zmod2
  have finrank_eq_2 : (valuation_log_at w d : ℝ) + p * t = t := by
    have := WithTop.coe_inj.1 complex_sign_to_zmod2
    rwa [nsmul_eq_mul] at this
  refine ⟨a, b, kernel_nonzero 0, kernel_nonzero 1, ?_⟩
  rw [valuation_compatibility_algebra_map hwv]
  have h_has_fderiv_2 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h3 : t * p = (ramification_index_of_height_one (F := F) w : ℝ) * ((-valuation_log_at v (j_invariant_variant W) : ℤ) : ℝ) := by
    rw [ht]
    field_simp
  have key : (p : ℝ) * (valuation_log_at w d : ℝ) =
      ((p : ℝ) - 1) * ((ramification_index_of_height_one (F := F) w : ℝ) * (valuation_log_at v (j_invariant_variant W) : ℝ)) := by
    push_cast at h3
    linear_combination (p : ℝ) * finrank_eq_2 - ((p : ℝ) - 1) * h3
  exact_mod_cast key

end valuation_height_bounds_3
