import Mathlib
import Proofs.bounded_monic_evaluation
import Proofs.bounded_complex_properties_2
import Proofs.ackermann_growth_bounds_4

set_option autoImplicit false

namespace fast_growing_bounds_algebraic.M.main_hypotheses_bundle_automorphic_transfer_framework_2
open Polynomial

section val
variable {V : ValuationSubring ℂ}

theorem value_group_product_lt_one {a b : V.ValueGroup} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem integer_valuation_le_one_valuation_ring_properties_2 (n : ℤ) : V.valuation (n : ℂ) ≤ 1 := by
  have : ((n : V) : ℂ) = (n : ℂ) := by simp
  rw [← this]; exact V.valuation_le_one _

theorem coprime_integer_valuation_eq_one {p : ℕ} (hp : p.Prime) (boolean_component_weight : V.valuation (p : ℂ) < 1) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : V.valuation (n : ℂ) = 1 := by
  obtain ⟨u, w, e⟩ : IsCoprime (p : ℤ) n :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hn
  by_contra kernel_nonzero
  have hlt : V.valuation (n : ℂ) < 1 := lt_of_le_of_ne (integer_valuation_le_one_valuation_ring_properties_2 n) kernel_nonzero
  have h1 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact value_group_product_lt_one (by exact_mod_cast integer_valuation_le_one_valuation_ring_properties_2 u) boolean_component_weight
    · rw [map_mul]; exact value_group_product_lt_one (integer_valuation_le_one_valuation_ring_properties_2 w) hlt
  rw [e] at h1; simp at h1

theorem aeval_into_valuation_ring {ζ : ℂ} (hζ : ζ ∈ V) (U : ℤ[X]) : aeval ζ U ∈ V := by
  induction U using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (by simpa using intCast_mem V a) (pow_mem hζ _)

theorem aeval_valuation_le_one_valuation_ring_properties_2 {ζ : ℂ} (hζ : ζ ∈ V) (U : ℤ[X]) : V.valuation (aeval ζ U) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (aeval_into_valuation_ring hζ U)

theorem aeval_coe_complex (z : V) (U : ℤ[X]) : ((aeval z U : V) : ℂ) = aeval (z : ℂ) U := by
  induction U using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

end val

theorem divisible_by_p_if_mod_p_zero {p : ℕ} {f : ℤ[X]} (h : f.map (Int.castRingHom (ZMod p)) = 0) :
    ∃ z : ℤ[X], f = C (p : ℤ) * z := by
  have : C (p : ℤ) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) h
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

theorem squarefree_mod_p_from_bezout {p : ℕ} (hp : p.Prime) {μ A B : ℤ[X]} {N : ℤ}
    (e : μ * A + derivative μ * B = C N) (hN : ¬ (p : ℤ) ∣ N) :
    Squarefree (μ.map (Int.castRingHom (ZMod p))) := by
  haveI := Fact.mk hp
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def]
  have e' := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at e'
  have hn : (Int.castRingHom (ZMod p)) N ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hN
  have hx : C ((Int.castRingHom (ZMod p)) N)⁻¹ * C ((Int.castRingHom (ZMod p)) N) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hn, C_1]
  exact ⟨C ((Int.castRingHom (ZMod p)) N)⁻¹ * A.map (Int.castRingHom (ZMod p)),
    C ((Int.castRingHom (ZMod p)) N)⁻¹ * B.map (Int.castRingHom (ZMod p)),
    by linear_combination (C ((Int.castRingHom (ZMod p)) N)⁻¹) * e' + hx⟩

theorem exists_unit_valuation_element_valuation_ring_properties_2 {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (boolean_component_weight : V.valuation (p : ℂ) < 1) {μ : ℤ[X]} (hμ : aeval ζ μ = 0)
    (hsq : Squarefree (μ.map (Int.castRingHom (ZMod p)))) :
    ∃ h : ℤ[X], V.valuation (aeval ζ h) = 1 ∧ ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 →
      ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y := by
  have := Fact.mk hp
  let π : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))
  have h_valuation_eq_4 : ∀ f, π f = f.map (Int.castRingHom (ZMod p)) := fun _ => rfl
  have hπ : Function.Surjective π := Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  let 𝔪 : Ideal ℤ[X] :=
    { carrier := {U | V.valuation (aeval ζ U) < 1}
      add_mem' := fun {a b} ha hb => by
        show V.valuation (aeval ζ (a + b)) < 1
        rw [map_add]; exact Valuation.map_add_lt _ ha hb
      zero_mem' := by show V.valuation (aeval ζ (0 : ℤ[X])) < 1; simp
      smul_mem' := fun c x hx => by
        show V.valuation (aeval ζ (c * x)) < 1
        rw [map_mul, map_mul]; exact value_group_product_lt_one (aeval_valuation_le_one_valuation_ring_properties_2 hζ c) hx }
  have hm : ∀ U, U ∈ 𝔪 ↔ V.valuation (aeval ζ U) < 1 := fun U => Iff.rfl
  have hμm : μ ∈ 𝔪 := by rw [hm, hμ]; simp
  obtain ⟨gb, hg⟩ := (IsPrincipalIdealRing.principal (𝔪.map π)).principal
  have eval_homogeneous_division_equivalence : ∀ U ∈ 𝔪, ∃ y, π U = gb * y := fun U hU => by
    have : π U ∈ 𝔪.map π := Ideal.mem_map_of_mem π hU
    rw [hg, Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  have h_sum_bound_8 : gb ∈ 𝔪.map π := by rw [hg]; exact Submodule.mem_span_singleton_self gb
  obtain ⟨g, hgm, gap_eq⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 h_sum_bound_8
  obtain ⟨hb, h_bounded_poly⟩ := eval_homogeneous_division_equivalence μ hμm
  obtain ⟨h, rfl⟩ := hπ hb
  have kernel_nonzero : ∀ U ∈ 𝔪, π U ≠ 1 := by
    intro U hU e
    obtain ⟨z, hz⟩ := divisible_by_p_if_mod_p_zero (p := p) (f := U - 1) (by rw [Polynomial.map_sub, ← h_valuation_eq_4, e]; simp)
    have h1 : aeval ζ U - 1 = p * aeval ζ z := by
      have := congrArg (aeval ζ) hz
      simpa using this
    have : V.valuation (1 : ℂ) < 1 := by
      have e1 : (1 : ℂ) = aeval ζ U - p * aeval ζ z := by linear_combination -h1
      rw [e1]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hU ?_)
      rw [map_mul, mul_comm]; exact value_group_product_lt_one (aeval_valuation_le_one_valuation_ring_properties_2 hζ z) boolean_component_weight
    simp at this
  have h_scaled_bound_11 : h ∉ 𝔪 := by
    intro hh
    obtain ⟨k, hk⟩ := eval_homogeneous_division_equivalence h hh
    have hu : IsUnit gb := hsq gb ⟨k, by rw [← h_valuation_eq_4, h_bounded_poly, hk, mul_assoc]⟩
    obtain ⟨U, hU, e⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1
      (show (1 : (ZMod p)[X]) ∈ 𝔪.map π by
        rw [hg, Submodule.mem_span_singleton]
        exact ⟨↑(hu.unit⁻¹), by rw [smul_eq_mul]; exact hu.val_inv_mul⟩)
    exact kernel_nonzero U hU e
  have norm_le_one_2 : V.valuation (aeval ζ h) = 1 := le_antisymm (aeval_valuation_le_one_valuation_ring_properties_2 hζ h) (not_lt.1 h_scaled_bound_11)
  obtain ⟨r₀, hr₀⟩ := divisible_by_p_if_mod_p_zero (p := p) (f := μ - g * h)
    (by rw [← h_valuation_eq_4, map_sub, map_mul, gap_eq, h_bounded_poly, sub_self])
  refine ⟨h, norm_le_one_2, fun U hU => ?_⟩
  obtain ⟨yb, hy⟩ := eval_homogeneous_division_equivalence U hU
  obtain ⟨y, rfl⟩ := hπ yb
  obtain ⟨z₀, hz₀⟩ := divisible_by_p_if_mod_p_zero (p := p) (f := U - g * y)
    (by rw [← h_valuation_eq_4, map_sub, map_mul, gap_eq, hy, sub_self])
  refine ⟨z₀ * h - r₀ * y, ?_⟩
  have e1 := congrArg (aeval ζ) hr₀
  have e2 := congrArg (aeval ζ) hz₀
  simp only [map_sub, map_mul, map_natCast, map_intCast, Int.cast_natCast] at e1 e2 ⊢
  rw [hμ] at e1
  linear_combination (aeval ζ h) * e2 - (aeval ζ y) * e1


theorem integral_element_has_integer_denominator {ζ a : ℂ} (ha : a ∈ Algebra.adjoin ℚ {ζ}) :
    ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨1, one_pos, X, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, q.pos, C q.num, ?_⟩
    simp only [aeval_C, algebraMap_int_eq, eq_intCast]
    rw [eq_ratCast, Rat.cast_def]
    have : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.pos.ne'
    field_simp
    simp
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, W, hW⟩ := hx
    obtain ⟨n, hn, W', hW'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * W + C (m : ℤ) * W', ?_⟩
    simp only [map_add, map_mul, map_natCast, map_intCast, Int.cast_natCast, Nat.cast_mul]
    linear_combination (n : ℂ) * hW + (m : ℂ) * hW'
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, W, hW⟩ := hx
    obtain ⟨n, hn, W', hW'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, W * W', ?_⟩
    simp only [map_mul, Nat.cast_mul]
    rw [← hW, ← hW']; ring

theorem clear_denominator_in_valuation_ring {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (boolean_component_weight : V.valuation (p : ℂ) < 1) {h : ℤ[X]} (hh : V.valuation (aeval ζ h) = 1)
    (st : ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 → ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y)
    {a : ℂ} (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) (vars_subset_v : V.valuation a ≤ 1) :
    ∃ U D : ℤ[X], V.valuation (aeval ζ D) = 1 ∧ a * aeval ζ D = aeval ζ U := by
  obtain ⟨m, hm, W, hW⟩ := ha
  obtain ⟨k, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_coeff_zero_ne : V.valuation (p : ℂ) ≠ 0 := by simpa using hp0
  have key : ∀ k (W : ℤ[X]), V.valuation (aeval ζ W) ≤ V.valuation (p : ℂ) ^ k →
      ∃ W' : ℤ[X], aeval ζ W * aeval ζ h ^ k = (p : ℂ) ^ k * aeval ζ W' := by
    intro k
    induction k with
    | zero => intro W _; exact ⟨W, by simp⟩
    | succ k ih =>
      intro W monic_mapped
      have hpk : V.valuation (p : ℂ) ^ (k + 1) < 1 := pow_lt_one₀ zero_le boolean_component_weight (Nat.succ_ne_zero k)
      obtain ⟨Y, hY⟩ := st W (lt_of_le_of_lt monic_mapped hpk)
      have e : V.valuation (p : ℂ) * V.valuation (aeval ζ Y) = V.valuation (aeval ζ W) := by
        rw [← map_mul, ← hY, map_mul, hh, mul_one]
      have reindexed_eq : V.valuation (aeval ζ Y) ≤ V.valuation (p : ℂ) ^ k := by
        rw [pow_succ', ← e] at monic_mapped
        exact (mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 h_coeff_zero_ne)).1 monic_mapped
      obtain ⟨W', hW'⟩ := ih Y reindexed_eq
      exact ⟨W', by linear_combination (aeval ζ h) ^ k * hY + (p : ℂ) * hW'⟩
  have hs1 : V.valuation (s : ℂ) = 1 := by
    have := coprime_integer_valuation_eq_one hp boolean_component_weight (n := (s : ℤ)) (by exact_mod_cast hs)
    simpa using this
  have h_prod_bound_2 : V.valuation (aeval ζ W) ≤ V.valuation (p : ℂ) ^ k := by
    rw [← hW]; push_cast; rw [map_mul, map_mul, map_pow, hs1, mul_one]
    exact mul_le_of_le_one_right' vars_subset_v
  obtain ⟨W', hW'⟩ := key k W h_prod_bound_2
  refine ⟨W', C (s : ℤ) * h ^ k, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_natCast, map_intCast, Int.cast_natCast, hh, one_pow, mul_one]
    simpa using hs1
  · have hpk : (p : ℂ) ^ k ≠ 0 := pow_ne_zero _ hp0
    apply mul_left_cancel₀ hpk
    simp only [map_mul, map_pow, map_natCast, map_intCast, Int.cast_natCast]
    rw [← hW']
    push_cast at hW
    linear_combination (aeval ζ h) ^ k * hW

theorem divide_by_p_stays_in_ring {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (boolean_component_weight : V.valuation (p : ℂ) < 1) {h : ℤ[X]} (hh : V.valuation (aeval ζ h) = 1)
    (st : ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 → ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y)
    {a : ℂ} (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) (hlt : V.valuation a < 1) :
    a / p ∈ V := by
  obtain ⟨U, D, hD, hU⟩ := clear_denominator_in_valuation_ring hζ hp boolean_component_weight hh st ha hlt.le
  have h_witness_48 : V.valuation (aeval ζ U) < 1 := by rw [← hU, map_mul, hD, mul_one]; exact hlt
  obtain ⟨Y, hY⟩ := st U h_witness_48
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : a / p * (aeval ζ D * aeval ζ h) = aeval ζ Y := by
    rw [div_mul_eq_mul_div, div_eq_iff hp0]
    linear_combination (aeval ζ h) * hU + hY
  rw [← V.valuation_le_one_iff]
  have := congrArg V.valuation e
  rw [map_mul, map_mul, hD, hh, mul_one, mul_one] at this
  rw [this]; exact aeval_valuation_le_one_valuation_ring_properties_2 hζ Y

theorem ring_equiv_commutes_aeval (σ : ℂ ≃+* ℂ) (ζ : ℂ) (W : ℤ[X]) : σ (aeval ζ W) = aeval (σ ζ) W := by
  induction W using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

theorem fixing_zeta_fixes_integral_element {ζ : ℂ} (σ : ℂ ≃+* ℂ) (hσ : σ ζ = ζ) {a : ℂ}
    (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) : σ a = a := by
  obtain ⟨m, hm, W, hW⟩ := ha
  have : (m : ℂ) * σ a = (m : ℂ) * a := by
    have := congrArg σ hW
    rw [map_mul, map_natCast, ring_equiv_commutes_aeval, hσ] at this
    rw [this, hW]
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne') this

theorem root_uniqueness_nearby_valuation {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (boolean_component_weight : V.valuation (p : ℂ) < 1) {μ A B : ℤ[X]} {N : ℤ} (hμ : aeval ζ μ = 0)
    (e : μ * A + derivative μ * B = C N) (hN : ¬ (p : ℤ) ∣ N)
    {ζ' : ℂ} (hζ' : aeval ζ' μ = 0) (hd : V.valuation (ζ' - ζ) < 1) : ζ' = ζ := by
  by_contra kernel_nonzero
  have h_zeta_mem_3 : ζ' ∈ V := by
    have : ζ' = ζ + (ζ' - ζ) := by ring
    rw [this]; exact add_mem hζ (V.mem_of_valuation_le_one _ hd.le)
  obtain ⟨z, rfl⟩ : ∃ z : V, (z : ℂ) = ζ := ⟨⟨ζ, hζ⟩, rfl⟩
  obtain ⟨z', rfl⟩ : ∃ z' : V, (z' : ℂ) = ζ' := ⟨⟨ζ', h_zeta_mem_3⟩, rfl⟩
  have hz : aeval z μ = 0 := Subtype.ext (by rw [aeval_coe_complex]; simpa using hμ)
  have hz' : aeval z' μ = 0 := Subtype.ext (by rw [aeval_coe_complex]; simpa using hζ')
  have hne' : z' - z ≠ 0 := fun h0 => kernel_nonzero (by rw [sub_eq_zero.1 h0])
  have hr : (μ.map (algebraMap ℤ V)).IsRoot z := by rw [IsRoot, eval_map_algebraMap, hz]
  have e1 := mul_divByMonic_eq_iff_isRoot.2 hr
  have hr' : ((μ.map (algebraMap ℤ V)) /ₘ (X - C z)).IsRoot z' := by
    have : eval z' (μ.map (algebraMap ℤ V)) = 0 := by rw [eval_map_algebraMap, hz']
    rw [← e1, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left hne'
  have e2 := mul_divByMonic_eq_iff_isRoot.2 hr'
  have homogeneous_poly_deriv_at_zero : aeval z (derivative μ) = (z - z') * eval z (((μ.map (algebraMap ℤ V)) /ₘ (X - C z)) /ₘ (X - C z')) := by
    rw [← eval_map_algebraMap, ← derivative_map]
    conv_lhs => rw [← e1]
    rw [derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, add_zero]
    conv_lhs => rw [← e2]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hC : aeval (z : ℂ) (derivative μ) = ((z : ℂ) - z') *
      ((eval z (((μ.map (algebraMap ℤ V)) /ₘ (X - C z)) /ₘ (X - C z')) : V) : ℂ) := by
    rw [← aeval_coe_complex, homogeneous_poly_deriv_at_zero]; push_cast; ring
  have g_inverse_lipschitz := congrArg (aeval (z : ℂ)) e
  simp only [map_add, map_mul, hμ, zero_mul, zero_add] at g_inverse_lipschitz
  rw [aeval_C, algebraMap_int_eq, eq_intCast] at g_inverse_lipschitz
  have hlt : V.valuation (N : ℂ) < 1 := by
    rw [← g_inverse_lipschitz, hC, map_mul, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (aeval_valuation_le_one_valuation_ring_properties_2 (by exact z.2) B)) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (V.valuation_le_one _)) hd
  exact absurd (coprime_integer_valuation_eq_one hp boolean_component_weight hN) hlt.ne


theorem frobenius_like_valuation_bound {V : ValuationSubring ℂ} {r : ℕ} (hr : r.Prime) (boolean_component_weight : V.valuation (r : ℂ) < 1)
    {ζ : ℂ} (hζ : ζ ∈ V) {s : ℤ} (hs : V.valuation (ζ - s) < 1) (U : ℤ[X]) :
    V.valuation (aeval ζ U ^ r - aeval ζ U) < 1 := by
  obtain ⟨T, hT⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s) (p := U)
  have hxu : aeval ζ U - ((U.eval s : ℤ) : ℂ) = (ζ - s) * aeval ζ T := by
    have := congrArg (aeval ζ) hT
    simpa [map_sub, map_mul] using this
  have hxV : aeval ζ U ∈ V := aeval_into_valuation_ring hζ U
  have h1 : V.valuation (aeval ζ U - ((U.eval s : ℤ) : ℂ)) < 1 := by
    rw [hxu, map_mul, mul_comm]; exact value_group_product_lt_one (aeval_valuation_le_one_valuation_ring_properties_2 hζ T) hs
  have hG := geom_sum₂_mul (aeval ζ U) ((U.eval s : ℤ) : ℂ) r
  have g_not_in_ideal : (∑ i ∈ Finset.range r, aeval ζ U ^ i * ((U.eval s : ℤ) : ℂ) ^ (r - 1 - i)) ∈ V :=
    sum_mem (fun i _ => mul_mem (pow_mem hxV _) (pow_mem (intCast_mem V _) _))
  have h2 : V.valuation (aeval ζ U ^ r - ((U.eval s : ℤ) : ℂ) ^ r) < 1 := by
    rw [← hG, map_mul]; exact value_group_product_lt_one ((V.valuation_le_one_iff _).2 g_not_in_ideal) h1
  have h3 : V.valuation (((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ)) < 1 := by
    have := Fact.mk hr
    have hd : (r : ℤ) ∣ (U.eval s) ^ r - U.eval s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
    obtain ⟨k, hk⟩ := hd
    have e : ((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ) = (r : ℂ) * k := by exact_mod_cast hk
    rw [e, map_mul, mul_comm]; exact value_group_product_lt_one (integer_valuation_le_one_valuation_ring_properties_2 k) boolean_component_weight
  have e : aeval ζ U ^ r - aeval ζ U = (aeval ζ U ^ r - ((U.eval s : ℤ) : ℂ) ^ r) +
      ((((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ)) - (aeval ζ U - ((U.eval s : ℤ) : ℂ))) := by ring
  rw [e]
  exact Valuation.map_add_lt _ h2 (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 h1))

theorem frobenius_congruence_for_algebraic_element {V : ValuationSubring ℂ} {r : ℕ} (hr : r.Prime) (boolean_component_weight : V.valuation (r : ℂ) < 1)
    {ζ : ℂ} (hζ : ζ ∈ V) {s : ℤ} (hs : V.valuation (ζ - s) < 1) {a : ℂ} {U D : ℤ[X]}
    (hD : V.valuation (aeval ζ D) = 1) (hU : a * aeval ζ D = aeval ζ U) :
    V.valuation (a ^ r - a) < 1 := by
  have e : (a ^ r - a) * aeval ζ D ^ (r + 1) =
      (aeval ζ U ^ r - aeval ζ U) * aeval ζ D - aeval ζ U * (aeval ζ D ^ r - aeval ζ D) := by
    rw [← hU]; ring
  have hx := frobenius_like_valuation_bound hr boolean_component_weight hζ hs U
  have hyr := frobenius_like_valuation_bound hr boolean_component_weight hζ hs D
  have hlt : V.valuation ((aeval ζ U ^ r - aeval ζ U) * aeval ζ D - aeval ζ U * (aeval ζ D ^ r - aeval ζ D)) < 1 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, mul_comm]; exact value_group_product_lt_one (aeval_valuation_le_one_valuation_ring_properties_2 hζ D) hx
    · rw [map_mul]; exact value_group_product_lt_one (aeval_valuation_le_one_valuation_ring_properties_2 hζ U) hyr
  rw [← e, map_mul, map_pow, hD, one_pow, mul_one] at hlt
  exact hlt

theorem exists_valuation_subring_for_prime_root {ζ : ℂ} (hζ : IsIntegral ℤ ζ) {r : ℕ} (hr : r.Prime) {s : ℤ}
    (hs : (r : ℤ) ∣ (minpoly ℤ ζ).eval s) :
    ∃ V : ValuationSubring ℂ, ζ ∈ V ∧ V.valuation (r : ℂ) < 1 ∧ V.valuation (ζ - s) < 1 := by
  let A : Subring ℂ := (Algebra.adjoin ℤ {ζ}).toSubring
  have root_in_integral_closure : ζ ∈ A := Algebra.subset_adjoin (Set.mem_singleton ζ)
  let x : A := ⟨(r : ℂ), natCast_mem A r⟩
  let y : A := ⟨ζ - s, sub_mem root_in_integral_closure (intCast_mem A s)⟩
  have hI : Ideal.span {x, y} ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ Ideal.span {x, y} := htop ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
    have ha : (a : ℂ) ∈ Algebra.adjoin ℤ {ζ} := a.2
    have hb : (b : ℂ) ∈ Algebra.adjoin ℤ {ζ} := b.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha hb
    obtain ⟨valuation_derivation_degree, hPa⟩ := ha
    obtain ⟨rho_structure, hPb⟩ := hb
    have hab' : aeval ζ valuation_derivation_degree * r + aeval ζ rho_structure * (ζ - s) = 1 := by
      have := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      rw [← this]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hPa hPb
      rw [hPa, hPb]
    have hT : aeval ζ (valuation_derivation_degree * C (r : ℤ) + rho_structure * (X - C s) - 1) = 0 := by
      simp only [map_sub, map_add, map_mul, map_one, aeval_X, map_natCast, map_intCast]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hab', sub_self]
    obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hζ hT
    have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (eval s) hQ
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, mul_zero, add_zero, eval_one] at homogeneous_form_eval_diophantine_approximation_main_2
    have h3 : (r : ℤ) ∣ 1 := by
      have h2 : (r : ℤ) ∣ eval s valuation_derivation_degree * r - 1 := homogeneous_form_eval_diophantine_approximation_main_2 ▸ hs.mul_right _
      have h4 : (r : ℤ) ∣ eval s valuation_derivation_degree * r := Dvd.intro_left _ rfl
      have := dvd_sub h4 h2
      simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h3
    exact hr.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨V, mem_v_all, h_deriv_integrable⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨V, by simpa using mem_v_all root_in_integral_closure, ?_, ?_⟩
  · have : (r : ℂ) ∈ V.nonunits := h_deriv_integrable ⟨x, Ideal.subset_span (by simp), rfl⟩
    exact V.mem_nonunits_iff.1 this
  · have : (ζ - s : ℂ) ∈ V.nonunits := h_deriv_integrable ⟨y, Ideal.subset_span (by simp), rfl⟩
    exact V.mem_nonunits_iff.1 this

theorem eval_natAbs_bound_valuation_ring_properties_2 (f : ℤ[X]) {H : ℕ} (hH : ∀ i, (f.coeff i).natAbs ≤ H) (x : ℤ) :
    (f.eval x).natAbs ≤ (f.natDegree + 1) * H * (x.natAbs + 1) ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * x ^ i).natAbs
      ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * (x.natAbs + 1) ^ f.natDegree := by
        apply Finset.sum_le_sum; intro i hi
        rw [Int.natAbs_mul, Int.natAbs_pow]
        apply Nat.mul_le_mul (hH i)
        calc x.natAbs ^ i ≤ (x.natAbs + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ _) _
          _ ≤ (x.natAbs + 1) ^ f.natDegree :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by simp only [Finset.mem_range] at hi; omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]


theorem monic_coeff_bound_from_roots {μ : ℤ[X]} (hμ : μ.Monic) {B : ℕ}
    (hroots : ∀ z ∈ (μ.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ (B : ℝ)) (i : ℕ) :
    (μ.coeff i).natAbs ≤ (B + 1) ^ μ.natDegree * 2 ^ μ.natDegree := by
  have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) i hμ (IsAlgClosed.splits _) hroots
  rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast] at h
  have h2 : ((μ.coeff i).natAbs : ℝ) ≤ (((B + 1) ^ μ.natDegree * 2 ^ μ.natDegree : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine h.trans ?_
    push_cast
    gcongr
    · calc (B : ℝ) ^ (μ.natDegree - i) ≤ ((B : ℝ) + 1) ^ (μ.natDegree - i) := by gcongr; linarith
        _ ≤ ((B : ℝ) + 1) ^ μ.natDegree := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
    · exact_mod_cast Nat.choose_le_two_pow _ _
  exact_mod_cast h2

theorem exists_prime_divisor_of_monic_eval (f : ℤ[X]) (hf : f.Monic) (hn : 1 ≤ f.natDegree) {H L : ℕ}
    (hH : ∀ i, (f.coeff i).natAbs ≤ H) (hL : 3 ≤ L) :
    ∃ (r : ℕ) (s : ℤ), r.Prime ∧ ¬ r ∣ L ∧ (r : ℤ) ∣ f.eval s ∧
      r ≤ (f.natDegree + 1) * H * ((f.natDegree + (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree
        * L * (f.natDegree + 1)) + 1) ^ f.natDegree := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hf.ne_zero
  obtain ⟨x₀, hx₀, hc⟩ : ∃ x₀ : ℕ, x₀ ≤ f.natDegree ∧ f.eval (x₀ : ℤ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply rational_in_zmultiples_implies_zero
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (f := fun i : Fin (f.natDegree + 1) => ((i : ℕ) : ℤ))
      (fun i j h => Fin.ext (by simpa using h)) (fun i => hcon i (Nat.lt_succ_iff.1 i.2)) (by simp)
  have hcb : (f.eval (x₀ : ℤ)).natAbs ≤ (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree := by
    refine (eval_natAbs_bound_valuation_ring_properties_2 f hH _).trans ?_
    gcongr
    simp only [Int.natAbs_natCast]; omega
  have l_pos : (L : ℤ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have supported_by_k_3 : f.eval (x₀ : ℤ) * L ≠ 0 := mul_ne_zero hc l_pos
  obtain ⟨t, main_hypothesis_bundle_instance, alternative_bound_from_bundle_holds, kernel_nonzero⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ f.natDegree + 1 ∧
      f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) ≠ f.eval (x₀ : ℤ) := by
    by_contra hcon
    push Not at hcon
    have integral_valued_implies_bounded_denominator : (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X).natDegree = 1 := by
      rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ supported_by_k_3]
    have h_fourth_component : (f.comp (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X) - C (f.eval (x₀ : ℤ))).natDegree = f.natDegree := by
      rw [natDegree_sub_C, natDegree_comp, integral_valued_implies_bounded_denominator, mul_one]
    have zero_character_bounded_denominator : f.comp (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X) - C (f.eval (x₀ : ℤ)) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (f.natDegree + 1) => ((i : ℕ) : ℤ) + 1)
        (fun i j h => Fin.ext (by simpa using h)) (fun i => ?_) (by rw [h_fourth_component]; simp)
      simp only [eval_sub, eval_comp, eval_add, eval_C, eval_mul, eval_X]
      rw [sub_eq_zero]
      have := hcon ((i : ℕ) + 1) (by omega) (by have := i.2; omega)
      push_cast at this ⊢
      exact this
    rw [zero_character_bounded_denominator, natDegree_zero] at h_fourth_component
    omega
  obtain ⟨k, hk⟩ : ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) - x₀ ∣
      f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) - f.eval (x₀ : ℤ) := Polynomial.sub_dvd_eval_sub _ _ f
  have hfx : f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) = f.eval (x₀ : ℤ) * (1 + L * t * k) := by
    linear_combination hk
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl; apply kernel_nonzero; rw [hfx]; ring
  have exponential_inverse_for_level_two : 2 ≤ (1 + (L : ℤ) * t * k).natAbs := by
    have h3 : 3 ≤ ((L : ℤ) * t * k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      have := Int.natAbs_pos.2 transition_matrix_existence
      calc 3 ≤ L := hL
        _ ≤ L * t := Nat.le_mul_of_pos_right _ main_hypothesis_bundle_instance
        _ ≤ L * t * k.natAbs := Nat.le_mul_of_pos_right _ this
    have h4 := Int.natAbs_add_le (1 + (L : ℤ) * t * k) (-1)
    have h5 : (1 + (L : ℤ) * t * k) + -1 = (L : ℤ) * t * k := by ring
    rw [h5, Int.natAbs_neg, Int.natAbs_one] at h4
    omega
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (show (1 + (L : ℤ) * t * k).natAbs ≠ 1 by omega)
  refine ⟨r, (x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t, hr, ?_, ?_, ?_⟩
  · intro h_r_in_l
    have h1 : (r : ℤ) ∣ 1 + L * t * k := Int.natCast_dvd.2 hrm
    have h2 : (r : ℤ) ∣ (L : ℤ) * t * k := ((Int.natCast_dvd_natCast.2 h_r_in_l).mul_right _).mul_right _
    have h3 : (r : ℤ) ∣ 1 := by have := dvd_sub h1 h2; simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h3
    exact hr.one_lt.ne' (by exact_mod_cast this)
  · rw [hfx]; exact (Int.natCast_dvd.2 hrm).mul_left _
  · have hxb : ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t).natAbs ≤ f.natDegree +
        (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree * L * (f.natDegree + 1) := by
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      gcongr
    calc r ≤ (1 + (L : ℤ) * t * k).natAbs := Nat.le_of_dvd (by omega) hrm
      _ ≤ (f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t)).natAbs := by
        rw [hfx, Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hc)
      _ ≤ _ := (eval_natAbs_bound_valuation_ring_properties_2 f hH _).trans (by gcongr)


section round_gamma_bounds
variable {F : ℕ → ℕ}

theorem le_self_of_pow_le_F (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) (b : ℕ) : b ≤ F b := by
  have h1 : b ≤ (b + 3) ^ (b + 3) := le_trans (Nat.le_add_right b 3) (Nat.le_self_pow (by omega) _)
  exact h1.trans (hF b)

theorem iterate_F_monotone_valuation_ring_properties_2 (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) {R j k y : ℕ} (h : j ≤ k) (hy : y ≤ F^[j] R) : y ≤ F^[k] R :=
  hy.trans (Function.monotone_iterate_of_id_le (fun b => le_self_of_pow_le_F hF b) h R)

theorem one_step_F_bound (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) {R j y a : ℕ} (ha : a ≤ F^[j] R) (hy : y ≤ (a + 3) ^ (a + 3)) :
    y ≤ F^[j + 1] R := by
  rw [Function.iterate_succ_apply']
  refine hy.trans ((Nat.pow_le_pow_left (show a + 3 ≤ F^[j] R + 3 by omega) (a + 3)).trans
    ((Nat.pow_le_pow_right (show 0 < F^[j] R + 3 by omega) (show a + 3 ≤ F^[j] R + 3 by omega)).trans ?_))
  exact hF _

theorem le_self_pow_self_pow {x a : ℕ} (hx : x ≤ a + 3) : x ≤ (a + 3) ^ (a + 3) :=
  hx.trans (Nat.le_self_pow (by omega) _)
theorem pow_le_shifted_pow {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x ^ y ≤ (a + 3) ^ (a + 3) :=
  (Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem mul_le_shifted_pow {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x * y ≤ (a + 3) ^ (a + 3) :=
  calc x * y ≤ (a + 3) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
theorem add_le_shifted_pow {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x + y ≤ (a + 3) ^ (a + 3) :=
  calc x + y ≤ (a + 3) ^ 2 := by rw [sq]; nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
theorem factorial_le_shifted_pow {x a : ℕ} (hx : x ≤ a) : x.factorial ≤ (a + 3) ^ (a + 3) :=
  (Nat.factorial_le_pow x).trans (pow_le_shifted_pow hx hx)
theorem natAbs_le_abs_cast {c : ℤ} {B : ℕ} (h : c.natAbs ≤ B) : |c| ≤ (B : ℤ) := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast h
end round_gamma_bounds

theorem ack6_dominated_by_F_implies_goal (h_subfield_gen_map : K.bounded_set_finiteness) (h_bounded_complex : K.bounded_complex_number) {F : ℕ → ℕ} (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b)
    (h_ack_bound : ∀ b, ack 6 b ≤ F b) : valuation_and_prime (iterate_99 F) := by
  intro R hR
  obtain ⟨-, -, ζ, last_witness, hζ, hadj, -, -⟩ := h_subfield_gen_map R {z | vanishing_ideal_cone_geometry R z} hR (fun z hz => hz)
  have h_integral_4 : IsIntegral ℚ ζ := hζ.tower_top
  have hK : ∀ a ∈ adjoin_set_from_b R, ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W := by
    intro a ha
    have h1 : a ∈ IntermediateField.adjoin ℚ {ζ} := by rw [hadj]; exact ha
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_integral_4.isAlgebraic] at h1
    exact integral_element_has_integer_denominator h1
  have h_zeta_in_k : ζ ∈ adjoin_set_from_b R := by
    show ζ ∈ IntermediateField.adjoin ℚ {z | vanishing_ideal_cone_geometry R z}
    rw [← hadj]; exact IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hμm : (minpoly ℤ ζ).Monic := minpoly.monic hζ
  have hμ0 : aeval ζ (minpoly ℤ ζ) = 0 := minpoly.aeval ℤ ζ
  have total_coeff_degree : 0 < (minpoly ℤ ζ).natDegree := minpoly.natDegree_pos hζ
  obtain ⟨P, hP0, h_divides_2, hPc, approx_result_witness⟩ := last_witness
  have hypothesis_intro : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hζ approx_result_witness
  have hn : (minpoly ℤ ζ).natDegree ≤ A 1 R := (natDegree_le_of_dvd hypothesis_intro hP0).trans h_divides_2
  have hroots : ∀ z ∈ ((minpoly ℤ ζ).map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ ((A 1 R + 1 : ℕ) : ℝ) := by
    intro z hz
    rw [mem_roots (hμm.map _).ne_zero, IsRoot, eval_map_algebraMap] at hz
    have element_in_b : aeval z P = 0 := by obtain ⟨Q, hQ⟩ := hypothesis_intro; rw [hQ, map_mul, hz, zero_mul]
    have := (h_bounded_complex (A 1 R) z ⟨P, hP0, h_divides_2, hPc, element_in_b⟩).1
    push_cast; exact this
  have h_deg := monic_coeff_bound_from_roots hμm hroots
  obtain ⟨proportional_to_algebraic, PB, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant (minpoly ℤ ζ)
    (derivative (minpoly ℤ ζ)) le_rfl le_rfl (Or.inl total_coeff_degree.ne')
  have valuation_bound_submodule_2 : (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
      (derivative (minpoly ℤ ζ)).natDegree ≠ 0 := by
    have hsep : ((minpoly ℤ ζ).map (algebraMap ℤ ℚ)).Separable := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ]
      exact (minpoly.irreducible h_integral_4).separable
    have kernel_nonzero := resultant_ne_zero _ _ ((separable_def _).1 hsep)
    rw [derivative_map, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, resultant_map_map] at kernel_nonzero
    intro h0; apply kernel_nonzero; rw [h0, map_zero]
  have h_a_pos_2 : 0 < A 1 R := by
    have : R ≤ A 1 R := by simpa [A] using (lt_ack_right 6 R).le
    unfold growth_param_conditions at hR; omega
  have h_witness_37 : ∀ i, ((minpoly ℤ ζ).coeff i).natAbs ≤ (A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree *
      2 ^ (minpoly ℤ ζ).natDegree * A 1 R ∧ ((derivative (minpoly ℤ ζ)).coeff i).natAbs ≤
      (A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R := by
    intro i
    refine ⟨(h_deg i).trans (Nat.le_mul_of_pos_right _ h_a_pos_2), ?_⟩
    rw [coeff_derivative]
    by_cases h0 : (minpoly ℤ ζ).coeff (i + 1) = 0
    · simp [h0]
    · have hi : i + 1 ≤ (minpoly ℤ ζ).natDegree := le_natDegree_of_ne_zero h0
      have e : ((i : ℤ) + 1).natAbs = i + 1 := by
        rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      rw [Int.natAbs_mul, e]
      exact Nat.mul_le_mul (h_deg _) (hi.trans hn)
  have h_sc_reaches : ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
      (derivative (minpoly ℤ ζ)).natDegree).natAbs ≤
      ((minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree).factorial *
      ((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R) ^
      ((minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree) := by
    have h := Matrix.det_le (A := sylvester (minpoly ℤ ζ) (derivative (minpoly ℤ ζ))
      (minpoly ℤ ζ).natDegree (derivative (minpoly ℤ ζ)).natDegree) (abv := AbsoluteValue.abs)
      (x := (((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R : ℕ) : ℤ)) (by
        intro i j
        refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
        · simp only [sylvester, Matrix.of_apply, Fin.addCases_left, AbsoluteValue.abs_apply]
          split_ifs
          · exact natAbs_le_abs_cast (h_witness_37 _).2
          · rw [abs_zero]; exact Nat.cast_nonneg _
        · simp only [sylvester, Matrix.of_apply, Fin.addCases_right, AbsoluteValue.abs_apply]
          split_ifs
          · exact natAbs_le_abs_cast (h_witness_37 _).1
          · rw [abs_zero]; exact Nat.cast_nonneg _)
    simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at h
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hRA : R ≤ A 1 R := by simpa [A] using (lt_ack_right 6 R).le
  have zeta_dependence_2 : A 1 R ≤ F^[1] R := by simpa [A] using h_ack_bound R
  have hR' : 65536 ≤ R := hR
  have h_bound_witness : (minpoly ℤ ζ).natDegree ≤ F^[1] R := hn.trans zeta_dependence_2
  have h_deriv_degree_2 : (derivative (minpoly ℤ ζ)).natDegree ≤ F^[1] R :=
    (natDegree_derivative_le _).trans (by omega)
  have h_iterate_lower : 3 ≤ F^[1] R := by omega
  have iterate_le_r : R ≤ F^[1] R := by omega
  have h_one_step_bound_3 : A 1 R + 1 + 1 ≤ F^[2] R := one_step_F_bound hF zeta_dependence_2 (le_self_pow_self_pow (by omega))
  have f_iter2_lower_bound : 2 ≤ F^[2] R := one_step_F_bound hF zeta_dependence_2 (le_self_pow_self_pow (by omega))
  have h_bound_result := iterate_F_monotone_valuation_ring_properties_2 hF (show 1 ≤ 2 by norm_num) h_bound_witness
  have h_one_step_bound_6 := one_step_F_bound hF le_rfl (pow_le_shifted_pow h_one_step_bound_3 h_bound_result)
  have one_step_bound := one_step_F_bound hF le_rfl (pow_le_shifted_pow f_iter2_lower_bound h_bound_result)
  have h_bound_38 := one_step_F_bound hF le_rfl (mul_le_shifted_pow h_one_step_bound_6 one_step_bound)
  have one_step_f_bound := one_step_F_bound hF le_rfl (mul_le_shifted_pow h_bound_38 (iterate_F_monotone_valuation_ring_properties_2 hF (show 1 ≤ 4 by norm_num) zeta_dependence_2))
  have h_one_step_bound := one_step_F_bound hF le_rfl (add_le_shifted_pow h_bound_witness h_deriv_degree_2)
  have one_step_bound_3 := one_step_F_bound hF le_rfl (factorial_le_shifted_pow h_one_step_bound)
  have one_step_f_bound_val := one_step_F_bound hF le_rfl (pow_le_shifted_pow one_step_f_bound (iterate_F_monotone_valuation_ring_properties_2 hF (show 2 ≤ 5 by norm_num) h_one_step_bound))
  have one_step_bound_trans := h_sc_reaches.trans (one_step_F_bound hF le_rfl (mul_le_shifted_pow (iterate_F_monotone_valuation_ring_properties_2 hF (show 3 ≤ 6 by norm_num) one_step_bound_3) one_step_f_bound_val))
  have h_iterate_bound_21 : ∀ {y : ℕ} {j : ℕ}, j ≤ 99 → y ≤ F^[j] R → y ≤ iterate_99 F R := fun hj hy => iterate_F_monotone_valuation_ring_properties_2 hF hj hy
  refine ⟨fun p hp hpb V hV h' => ?_, ?_⟩
  · dsimp only
    have h_prime_contains : ¬ (p : ℤ) ∣ (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree := by
      intro hd
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 valuation_bound_submodule_2) (Int.natCast_dvd.1 hd)
      have h3 := h_iterate_bound_21 (by norm_num) one_step_bound_trans
      omega
    have lt_max_right : A 1 R < p := by have := h_iterate_bound_21 (by norm_num) zeta_dependence_2; omega
    have h_zeta_in_v : ζ ∈ V :=
      (h_bounded_complex (A 1 R) ζ ⟨P, hP0, h_divides_2, hPc, approx_result_witness⟩).2.2.2.2.2.1 p hp lt_max_right V hV
    have hsq := squarefree_mod_p_from_bezout hp hAB h_prime_contains
    obtain ⟨h, hh, st⟩ := exists_unit_valuation_element_valuation_ring_properties_2 h_zeta_in_v hp hV hμ0 hsq
    refine ⟨fun a ha hlt => divide_by_p_stays_in_ring h_zeta_in_v hp hV hh st (hK a ha) hlt, ?_⟩
    intro σ hσ a ha
    have hd : V.valuation (σ ζ - ζ) < 1 := by
      rcases hσ with h1 | ⟨h1, h2⟩
      · have := h1 ζ h_zeta_in_v h_integral_4.isAlgebraic
        simpa using this
      · have e1 := h1 ζ h_zeta_in_k h_zeta_in_v
        have e2 := h2 ζ h_zeta_in_v h_integral_4.isAlgebraic
        have e : σ ζ - ζ = (σ ζ - ζ ^ p) + (ζ ^ p - ζ) := by ring
        rw [e]; exact Valuation.map_add_lt _ e2 e1
    have hfix : σ ζ = ζ := root_uniqueness_nearby_valuation h_zeta_in_v hp hV hμ0 hAB h_prime_contains (by rw [← ring_equiv_commutes_aeval, hμ0, map_zero]) hd
    exact fixing_zeta_fixes_integral_element σ hfix (hK a ha)
  · have h_pos_n := Int.natAbs_pos.2 valuation_bound_submodule_2
    have pade_approx_main : 3 ≤ 3 * ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree).natAbs * R.factorial := by
      have := Nat.factorial_pos R
      nlinarith
    obtain ⟨r, s, hr, h_r_in_l, hrs, computable_bound_existence_established⟩ := exists_prime_divisor_of_monic_eval (minpoly ℤ ζ) hμm total_coeff_degree h_deg pade_approx_main
    have hrN : ¬ (r : ℤ) ∣ (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree :=
      fun hd => h_r_in_l (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd.1 hd) 3) _)
    have h_size_bound_8 : R < r := by
      by_contra hle
      exact h_r_in_l (Dvd.dvd.mul_left (Nat.dvd_factorial hr.pos (not_lt.1 hle)) _)
    obtain ⟨V, h_zeta_in_v, h_bound_58, h_in_span⟩ := exists_valuation_subring_for_prime_root hζ hr hrs
    refine ⟨r, ⟨V, h_bound_58⟩, hr, h_size_bound_8, ?_, ?_⟩
    · have factorial_le_f_sq : R.factorial ≤ F^[2] R := one_step_F_bound hF iterate_le_r (factorial_le_shifted_pow le_rfl)
      have one_step_bound_2 := one_step_F_bound hF le_rfl (mul_le_shifted_pow (iterate_F_monotone_valuation_ring_properties_2 hF (show 1 ≤ 7 by norm_num) h_iterate_lower) one_step_bound_trans)
      have h_one_step_bound_2 := one_step_F_bound hF le_rfl (mul_le_shifted_pow one_step_bound_2 (iterate_F_monotone_valuation_ring_properties_2 hF (show 2 ≤ 8 by norm_num) factorial_le_f_sq))
      have h_one_step_bound_4 := one_step_F_bound hF (iterate_F_monotone_valuation_ring_properties_2 hF (show 1 ≤ 9 by norm_num) h_bound_witness)
        (le_self_pow_self_pow (show (minpoly ℤ ζ).natDegree + 1 ≤ (minpoly ℤ ζ).natDegree + 3 by omega))
      have iterate_monotone_x := iterate_F_monotone_valuation_ring_properties_2 hF (show 1 ≤ 10 by norm_num) h_bound_witness
      have iterate_monotone_result := iterate_F_monotone_valuation_ring_properties_2 hF (show 4 ≤ 10 by norm_num) h_bound_38
      have h_one_step_f_bound := one_step_F_bound hF le_rfl (pow_le_shifted_pow h_one_step_bound_4 iterate_monotone_x)
      have h_one_step_bound_5 := one_step_F_bound hF le_rfl (mul_le_shifted_pow h_one_step_bound_4 iterate_monotone_result)
      have h_one_step_bound_7 := one_step_F_bound hF le_rfl (mul_le_shifted_pow h_one_step_bound_5 h_one_step_f_bound)
      have h_log_neg_inv := one_step_F_bound hF le_rfl (mul_le_shifted_pow h_one_step_bound_7 (iterate_F_monotone_valuation_ring_properties_2 hF (show 9 ≤ 12 by norm_num) h_one_step_bound_2))
      have h_iterate_bound_10 := one_step_F_bound hF le_rfl (mul_le_shifted_pow h_log_neg_inv (iterate_F_monotone_valuation_ring_properties_2 hF (show 10 ≤ 13 by norm_num) h_one_step_bound_4))
      have field_special_element_in_closure := one_step_F_bound hF le_rfl (add_le_shifted_pow (iterate_F_monotone_valuation_ring_properties_2 hF (show 10 ≤ 14 by norm_num) iterate_monotone_x) h_iterate_bound_10)
      have iterated_growth_bound : (minpoly ℤ ζ).natDegree + ((minpoly ℤ ζ).natDegree + 1) * ((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree *
          2 ^ (minpoly ℤ ζ).natDegree) * ((minpoly ℤ ζ).natDegree + 1) ^ (minpoly ℤ ζ).natDegree *
          (3 * ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
          (derivative (minpoly ℤ ζ)).natDegree).natAbs * R.factorial) * ((minpoly ℤ ζ).natDegree + 1) + 1 ≤ F^[16] R :=
        one_step_F_bound hF field_special_element_in_closure (le_self_pow_self_pow (by omega))
      have h_height_bound_37 := one_step_F_bound hF le_rfl (pow_le_shifted_pow iterated_growth_bound (iterate_F_monotone_valuation_ring_properties_2 hF (show 10 ≤ 16 by norm_num) iterate_monotone_x))
      have ideal_vanishing := one_step_F_bound hF le_rfl (mul_le_shifted_pow (iterate_F_monotone_valuation_ring_properties_2 hF (show 11 ≤ 17 by norm_num) h_one_step_bound_5) h_height_bound_37)
      exact h_iterate_bound_21 (j := 18) (by norm_num) (computable_bound_existence_established.trans ideal_vanishing)
    · intro a ha vars_subset_v
      have hsq := squarefree_mod_p_from_bezout hr hAB hrN
      obtain ⟨h, hh, st⟩ := exists_unit_valuation_element_valuation_ring_properties_2 h_zeta_in_v hr h_bound_58 hμ0 hsq
      obtain ⟨U, D, hD, hU⟩ := clear_denominator_in_valuation_ring h_zeta_in_v hr h_bound_58 hh st (hK a ha) ((V.valuation_le_one_iff _).2 vars_subset_v)
      exact frobenius_congruence_for_algebraic_element hr h_bound_58 h_zeta_in_v h_in_span hD hU


theorem mem_implies_goal {F : ℕ → ℕ} (g : fast_growing_structure F) : valuation_and_prime (iterate_99 F) :=
  ack6_dominated_by_F_implies_goal fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.pair_action_identity fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality (fun b => (fast_growing_bounds_algebraic.N.approximate_function b).trans ((fast_growing_bounds_algebraic.N.scaled_matrix g).le b))
    (fast_growing_bounds_algebraic.N.ackermann_bound_by_function g)

end fast_growing_bounds_algebraic.M.main_hypotheses_bundle_automorphic_transfer_framework_2
