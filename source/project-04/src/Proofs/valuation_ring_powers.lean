import Proofs.derivation_jacobian_dual
import Proofs.valuation_power_extension

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

section Span

variable {K : Type} [Field K] (O : ValuationSubring K) {α : Type} (φ : α → K)

theorem valuation_ring_inverse_membership {x y : K} (h : x / y ∉ O) : y / x ∈ O := by
  simpa [inv_div] using (O.mem_or_inv_mem (x / y)).resolve_left h

theorem sum_of_mth_powers_in_valuation_ring {m : ℕ} (hm : 0 < m) {a₁ a₂ : K} (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (u₁ sum_problem_instance_parameters : α) :
    ∃ a ∈ O, ∃ u, a₁ * φ u₁ ^ m + a₂ * φ sum_problem_instance_parameters ^ m = a * φ u ^ m := by
  by_cases h0 : φ u₁ = 0
  · exact ⟨a₂, h₂, sum_problem_instance_parameters, by simp [h0, zero_pow hm.ne']⟩
  by_cases h : φ sum_problem_instance_parameters / φ u₁ ∈ O
  · refine ⟨a₁ + a₂ * (φ sum_problem_instance_parameters / φ u₁) ^ m, add_mem h₁ (mul_mem h₂ (pow_mem h m)), u₁, ?_⟩
    rw [div_pow]
    field_simp
  · have h' := valuation_ring_inverse_membership O h
    have k_nonneg : φ sum_problem_instance_parameters ≠ 0 := fun h2 => h (by simp [h2])
    refine ⟨a₁ * (φ u₁ / φ sum_problem_instance_parameters) ^ m + a₂, add_mem (mul_mem h₁ (pow_mem h' m)) h₂, sum_problem_instance_parameters, ?_⟩
    rw [div_pow]
    field_simp

theorem product_of_mth_powers_in_valuation_ring [Inhabited α] {m : ℕ} (w : Fin m → α) :
    ∃ a ∈ O, ∃ u, ∏ e, φ (w e) = a * φ u ^ m := by
  induction m with
  | zero => exact ⟨1, O.one_mem, default, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha, u, hu⟩ := ih (fun e => w e.succ)
    rw [Fin.prod_univ_succ, hu]
    by_cases h0 : φ (w 0) = 0
    · exact ⟨0, O.zero_mem, u, by simp [h0]⟩
    by_cases h : φ u / φ (w 0) ∈ O
    · refine ⟨a * (φ u / φ (w 0)) ^ m, mul_mem ha (pow_mem h m), w 0, ?_⟩
      rw [div_pow]
      field_simp
      ring
    · have h' := valuation_ring_inverse_membership O h
      have hu0 : φ u ≠ 0 := fun hu0 => h (by simp [hu0])
      refine ⟨a * (φ (w 0) / φ u), mul_mem ha h', u, ?_⟩
      field_simp
      ring

theorem span_element_decomposition_with_constant [Inhabited α] {m : ℕ} (hm : 0 < m) {c : K} (ψ : α → K) (hψ : ∀ u, ψ u = c * φ u)
    {x : K}
    (hx : x ∈ Submodule.span O {w | ∃ z : Fin m → α, w = ∏ e, ψ (z e)}) :
    ∃ a ∈ O, ∃ u, x = c ^ m * (a * φ u ^ m) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨a, ha, u, hu⟩ := product_of_mth_powers_in_valuation_ring O φ z
    exact ⟨a, ha, u, by simp_rw [hψ]; rw [Finset.prod_mul_distrib, hu]; simp⟩
  | zero => exact ⟨0, O.zero_mem, default, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, h₁, u₁, rfl⟩ := hx
    obtain ⟨a₂, h₂, sum_problem_instance_parameters, rfl⟩ := hy
    obtain ⟨a, ha, u, hu⟩ := sum_of_mth_powers_in_valuation_ring O φ hm h₁ h₂ u₁ sum_problem_instance_parameters
    exact ⟨a, ha, u, by rw [← mul_add, hu]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, u, rfl⟩ := hx
    refine ⟨r * a, mul_mem r.2 ha, u, ?_⟩
    rw [Algebra.smul_def]
    simp only [ValuationSubring.algebraMap_apply]
    ring

end Span

section Discrete

variable {K : Type} [Field K]

theorem dvr_from_valuation_frame_condition {k : Type} [Field k] [Algebra k K] {e : ℕ}
    {O : ValuationSubring K} {z : Fin e → K} {i₀ : Fin e} (h : partial_fraction_and_approximation_framework.represents k O z i₀) :
    IsDiscreteValuationRing O := by
  obtain ⟨hz, kernel_nonzero, hlt, hgen, -⟩ := h
  have cons_le_sum_pairs : O.valuation (z i₀) ≠ 0 := (Valuation.ne_zero_iff _).2 kernel_nonzero
  have key : ∀ x : K, x ∈ O → x ≠ 0 → ∃ j : ℕ, O.valuation x = O.valuation (z i₀) ^ j := by
    intro x hx hx0
    obtain ⟨t, ht⟩ := hgen x hx0
    obtain ⟨j, rfl | rfl⟩ := t.eq_nat_or_neg
    · exact ⟨j, by simpa using ht⟩
    · refine ⟨0, ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using ht
      have h1 : O.valuation x * O.valuation (z i₀) ^ j = 1 := by
        rw [ht, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ cons_le_sum_pairs)]
      have h2 : O.valuation x * O.valuation (z i₀) ^ j < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff x).2 hx))
          ((pow_lt_one_iff hj.ne').2 hlt)
      exact absurd h1 h2.ne
  have hunit : ∀ x : O, IsUnit x ↔ O.valuation (x : K) = 1 := fun x => O.valuation_eq_one_iff x
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨⟨z i₀, hz i₀⟩, ⟨fun hu => hlt.ne ((hunit _).1 hu), fun a b hab => ?_⟩, fun {x} hx => ?_⟩
  · have ha : (a : K) ≠ 0 := fun h0 => kernel_nonzero (by simpa [h0] using congrArg Subtype.val hab)
    have hb : (b : K) ≠ 0 := fun h0 => kernel_nonzero (by simpa [h0] using congrArg Subtype.val hab)
    obtain ⟨i, hi⟩ := key a a.2 ha
    obtain ⟨j, hj⟩ := key b b.2 hb
    have hab' : O.valuation (z i₀) = O.valuation (z i₀) ^ (i + j) := by
      have := congrArg (fun y : O => O.valuation (y : K)) hab
      simpa [hi, hj, pow_add] using this
    rw [hunit, hunit, hi, hj]
    by_contra hc
    push Not at hc
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := fun h0 => hc.1 (by simp [h0])
    have hj0 : j ≠ 0 := fun h0 => hc.2 (by simp [h0])
    have h3 : O.valuation (z i₀) ^ (i + j - 1) = 1 := by
      have h4 : O.valuation (z i₀) * O.valuation (z i₀) ^ (i + j - 1) = O.valuation (z i₀) * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
        exact hab'.symm
      exact mul_left_cancel₀ cons_le_sum_pairs h4
    exact ((pow_lt_one_iff (by omega)).2 hlt).ne h3
  · have hx0 : (x : K) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    obtain ⟨j, hj⟩ := key x x.2 hx0
    have h_val_cj_eq_cprime : z i₀ ^ j ≠ 0 := pow_ne_zero _ kernel_nonzero
    have fatou_component : O.valuation ((x : K) / z i₀ ^ j) = 1 := by
      rw [map_div₀, hj, map_pow, div_self (pow_ne_zero _ cons_le_sum_pairs)]
    have hmem : (x : K) / z i₀ ^ j ∈ O := (O.valuation_le_one_iff _).1 fatou_component.le
    have hu : IsUnit (⟨_, hmem⟩ : O) := (hunit _).2 fatou_component
    refine ⟨j, hu.unit, Subtype.ext ?_⟩
    simp only [IsUnit.unit_spec]
    push_cast
    field_simp

variable {M : ℕ} (X : transcendence_height_bounds.transcendence_data_transcendence_height_bounds_2 M)

theorem top_intermediate_field_finitely_generated_algebraic_independence_derivations_3 : (⊤ : IntermediateField ℚ X.K).FG := by
  classical
  exact ⟨Finset.univ.image X.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem dvr_from_special_valuation_subring (hn : 0 < X.n) {O : ValuationSubring X.K}
    (hO : V.extended_scheme_height_properties.n_residue_valuation_subring ℚ X.n O) : IsDiscreteValuationRing O := by
  obtain ⟨z, i₀, h⟩ := partial_fraction_and_approximation_framework.valuation_frame_existence ℚ X.K X.n hn ⟨X.x ∘ X.T, X.basis⟩ (top_intermediate_field_finitely_generated_algebraic_independence_derivations_3 X) O hO
  exact dvr_from_valuation_frame_condition h

theorem alg_closed_algebraic_implies_in_field {L : Type} [Field L] [CharZero L] (O : ValuationSubring L)
    (hO : ∀ q : ℚ, (q : L) ∈ O) {a : L} (ha : IsAlgebraic ℚ a) : a ∈ O := by
  let : Algebra ℚ O := ((algebraMap ℚ L).codRestrict O (fun q => by simpa using hO q)).toAlgebra
  have : IsScalarTower ℚ O L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (ha.isIntegral.tower_top (A := O))
  exact hy ▸ y.2

end Discrete

end bounded_height_framework.algebraic_independence_derivations
