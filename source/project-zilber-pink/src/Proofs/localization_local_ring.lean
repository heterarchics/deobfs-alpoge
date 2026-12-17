import Mathlib
import Proofs.frobenius_valuation_index

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

variable {κ : Type} [Field κ]

theorem left_inverse_is_unit {M : Type} [CommMonoid M] (a b : M) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

def localization_at_prime_ideal_derivations_valuations_frobenius (B : Subring κ) (P : Ideal B) (hP : P.IsPrime) : Subring κ where
  carrier := {q | ∃ s : B, s ∉ P ∧ q * s ∈ B}
  mul_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : a * b * ((s * t : B) : κ) = (a * s) * (b * t) := by push_cast; ring
    rw [e]; exact B.mul_mem ha hb
  one_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.one_mem⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : (a + b) * ((s * t : B) : κ) = (a * s) * t + (b * t) * s := by push_cast; ring
    rw [e]; exact B.add_mem (B.mul_mem ha t.2) (B.mul_mem hb s.2)
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.zero_mem⟩
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [neg_mul]; exact B.neg_mem ha⟩

section
variable {B : Subring κ} {P : Ideal B} {hP : P.IsPrime}

theorem localization_at_prime_ideal_mem_iff {q : κ} : q ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hP ↔ ∃ s : B, s ∉ P ∧ q * s ∈ B := Iff.rfl

theorem prime_ideal_elem_nonzero {s : B} (hs : s ∉ P) : (s : κ) ≠ 0 := by
  intro h; apply hs; have : s = 0 := Subtype.ext h; rw [this]; exact P.zero_mem

theorem subring_le_localization_derivations_valuations_frobenius : B ≤ localization_at_prime_ideal_derivations_valuations_frobenius B P hP := fun q hq =>
  ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using hq⟩

theorem inverse_of_nonprime_in_localization {s : B} (hs : s ∉ P) : (s : κ)⁻¹ ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hP :=
  ⟨s, hs, by rw [inv_mul_cancel₀ (prime_ideal_elem_nonzero hs)]; exact B.one_mem⟩

theorem unit_iff_inverse_in_localization (q : localization_at_prime_ideal_derivations_valuations_frobenius B P hP) : IsUnit q ↔ (q : κ) ≠ 0 ∧ (q : κ)⁻¹ ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hP := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : localization_at_prime_ideal_derivations_valuations_frobenius B P hP) : κ) * ((↑u⁻¹ : localization_at_prime_ideal_derivations_valuations_frobenius B P hP) : κ) = 1 := by
      first
        | (rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one])
        | exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact (↑u⁻¹ : localization_at_prime_ideal_derivations_valuations_frobenius B P hP).2
  · rintro ⟨h0, hi⟩
    exact left_inverse_is_unit q ⟨_, hi⟩ (Subtype.ext (by
      show (q : κ) * (q : κ)⁻¹ = 1
      exact mul_inv_cancel₀ h0))

theorem localization_is_local_ring : IsLocalRing (localization_at_prime_ideal_derivations_valuations_frobenius B P hP) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => ?_
  obtain ⟨s, hs, hq⟩ := localization_at_prime_ideal_mem_iff.1 q.2
  by_cases hc : (⟨_, hq⟩ : B) ∈ P
  · right
    rw [unit_iff_inverse_in_localization]
    have eval2_homogeneous_scaling_compatible_embedding_lifting : (s - ⟨_, hq⟩ : B) ∉ P := fun h => hs (by simpa using P.add_mem h hc)
    have e : ((1 - q : localization_at_prime_ideal_derivations_valuations_frobenius B P hP) : κ) * s = ((s - ⟨_, hq⟩ : B) : κ) := by
      push_cast; ring
    have h0 : ((1 - q : localization_at_prime_ideal_derivations_valuations_frobenius B P hP) : κ) ≠ 0 := by
      intro h; rw [h, zero_mul] at e; exact prime_ideal_elem_nonzero eval2_homogeneous_scaling_compatible_embedding_lifting e.symm
    refine ⟨h0, s - ⟨_, hq⟩, eval2_homogeneous_scaling_compatible_embedding_lifting, ?_⟩
    rw [← e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
  · left
    rw [unit_iff_inverse_in_localization]
    have h0 : (q : κ) ≠ 0 := by
      intro h; apply hc; have : (⟨_, hq⟩ : B) = 0 := Subtype.ext (by simp [h])
      rw [this]; exact P.zero_mem
    refine ⟨h0, ⟨_, hq⟩, hc, ?_⟩
    show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2

theorem localization_noetherian [IsNoetherianRing B] : IsNoetherianRing (localization_at_prime_ideal_derivations_valuations_frobenius B P hP) := by
  refine ⟨fun J => ?_⟩
  let i : B →+* localization_at_prime_ideal_derivations_valuations_frobenius B P hP := Subring.inclusion subring_le_localization_derivations_valuations_frobenius
  have left_kernel_of_one_minus_eps : J = Ideal.map i (Ideal.comap i J) := by
    refine le_antisymm (fun q hq => ?_) Ideal.map_comap_le
    obtain ⟨s, hs, hqs⟩ := localization_at_prime_ideal_mem_iff.1 q.2
    have hc : (⟨_, hqs⟩ : B) ∈ Ideal.comap i J := by
      rw [Ideal.mem_comap]
      have : i ⟨_, hqs⟩ = q * i s := Subtype.ext rfl
      rw [this]; exact Ideal.mul_mem_right _ J hq
    have : q = i ⟨_, hqs⟩ * ⟨_, inverse_of_nonprime_in_localization hs⟩ := Subtype.ext (by
      show (q : κ) = (q : κ) * s * (s : κ)⁻¹
      rw [mul_assoc, mul_inv_cancel₀ (prime_ideal_elem_nonzero hs), mul_one])
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem i hc)
  rw [left_kernel_of_one_minus_eps]; exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap i J)) i
end

theorem colon_submodule_quotient_iff {B : Type} [CommRing B] (Y W r : B) :
    r ∈ (⊥ : Submodule B (B ⧸ Ideal.span {Y})).colon {Submodule.Quotient.mk W} ↔ ∃ c : B, c * Y = r * W := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, Ideal.mem_span_singleton']

theorem subring_eq_intersection_valuation_subrings (B : Subring κ) [IsNoetherianRing B] (hic : ∀ q : κ, IsIntegral B q → q ∈ B)
    (hfr : ∀ q : κ, ∃ a ∈ B, ∃ c ∈ B, q = a / c) (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ q ∈ B, q ∈ O) → (∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B) → b ∈ O) :
    b ∈ B := by
  by_contra h_bounded_height_3n
  obtain ⟨x, hx, y, hy, rfl⟩ := hfr b
  have hy0 : y ≠ 0 := by rintro rfl; apply h_bounded_height_3n; rw [div_zero]; exact B.zero_mem
  set X : B := ⟨x, hx⟩
  set Y : B := ⟨y, hy⟩
  have hX : (Submodule.Quotient.mk X : B ⧸ Ideal.span {Y}) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    apply h_bounded_height_3n
    have e : x / y = c := by
      rw [div_eq_iff hy0]; exact (congrArg Subtype.val hc).symm.trans (by push_cast; rfl)
    rw [e]; exact c.2
  obtain ⟨P, hPa, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ hX
  obtain ⟨hPp, twist_unit, hPz⟩ := isAssociatedPrime_iff.1 hPa
  obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ twist_unit
  have hP : ∀ r : B, r ∈ P ↔ ∃ c : B, (c : κ) * y = r * Z := by
    intro r; rw [hPz, colon_submodule_quotient_iff]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have norm_map_le_x : ∀ s : B, (∃ c : B, (c : κ) * y = s * x) → s ∈ P := by
    rintro s ⟨c, hc⟩; apply hle; rw [colon_submodule_quotient_iff]; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have h1P : (1 : B) ∉ P := (Ideal.ne_top_iff_one P).1 hPp.ne_top
  have h_z_nonneg : (Z : κ) ≠ 0 := by
    intro h; apply h1P; rw [hP]; exact ⟨0, by simp [h]⟩
  have evals_vanish : Y ∈ P := (hP Y).2 ⟨Z, by ring⟩
  by_cases p_j_eq_two_false : ∃ p ∈ P, ∃ c : B, (c : κ) * y = p * Z ∧ c ∉ P
  · obtain ⟨p, hp, c, hcp, hc⟩ := p_j_eq_two_false
    haveI : IsLocalRing (localization_at_prime_ideal_derivations_valuations_frobenius B P hPp) := localization_is_local_ring
    haveI : IsNoetherianRing (localization_at_prime_ideal_derivations_valuations_frobenius B P hPp) := localization_noetherian
    have hπ : y / Z ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp := ⟨c, hc, by
      have e : y / Z * c = p := by field_simp; linear_combination hcp
      rw [e]; exact p.2⟩
    have hβ : Z / y ∉ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp := by
      rintro ⟨s, hs, hm⟩
      apply hs; rw [hP]; refine ⟨⟨_, hm⟩, ?_⟩
      show Z / y * s * y = s * Z
      field_simp
    let π : localization_at_prime_ideal_derivations_valuations_frobenius B P hPp := ⟨y / Z, hπ⟩
    have h_not_unit : ¬ IsUnit π := by
      rw [unit_iff_inverse_in_localization]; rintro ⟨-, h⟩; apply hβ
      have e : ((π : localization_at_prime_ideal_derivations_valuations_frobenius B P hPp) : κ)⁻¹ = Z / y := by show (y / Z)⁻¹ = Z / y; rw [inv_div]
      rw [← e]; exact h
    have pi_ne_zero_2 : π ≠ 0 := by
      intro h; have := congrArg Subtype.val h
      change y / Z = 0 at this
      exact div_ne_zero hy0 h_z_nonneg this
    have bounded_integer_matrix_span : ¬ IsField (localization_at_prime_ideal_derivations_valuations_frobenius B P hPp) := by
      intro hf; obtain ⟨w, hw⟩ := hf.mul_inv_cancel pi_ne_zero_2; exact h_not_unit (left_inverse_is_unit _ _ hw)
    have assoc_prime_loc : Submodule.IsPrincipal (IsLocalRing.maximalIdeal (localization_at_prime_ideal_derivations_valuations_frobenius B P hPp)) := by
      refine ⟨⟨π, le_antisymm (fun q hq => ?_) ?_⟩⟩
      · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hq
        obtain ⟨s, hs, hqs⟩ := localization_at_prime_ideal_mem_iff.1 q.2
        have hC : (⟨_, hqs⟩ : B) ∈ P := by
          by_contra hC
          apply hq; rw [unit_iff_inverse_in_localization]
          have h0 : (q : κ) ≠ 0 := by
            intro h; apply hC; have : (⟨_, hqs⟩ : B) = 0 := Subtype.ext (by simp [h])
            rw [this]; exact P.zero_mem
          refine ⟨h0, ⟨_, hqs⟩, hC, ?_⟩
          show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
          rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
        obtain ⟨c₂, hc₂⟩ := (hP _).1 hC
        have coeff_zero_cond : (q : κ) * (Z / y) ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp := ⟨s, hs, by
          have e : (q : κ) * (Z / y) * s = c₂ := by
            field_simp; linear_combination (-1 : κ) * hc₂
          rw [e]; exact c₂.2⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨⟨_, coeff_zero_cond⟩, Subtype.ext ?_⟩
        show (q : κ) * (Z / y) * (y / Z) = q
        field_simp
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_not_unit
    have key := (IsDiscreteValuationRing.TFAE (localization_at_prime_ideal_derivations_valuations_frobenius B P hPp) bounded_integer_matrix_span).out 5 2 (by rfl) (by rfl)
    have coord_i_le_k_sq : ValuationRing (localization_at_prime_ideal_derivations_valuations_frobenius B P hPp) := key.1 assoc_prime_loc
    have complex_sign_to_zmod2 : ∀ q : κ, q ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp ∨ q⁻¹ ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp := by
      intro q
      obtain ⟨a, ha, d, hd, rfl⟩ := hfr q
      by_cases ha0 : a = 0
      · left; rw [ha0, zero_div]; exact Subring.zero_mem _
      by_cases moller_character_formula : d = 0
      · left; rw [moller_character_formula, div_zero]; exact Subring.zero_mem _
      obtain ⟨w, hw | hw⟩ := PreValuationRing.cond (⟨a, subring_le_localization_derivations_valuations_frobenius ha⟩ : localization_at_prime_ideal_derivations_valuations_frobenius B P hPp) ⟨d, subring_le_localization_derivations_valuations_frobenius hd⟩
      · right
        have e : (a / d)⁻¹ = w := by
          have := congrArg Subtype.val hw
          change a * (w : κ) = d at this
          rw [inv_div, div_eq_iff ha0, ← this]; ring
        rw [e]; exact w.2
      · left
        have e : a / d = w := by
          have := congrArg Subtype.val hw
          change d * (w : κ) = a at this
          rw [div_eq_iff moller_character_formula, ← this]; ring
        rw [e]; exact w.2
    let O : ValuationSubring κ := { localization_at_prime_ideal_derivations_valuations_frobenius B P hPp with mem_or_inv_mem' := complex_sign_to_zmod2 }
    have h_comap_over : ∀ q ∈ B, q ∈ O := fun q hq => show q ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp from subring_le_localization_derivations_valuations_frobenius hq
    have h_extra_hypothesis_2 : ∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B := by
      intro q hq
      obtain ⟨t, ht, hqt⟩ := (localization_at_prime_ideal_mem_iff (B := B) (P := P) (hP := hPp)).1 hq
      have t_in_o : (t : κ) ∈ O := show (t : κ) ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp from subring_le_localization_derivations_valuations_frobenius t.2
      have h_inv_in_o_3 : (t : κ)⁻¹ ∈ O := show (t : κ)⁻¹ ∈ localization_at_prime_ideal_derivations_valuations_frobenius B P hPp from inverse_of_nonprime_in_localization ht
      have hu : IsUnit (⟨t, t_in_o⟩ : O) :=
        left_inverse_is_unit _ ⟨(t : κ)⁻¹, h_inv_in_o_3⟩ (Subtype.ext (by
          show (t : κ) * (t : κ)⁻¹ = 1
          exact mul_inv_cancel₀ (prime_ideal_elem_nonzero ht)))
      have boolean_component_weight : O.valuation (t : κ) = 1 := (O.valuation_eq_one_iff ⟨t, t_in_o⟩).1 hu
      exact ⟨t, t.2, boolean_component_weight, hqt⟩
    have hbO := hb O h_comap_over h_extra_hypothesis_2
    obtain ⟨s, hs, hm⟩ := (localization_at_prime_ideal_mem_iff (B := B) (P := P) (hP := hPp)).1 hbO
    exact hs (norm_map_le_x s ⟨⟨_, hm⟩, by show x / y * s * y = s * x; field_simp⟩)
  · simp only [not_exists, not_and, not_not] at p_j_eq_two_false
    let N : Submodule B κ := Submodule.map (Algebra.linearMap B κ) P
    have valuation_bound_submodule_2 : N ≠ ⊥ := by
      intro h
      have : (y : κ) ∈ N := Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) evals_vanish
      rw [h, Submodule.mem_bot] at this; exact hy0 this
    have h_noetherian : N.FG := Submodule.FG.map (Algebra.linearMap B κ) (IsNoetherian.noetherian P)
    have hint : IsIntegral B (Z / y : κ) := by
      refine isIntegral_of_smul_mem_submodule N valuation_bound_submodule_2 h_noetherian _ fun n hn => ?_
      obtain ⟨p, hp, rfl⟩ := (Submodule.mem_map (f := Algebra.linearMap B κ)).1 hn
      obtain ⟨c, hc⟩ := (hP p).1 hp
      have next_witness := p_j_eq_two_false p hp c hc
      have e : (Z / y : κ) • (Algebra.linearMap B κ p) = Algebra.linearMap B κ c := by
        show Z / y * p = c
        field_simp; linear_combination (-1 : κ) * hc
      rw [e]; exact Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) next_witness
    have hmem := hic _ hint
    apply h1P; rw [hP]; refine ⟨⟨_, hmem⟩, ?_⟩
    show Z / y * y = 1 * Z
    field_simp

def localization_subring_derivations_valuations_frobenius {A : Type} [CommRing A] (r : A →+* κ) (h : A) : Subring κ where
  carrier := {q | ∃ N : ℕ, ∃ a, r h ^ N * q = r a}
  mul_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, a * b, by rw [map_mul, ← ha, ← hb]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, h ^ M * a + h ^ N * b, by rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro q ⟨N, a, ha⟩
    exact ⟨N, -a, by rw [map_neg, ← ha]; ring⟩

theorem denominator_clearing_main {A : Type} [CommRing A] (r : A →+* κ) (h : A)
    (hn : r h ≠ 0 → IsNoetherianRing (localization_subring_derivations_valuations_frobenius r h))
    (hic : r h ≠ 0 → ∀ q : κ, IsIntegral (localization_subring_derivations_valuations_frobenius r h) q → q ∈ localization_subring_derivations_valuations_frobenius r h)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 →
      (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) → b ∈ O) :
    ∃ (N : ℕ) (a : A), r h ^ (N + 1) * b = r a := by
  by_cases hu : r h = 0
  · exact ⟨0, 0, by simp [hu]⟩
  haveI := hn hu
  have mem_localization_subring : ∀ a, r a ∈ localization_subring_derivations_valuations_frobenius r h := fun a => ⟨0, a, by simp⟩
  have hinv : (r h)⁻¹ ∈ localization_subring_derivations_valuations_frobenius r h := ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩
  have base_change_fiber : ∀ q : κ, ∃ a ∈ localization_subring_derivations_valuations_frobenius r h, ∃ c ∈ localization_subring_derivations_valuations_frobenius r h, q = a / c := by
    intro q; obtain ⟨a, a', rfl⟩ := hfr q; exact ⟨_, mem_localization_subring a, _, mem_localization_subring a', rfl⟩
  obtain ⟨N, a, ha⟩ := subring_eq_intersection_valuation_subrings (localization_subring_derivations_valuations_frobenius r h) (hic hu) base_change_fiber b (fun O h1 h2 => by
    have hu1 : r h ∈ O := h1 _ (mem_localization_subring h)
    have hu2 : (r h)⁻¹ ∈ O := h1 _ hinv
    have hv1 : O.valuation (r h) = 1 := (O.valuation_eq_one_iff ⟨r h, hu1⟩).1
      (left_inverse_is_unit _ ⟨(r h)⁻¹, hu2⟩ (Subtype.ext (by
        show r h * (r h)⁻¹ = 1
        exact mul_inv_cancel₀ hu)))
    refine hb O (fun a => h1 _ (mem_localization_subring a)) hv1 fun y hy => ?_
    obtain ⟨t, ⟨N, a', ha'⟩, boolean_component_weight, ⟨M, a'', ha''⟩⟩ := h2 y hy
    refine ⟨h ^ N * a'', a' * h ^ M, ?_, ?_⟩
    · rw [map_mul, map_pow, ← ha']
      simp [Valuation.map_mul, Valuation.map_pow, boolean_component_weight, hv1]
    · rw [map_mul, map_mul, map_pow, map_pow, ← ha', ← ha'']; ring)
  exact ⟨N, h * a, by rw [map_mul, ← ha]; ring⟩

theorem noetherian_localization_from_units {R : Type} [CommRing R] (C : Subring R) {ι : Type} [Finite ι] (z : ι → R)
    (r : Subring.closure ((C : Set R) ∪ Set.range z) →+* κ) (h : Subring.closure ((C : Set R) ∪ Set.range z))
    (hu : r h ≠ 0)
    (subfield_membership_2 : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), a.1 ∈ C → r a ≠ 0 →
      ∃ a' : Subring.closure ((C : Set R) ∪ Set.range z), a'.1 ∈ C ∧ r a * r a' = 1) :
    IsNoetherianRing (localization_subring_derivations_valuations_frobenius r h) := by
  let S0 : Subring κ := (C.comap (Subring.closure ((C : Set R) ∪ Set.range z)).subtype).map r
  have hS0 : ∀ x ∈ S0, x⁻¹ ∈ S0 := by
    rintro x ⟨a, ha, rfl⟩
    by_cases h0 : r a = 0
    · rw [h0, inv_zero]; exact S0.zero_mem
    obtain ⟨a', ha', he⟩ := subfield_membership_2 a ha h0
    exact ⟨a', ha', eq_inv_of_mul_eq_one_right he⟩
  let kappa_injective : Subfield κ := { toSubring := S0, inv_mem' := hS0 }
  let s : Set κ := insert (r h)⁻¹ (Set.range fun i => r ⟨z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩)
  have hs : s.Finite := (Set.finite_range _).insert _
  let subalgebra_def : Subalgebra kappa_injective κ := { localization_subring_derivations_valuations_frobenius r h with
    algebraMap_mem' := fun x => by
      obtain ⟨a, -, ha⟩ := x.2
      exact ⟨0, a, by rw [pow_zero, one_mul]; exact ha.symm⟩ }
  have key : (Algebra.adjoin kappa_injective s).toSubring = localization_subring_derivations_valuations_frobenius r h := by
    refine le_antisymm (fun q hq => ?_) (fun q hq => ?_)
    · have hsub : s ⊆ subalgebra_def := by
        rw [Set.insert_subset_iff]
        refine ⟨⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact ⟨0, _, by rw [pow_zero, one_mul]⟩
      exact Algebra.adjoin_le hsub hq
    · obtain ⟨N, a, ha⟩ := hq
      have hT : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), r a ∈ Algebra.adjoin kappa_injective s := by
        let T : Subring (Subring.closure ((C : Set R) ∪ Set.range z)) := (Algebra.adjoin kappa_injective s).toSubring.comap r
        have hG : ((C : Set R) ∪ Set.range z) ⊆ T.map (Subring.closure ((C : Set R) ∪ Set.range z)).subtype := by
          intro x hx
          refine ⟨⟨x, Subring.subset_closure hx⟩, ?_, rfl⟩
          rcases hx with hx | ⟨i, rfl⟩
          · exact Subalgebra.algebraMap_mem (Algebra.adjoin kappa_injective s)
              (⟨r ⟨x, Subring.subset_closure (Or.inl hx)⟩, ⟨x, Subring.subset_closure (Or.inl hx)⟩, hx, rfl⟩ : kappa_injective)
          · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
        intro a
        obtain ⟨a', ha', he⟩ := (Subring.closure_le.2 hG) a.2
        have : a' = a := Subtype.ext he
        rw [← this]; exact ha'
      have e : q = ((r h)⁻¹) ^ N * r a := by
        rw [← ha, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _) (hT a)
  have hfg : (Algebra.adjoin kappa_injective s).FG := by
    have := Subalgebra.fg_adjoin_finset (R := kappa_injective) hs.toFinset
    rwa [Set.Finite.coe_toFinset] at this
  haveI : Algebra.FiniteType kappa_injective (Algebra.adjoin kappa_injective s) := (Subalgebra.fg_iff_finiteType _).1 hfg
  haveI : IsNoetherianRing (Algebra.adjoin kappa_injective s) := Algebra.FiniteType.isNoetherianRing kappa_injective _
  haveI : IsNoetherianRing (Algebra.adjoin kappa_injective s).toSubring := ‹IsNoetherianRing (Algebra.adjoin kappa_injective s)›
  exact isNoetherianRing_of_ringEquiv (Algebra.adjoin kappa_injective s).toSubring (RingEquiv.subringCongr key)

open scoped TensorProduct in
theorem etale_integral_closure (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    [Algebra R S] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let M : Submonoid S := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  haveI hloc : IsLocalization M (S ⊗[R] K) := inferInstance
  have hM : M ≤ nonZeroDivisors S := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have hreg : IsSMulRegular S a :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero ha))
    apply one_ne_zero (α := S)
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [Algebra.smul_def, h0, zero_mul, smul_zero]
  haveI : IsDomain (S ⊗[R] K) := IsLocalization.isDomain_of_le_nonZeroDivisors (S ⊗[R] K) hM
  let e := (Algebra.TensorProduct.comm R S K).toRingEquiv
  haveI : IsDomain (K ⊗[R] S) := e.symm.injective.isDomain _
  haveI : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  have hT' : IsField (K ⊗[R] S) := isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  have hT : IsField (S ⊗[R] K) := MulEquiv.isField hT' e.toMulEquiv
  letI : Field (S ⊗[R] K) := hT.toField
  haveI : FaithfulSMul S (S ⊗[R] K) :=
    (faithfulSMul_iff_algebraMap_injective S (S ⊗[R] K)).2 (IsLocalization.injective (S ⊗[R] K) hM)
  haveI : IsFractionRing S (S ⊗[R] K) := IsFractionRing.of_field S (S ⊗[R] K) fun z => by
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj M z
    refine ⟨x, s, ?_⟩
    have hs0 : algebraMap S (S ⊗[R] K) s ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ hM (hM s.2)
    rw [eq_div_iff hs0]; exact hs
  have key : ∀ w : S ⊗[R] integralClosure R K, ∃ y : S,
      ((TensorProduct.toIntegralClosure R S K w : integralClosure S (S ⊗[R] K)) : S ⊗[R] K) =
        algebraMap S (S ⊗[R] K) y := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul s c =>
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).1 c.2
      refine ⟨a • s, ?_⟩
      show s ⊗ₜ[R] (c : K) = (a • s) ⊗ₜ[R] (1 : K)
      rw [← ha, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁⟩ := h₁; obtain ⟨y₂, hy₂⟩ := h₂
      exact ⟨y₁ + y₂, by rw [map_add, Subalgebra.coe_add, hy₁, hy₂, map_add]⟩
  refine (isIntegrallyClosed_iff (S ⊗[R] K)).2 fun {x} hx => ?_
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨x, hx⟩
  obtain ⟨y, hy⟩ := key w
  exact ⟨y, by rw [← hy, hw]⟩

open scoped TensorProduct in
theorem integral_elements_in_localization {O A : Type} [CommRing O] [CommRing A] {ι : Type} [Finite ι] (incl : O →+* A) (y : ι → A)
    (r : A →+* κ) (h : A) (hu : r h ≠ 0)
    (het : ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)).Etale)
    (existence_of_differentiable_determinant_function : ∀ a, r a = 0 → a ∈ Ideal.map incl (RingHom.ker (r.comp incl)))
    (subfield_membership_2 : ∀ o, r (incl o) ≠ 0 → ∃ o', r (incl o) * r (incl o') = 1)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') :
    ∀ q : κ, IsIntegral (localization_subring_derivations_valuations_frobenius r h) q → q ∈ localization_subring_derivations_valuations_frobenius r h := by
  classical
  let f : MvPolynomial ι O →+* Localization.Away h :=
    (algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)
  letI : Algebra (MvPolynomial ι O) (Localization.Away h) := f.toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O) (Localization.Away h) := het
  let 𝔪 : Ideal O := RingHom.ker (r.comp incl)
  have h_subfield_gen_map : IsField (O ⧸ 𝔪) := by
    refine ⟨⟨0, 1, fun height_zero_one_bound_2 => ?_⟩, mul_comm, fun {a} ha => ?_⟩
    · have : (1 : O) ∈ 𝔪 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact height_zero_one_bound_2.symm
      rw [RingHom.mem_ker, map_one] at this; exact one_ne_zero this
    · obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
      have ho : r (incl o) ≠ 0 := by
        intro h0; apply ha; rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]; exact h0
      obtain ⟨o', ho'⟩ := subfield_membership_2 o ho
      refine ⟨Ideal.Quotient.mk 𝔪 o', ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq, RingHom.mem_ker]
      simp [ho']
  haveI hmax : 𝔪.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔪 h_subfield_gen_map
  letI : Field (O ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let I₀ : Ideal (MvPolynomial ι O) := Ideal.map MvPolynomial.C 𝔪
  let e₁ := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := ι) 𝔪
  haveI : IsDomain (MvPolynomial ι O ⧸ I₀) := e₁.symm.toRingEquiv.injective.isDomain (e₁.symm.toRingEquiv.toRingHom)
  haveI : UniqueFactorizationMonoid (MvPolynomial ι O ⧸ I₀) :=
    e₁.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let ψ : Localization.Away h →+* κ := IsLocalization.Away.lift h (isUnit_iff_ne_zero.2 hu)
  have hψ : ∀ (a : A) (N : ℕ), ψ (IsLocalization.mk' (Localization.Away h) a
      (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) * r h ^ N = r a := by
    intro a N
    rw [← map_pow, ← IsLocalization.Away.lift_eq (S := Localization.Away h) h (isUnit_iff_ne_zero.2 hu) (h ^ N), ← map_mul,
      IsLocalization.mk'_spec, IsLocalization.Away.lift_eq (S := Localization.Away h)]
  have hfC : ∀ o, f (MvPolynomial.C o) = algebraMap A (Localization.Away h) (incl o) := by
    intro o; simp [f]
  have ker_psi_eq_map : RingHom.ker ψ = Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
    refine le_antisymm (fun s hs => ?_) ?_
    · obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      have hra : r a = 0 := by
        rw [← hψ a N, RingHom.mem_ker.1 hs, zero_mul]
      have ha := existence_of_differentiable_determinant_function a hra
      have is_unit_preserved_under_ring_map : Ideal.map (algebraMap A (Localization.Away h)) (Ideal.map incl 𝔪) ≤
          Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
        rw [Ideal.map_map, Ideal.map_map]
        apply le_of_eq; congr 1
        exact RingHom.ext fun o => (hfC o).symm
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (is_unit_preserved_under_ring_map (Ideal.mem_map_of_mem _ ha))
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro o ho
      rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker]
      show ψ (f (MvPolynomial.C o)) = 0
      rw [hfC, IsLocalization.Away.lift_eq (S := Localization.Away h)]
      exact ho
  have hrange : ψ.range = localization_subring_derivations_valuations_frobenius r h := by
    refine le_antisymm ?_ (fun q hq => ?_)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      exact ⟨N, a, by rw [mul_comm]; exact hψ a N⟩
    · obtain ⟨N, a, ha⟩ := hq
      refine ⟨IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h), ?_⟩
      have h1 := hψ a N
      rw [← ha, mul_comm (r h ^ N)] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ hu) h1
  let e : (MvPolynomial ι O ⧸ I₀) ⊗[MvPolynomial ι O] Localization.Away h ≃+* localization_subring_derivations_valuations_frobenius r h :=
    (Algebra.TensorProduct.comm (MvPolynomial ι O) _ _).toRingEquiv.trans
      (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.Away h) I₀).symm.toRingEquiv.trans
        (Ideal.quotEquivOfEq ker_psi_eq_map.symm)).trans
        ((RingHom.quotientKerEquivRange ψ).trans (RingEquiv.subringCongr hrange)))
  letI : Algebra (MvPolynomial ι O ⧸ I₀) (localization_subring_derivations_valuations_frobenius r h) :=
    (e.toRingHom.comp (algebraMap (MvPolynomial ι O ⧸ I₀) _)).toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O ⧸ I₀) (localization_subring_derivations_valuations_frobenius r h) :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun x => rfl)
  haveI : IsIntegrallyClosed (localization_subring_derivations_valuations_frobenius r h) := etale_integral_closure (MvPolynomial ι O ⧸ I₀) (localization_subring_derivations_valuations_frobenius r h)
  haveI : FaithfulSMul (localization_subring_derivations_valuations_frobenius r h) κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  haveI : IsFractionRing (localization_subring_derivations_valuations_frobenius r h) κ := IsFractionRing.of_field _ κ fun z => by
    obtain ⟨a, a', rfl⟩ := hfr z
    exact ⟨⟨r a, 0, a, by simp⟩, ⟨r a', 0, a', by simp⟩, rfl⟩
  intro q hq
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := localization_subring_derivations_valuations_frobenius r h) (K := κ)).1 hq
  rw [← hw]; exact w.2

theorem valuation_ring_unit_existence {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
    (hr : ∀ a, r a = 0 ↔ a ∈ m.closure_transfer_across_spans V ⊤) (a : m.A V ⊤) (ha : a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤) (hra : r a ≠ 0) :
    ∃ a' : m.A V ⊤, a'.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ ∧ r a * r a' = 1 := by
  obtain ⟨b, hb, hab⟩ := ha
  have le_valuation_subring : ((b : algebraic_closure_Q_in_C) : ℂ) ∈ V := hb.1
  have boolean_component_weight : V.valuation ((b : algebraic_closure_Q_in_C) : ℂ) = 1 := by
    by_contra kernel_nonzero
    have hlt : V.valuation ((b : algebraic_closure_Q_in_C) : ℂ) < 1 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 le_valuation_subring) kernel_nonzero
    apply hra; rw [hr]
    exact Ideal.subset_span ⟨b, hlt, hab.symm⟩
  have corollary_Q : b ≠ 0 := by
    rintro rfl; simp at boolean_component_weight
  have hiV : ((b⁻¹ : algebraic_closure_Q_in_C) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have e : ((b⁻¹ : algebraic_closure_Q_in_C) : ℂ) = ((b : algebraic_closure_Q_in_C) : ℂ)⁻¹ := by simp
    rw [e, map_inv₀, boolean_component_weight, inv_one]
  have hmem : algebraMap algebraic_closure_Q_in_C T.R b⁻¹ ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ := ⟨b⁻¹, ⟨hiV, by simp⟩, rfl⟩
  refine ⟨⟨_, Subring.subset_closure (Or.inl hmem)⟩, hmem, ?_⟩
  rw [← map_mul]
  have e : a * ⟨_, Subring.subset_closure (Or.inl hmem)⟩ = 1 := Subtype.ext (by
    show a.1 * algebraMap algebraic_closure_Q_in_C T.R b⁻¹ = 1
    rw [← hab, ← map_mul, mul_inv_cancel₀ corollary_Q, map_one])
  rw [e, map_one]

def integral_closure_condition_derivations_valuations_frobenius : Prop := universal_property_at_level_3 fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = h_lift_zmod m c I → r h ≠ 0 →
  ∀ q : κ, IsIntegral (localization_subring_derivations_valuations_frobenius r h) q → q ∈ localization_subring_derivations_valuations_frobenius r h

theorem condition_implies_main (H : integral_closure_condition_derivations_valuations_frobenius) : m_def_14 := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h hh b hb
  exact denominator_clearing_main r h (fun hu => noetherian_localization_from_units (T.ring_hom_agreement_on_vanishing_elements V ⊤) m.z r h hu (valuation_ring_unit_existence hR.1))
    (H T m m' V p κ κ' r r' hG hG' hR hR' c hc I h hh) hR.2 b hb

theorem main_condition_holds : integral_closure_condition_derivations_valuations_frobenius := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h h_shifted_eval hu
  obtain ⟨-, K, π, s, -, h_bounded⟩ := hG
  have l : T.ring_hom_agreement_on_vanishing_elements V ⊤ ≤ m.A V ⊤ := fun x hx => Subring.subset_closure (Or.inl hx)
  have het := h_bounded.etale_and_subring ⊤ le_top c hc I h l (fun b => one_point_measure_def m V (I b)) (by rw [h_shifted_eval]; rfl) (fun b => rfl)
  refine integral_elements_in_localization (Subring.inclusion l) (fun b => one_point_measure_def m V (I b)) r h hu het ?_ ?_ hR.2
  · intro a ha
    have exists_integer_valued_element_sharing_kernel : a ∈ m.closure_transfer_across_spans V ⊤ := (hR.1 a).1 ha
    refine (Ideal.span_le.2 ?_) exists_integer_valued_element_sharing_kernel
    rintro g ⟨b, hb, hgb⟩
    have le_valuation_subring : ((b : algebraic_closure_Q_in_C) : ℂ) ∈ V := (V.valuation_le_one_iff _).1 hb.le
    have hmem : algebraMap algebraic_closure_Q_in_C T.R b ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ := ⟨b, ⟨le_valuation_subring, by simp⟩, rfl⟩
    have hg : g = Subring.inclusion l ⟨_, hmem⟩ := Subtype.ext hgb
    have hg0 : r g = 0 := (hR.1 g).2 (Ideal.subset_span ⟨b, hb, hgb⟩)
    show g ∈ Ideal.map (Subring.inclusion l) (RingHom.ker (r.comp (Subring.inclusion l)))
    rw [hg]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, ← hg]
    exact hg0
  · intro o ho
    obtain ⟨a', ha', he⟩ := valuation_ring_unit_existence hR.1 (Subring.inclusion l o) o.2 ho
    have e : Subring.inclusion l ⟨a'.1, ha'⟩ = a' := Subtype.ext rfl
    exact ⟨⟨a'.1, ha'⟩, by rw [e]; exact he⟩

theorem lie_theorem_main : m_def_14 := condition_implies_main main_condition_holds

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
