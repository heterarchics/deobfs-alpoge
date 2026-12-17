import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset Polynomial IntermediateField
open scoped NNReal Classical

namespace derivation_vanishing

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem chi_norm_sq_vanishes (t : Ω) (hb : transcendental_extension_setup L t) (δ : Derivation ℤ Ω Ω)
    (hL : ∀ c, δ (algebraMap L Ω c) = 0) (ht : δ t = 0) (x : Ω) : δ x = 0 := by
  have := hb.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero L⟮t⟯ := (algebraMap L⟮t⟯ Ω).charZero
  have := hb.alg
  let S : IntermediateField L Ω :=
    { carrier := {x | δ x = 0}
      mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a * b) = 0 by
        rw [δ.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a + b) = 0 by
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := hL
      inv_mem' := fun a (ha : δ a = 0) => show δ a⁻¹ = 0 by
        rw [δ.leibniz_inv, ha, smul_zero] }
  have hle : L⟮t⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.2 ht
  have hK : ∀ y : L⟮t⟯, δ (algebraMap L⟮t⟯ Ω y) = 0 := fun y => hle y.2
  let D : Derivation L⟮t⟯ Ω Ω := Derivation.mk' ⟨⟨fun y => δ y, fun a b => map_add δ a b⟩, fun k y => by
    simp only [Algebra.smul_def, δ.leibniz, hK, Algebra.algebraMap_self, RingHom.id_apply,
      mul_zero, add_zero]⟩
    fun a b => δ.leibniz a b
  have hsep : (minpoly L⟮t⟯ x).Separable := Algebra.IsSeparable.isSeparable L⟮t⟯ x
  have h0 := D.map_aeval (minpoly L⟮t⟯ x) x
  rw [minpoly.aeval, map_zero] at h0
  have kernel_nonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval L⟮t⟯ x)
  have h1 : aeval x (derivative (minpoly L⟮t⟯ x)) * δ x = 0 := by
    rw [← smul_eq_mul]; exact h0.symm
  exact (mul_eq_zero.1 h1).resolve_left kernel_nonzero

theorem greedy_fix (t : Ω) (hb : transcendental_extension_setup L t) (N : finite_intermediate_fields L t) (c : Ω) (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) :
    c ∈ N.1 := by
  have := hb.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have := hb.alg
  have := hb.closed
  have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
  have : Normal N.1 Ω :=
    normal_iff.2 fun x => ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := ⟨⟩
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := N.1) c).2 h)
  exact y.2

end derivation_vanishing

theorem galois_stable_factorization_holds : main_implication_8_extended_scheme_cofinal_bounds := by
  intro _ L Ω _ _ _ t hb N
  refine ⟨derivation_vanishing.greedy_fix t hb N, fun d hd tower_degree_lower_bound => ?_⟩
  have h_shift_integrality : ∀ c, algebraMap L Ω c ∈ N.1 := fun c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
  have applied_result : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hcomm : ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c) := by
    intro γ
    have hfix : ∀ a ∈ N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have numerator_block_neg : ∀ a ∈ N.1, γ.symm a = a := fun a ha => γ.symm_apply_eq.2 (hfix a ha).symm
    let d_composed : Derivation ℤ Ω Ω := Derivation.mk' ⟨⟨fun x => γ.symm (d (γ x)), fun x y => by simp⟩,
      fun n x => by simp⟩ fun x y => by
        change γ.symm (d (γ (x * y))) = x * γ.symm (d (γ y)) + y * γ.symm (d (γ x))
        rw [map_mul, d.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, γ.symm_apply_apply,
          γ.symm_apply_apply]
    have h_d_card_le : ∀ x, d_composed x = γ.symm (d (γ x)) := fun x => rfl
    have key := derivation_vanishing.chi_norm_sq_vanishes t hb (d_composed - d) (fun c => by
      obtain ⟨c', hc'⟩ := tower_degree_lower_bound c
      rw [Derivation.coe_sub, Pi.sub_apply, h_d_card_le, hfix _ (h_shift_integrality c), hc', numerator_block_neg _ (h_shift_integrality c'), sub_self]) (by
      rw [Derivation.coe_sub, Pi.sub_apply, h_d_card_le, hfix _ applied_result]
      rcases hd with h | h <;> simp [h])
    intro c
    have h2 := key c
    rw [Derivation.coe_sub, Pi.sub_apply, h_d_card_le, sub_eq_zero] at h2
    exact γ.symm_apply_eq.1 h2
  refine ⟨fun c hc => derivation_vanishing.greedy_fix t hb N (d c) fun γ => ?_, hcomm⟩
  rw [← hcomm γ c, show γ c = c from γ.commutes ⟨c, hc⟩]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
