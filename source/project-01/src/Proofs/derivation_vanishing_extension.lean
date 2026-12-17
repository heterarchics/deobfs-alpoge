import Proofs.homogeneous_injective_descent
import Proofs.valuation_subring_integrality_4
import Proofs.galois_fixed_base_field
import Proofs.homogeneous_polynomial_grading
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 16

namespace height_chain_conjectures.frame_data_structures
open MvPolynomial IntermediateField Matrix reduction_valuation_roth
noncomputable section

abbrev derivation_on_ideal_derivation_extension_algebraic (A : Type) [CommRing A] := Derivation ℤ A A
variable {k ι τ Ω A : Type} [Field k] [Field Ω] [CommRing A]

theorem existence_bounded_section [CharZero Ω] (ρ : A →+* Ω) (δ : A →+ Ω) (hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a)
    (h : ∀ a, ρ a = 0 → δ a = 0) : ∃ E : derivation_on_ideal_derivation_extension_algebraic Ω, ∀ a, E (ρ a) = δ a := by
  obtain ⟨E, hE⟩ := C.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance (RingHom.kerLift ρ) (RingHom.kerLift_injective ρ)
    (QuotientAddGroup.lift (RingHom.ker ρ).toAddSubgroup δ h) (by rintro ⟨a⟩ ⟨b⟩; exact hδ a b)
  exact ⟨.mk' E.f.toIntLinearMap E.mul, fun a => hE (Ideal.Quotient.mk _ a)⟩
theorem derivation_vanishes_on_algebraic_element_derivations_and_polynomial_descent [CharZero Ω] {F : Type} [Field F] [Algebra F Ω] (E : derivation_on_ideal_derivation_extension_algebraic Ω) (h : ∀ c, E (algebraMap F Ω c) = 0) {a : Ω}
    (ha : IsAlgebraic F a) : E a = 0 := by
  haveI := RingHom.charZero (algebraMap F Ω)
  let E' : Derivation F Ω Ω := .mk' ⟨⟨E, map_add E⟩, fun c x => by simp [Algebra.smul_def, h]⟩ E.leibniz
  have := E'.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    ((minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F a))
theorem power_product_in [CharZero Ω] [Algebra k Ω] (E : derivation_on_ideal_derivation_extension_algebraic Ω) (h : ∀ c, E (algebraMap k Ω c) = 0) {s : Set Ω} (hs : ∀ a ∈ s, E a = 0)
    {a : Ω} (ha : IsAlgebraic (adjoin k s) a) : E a = 0 := derivation_vanishes_on_algebraic_element_derivations_and_polynomial_descent E (fun ⟨c, hc⟩ => by
  show E c = 0
  induction hc using adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap x => exact h x
  | add x y _ _ a b => simp [a, b]
  | inv x _ a => simp [Derivation.leibniz_inv, a]
  | mul x y _ _ a b => simp [a, b]) ha
def CompatibleResidueMapClass (k₀ : Subfield k) (D : derivation_on_ideal_derivation_extension_algebraic k) : Prop := ∀ c ∈ k₀, D c = 0
theorem algebraically_closed_in_subfield.mem_2 [CharZero k] {k₀ : Subfield k} (h : algebraically_closed_in_subfield k₀) {c : k} (hc : ∀ D, CompatibleResidueMapClass k₀ D → D c = 0) : c ∈ k₀ :=
  h c (by_contra fun n => by
    obtain ⟨D, hD⟩ := existence_bounded_section (Polynomial.aeval (R := k₀) c).toRingHom ((Polynomial.aeval c).toLinearMap.comp
      Polynomial.derivative).toAddMonoidHom (fun a b => by simp; ring) fun a e => by simp [transcendental_iff.1 n a e]
    have := hD Polynomial.X
    simp [hc D fun a ha => show D (algebraMap k₀ k ⟨a, ha⟩) = 0 by simpa using hD (Polynomial.C ⟨a, ha⟩)] at this)
theorem exists_coeffwise_derivation_on_mv_polynomial (D : derivation_on_ideal_derivation_extension_algebraic k) (τ : Type) : ∃ E : derivation_on_ideal_derivation_extension_algebraic (MvPolynomial τ k), ∀ P α, (E P).coeff α = D (P.coeff α) := by
  classical
  have c : ∀ (P : MvPolynomial τ k) α, (∑ β ∈ P.support, monomial β (D (P.coeff β))).coeff α = D (P.coeff α) := fun P α => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  let f : MvPolynomial τ k →+ MvPolynomial τ k := AddMonoidHom.mk' (fun P => ∑ β ∈ P.support, monomial β (D (P.coeff β)))
    fun a b => MvPolynomial.ext _ _ fun α => by rw [c, MvPolynomial.coeff_add, MvPolynomial.coeff_add, c, c, map_add]
  have c' : ∀ P α, (f P).coeff α = D (P.coeff α) := c
  refine ⟨.mk' f.toIntLinearMap fun a b => MvPolynomial.ext _ _ fun α => ?_, c⟩
  show (f (a * b)).coeff α = (a * f b + b * f a).coeff α
  simp only [mul_comm b, MvPolynomial.coeff_add, coeff_mul, c', map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib,
    mul_comm (D _)]
def card_ge_three_bound (D : derivation_on_ideal_derivation_extension_algebraic k) : derivation_on_ideal_derivation_extension_algebraic (MvPolynomial τ k) := (exists_coeffwise_derivation_on_mv_polynomial D τ).choose
variable (D : derivation_on_ideal_derivation_extension_algebraic k)
theorem coeffwise_derivation_coeff (P : MvPolynomial τ k) (α) : (card_ge_three_bound D P).coeff α = D (P.coeff α) := (exists_coeffwise_derivation_on_mv_polynomial D τ).choose_spec P α
theorem coeffwise_derivation_on_constant (c : k) : card_ge_three_bound D (C c : MvPolynomial τ k) = C (D c) := by
  classical
  ext α; simp only [coeffwise_derivation_coeff, coeff_C]; split_ifs <;> simp
theorem coeffwise_derivation_on_variable (i : τ) : card_ge_three_bound D (X i : MvPolynomial τ k) = 0 := by
  classical
  ext α; simp only [coeffwise_derivation_coeff, coeff_X]; split_ifs <;> simp
theorem coeffwise_derivation_support_subset (P : MvPolynomial τ k) : (card_ge_three_bound D P).support ⊆ P.support := fun α h =>
  mem_support_iff.2 fun e => mem_support_iff.1 h (by rw [coeffwise_derivation_coeff, e, map_zero])
theorem coeffwise_derivation_preserves_homogeneity {P : MvPolynomial τ k} {n : ℕ} (h : P.IsHomogeneous n) : (card_ge_three_bound D P).IsHomogeneous n := fun _ e =>
  h (mem_support_iff.1 (coeffwise_derivation_support_subset D P (mem_support_iff.2 e)))
variable {D} [Algebra k A] {E : derivation_on_ideal_derivation_extension_algebraic A}
theorem coeffwise_derivation_aeval_identity (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) {y : τ → A} (hy : ∀ i, E (y i) = 0)
    (P : MvPolynomial τ k) : E (aeval y P) = aeval y (card_ge_three_bound D P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [coeffwise_derivation_on_constant, h]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, hy, coeffwise_derivation_on_variable]
theorem parametrized_family_existence [Fintype ι] (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) (y : ι → A) (P : MvPolynomial ι k) :
    E (aeval y P) = aeval y (card_ge_three_bound D P) + ∑ l, aeval y (pderiv l P) * E (y l) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [coeffwise_derivation_on_constant, h]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, coeffwise_derivation_on_variable, smul_eq_mul, map_add, pderiv_X, Pi.single_apply, add_mul,
      Finset.sum_add_distrib, mul_ite, apply_ite (aeval y), ite_mul, mul_zero, map_zero, zero_mul, mul_one, map_one,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    ring
theorem torus_embedding_data.ext [CharZero Ω] [Algebra k Ω] {k₀ : Subfield k} {w : τ → Ω} (h : torus_embedding_data k₀ w) (hD : CompatibleResidueMapClass k₀ D) :
    ∃ E : derivation_on_ideal_derivation_extension_algebraic Ω, (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ∀ i, E (w i) = 0 := by
  obtain ⟨E, hE⟩ := existence_bounded_section (aeval (R := k) w).toRingHom ((aeval (R := k) w).toRingHom.toAddMonoidHom.comp
    (card_ge_three_bound D).toLinearMap.toAddMonoidHom) (fun a b => by simp) fun P e => by_contra fun n => by
      obtain ⟨a, a1, a2, a3⟩ := h P _ e n
      exact a3 ((coeffwise_derivation_aeval_identity (E := D) (fun _ => rfl) (fun i => hD _ (a1 i)) P).symm.trans ((congrArg D a2).trans (map_zero D)))
  exact ⟨E, fun c => by simpa [coeffwise_derivation_on_constant] using hE (C c), fun i => by simpa [coeffwise_derivation_on_variable] using hE (X i)⟩
omit [Algebra k A] in
theorem derivation_ideal_ring_homomorphism {I : Set A} (hI : ∀ a ∈ I, E a ∈ I) (π : A →+* Ω) [CharZero Ω] (h0 : ∀ a ∈ I, π a = 0) {l : A} (hl : π l = 0)
    (m : ℕ) : ∀ s, l ^ m * s ∈ I → π s ≠ 0 → π (E l) = 0 := by
  induction m with
  | zero => exact fun s h n => (n (h0 s (by simpa using h))).elim
  | succ m ih =>
    refine fun s h n => by_contra fun n' => n' (ih ((m + 1 : ℕ) * E l * s + l * E s) ?_ ?_)
    · convert hI _ h using 1
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
    · simp only [map_add, map_mul, hl, zero_mul, add_zero, map_natCast]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero) n') n

end
end height_chain_conjectures.frame_data_structures
