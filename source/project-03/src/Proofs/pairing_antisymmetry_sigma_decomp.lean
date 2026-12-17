import Proofs.bilinear_integrality_criterion
import Proofs.standard_etale_chart

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M]
  {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n)} {θ' : pair_of_rational_vectors n' → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {Φ' : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n' ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n')} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem pairing_antisymmetric_sigma_decomposition_and_lattice (a b : pair_of_rational_vectors n) : alternating_dot_product a b = -alternating_dot_product b a := by simp [alternating_dot_product, dotProduct_comm]

theorem subgroup_membership_criterion {l : ℕ} (relative_measure_of_cell_submodule : l ≠ 0) {Q : AddSubgroup (pair_of_rational_vectors n)} (h : vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n ≤ Q) {x : pair_of_rational_vectors n}
    (hx : l • x ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) (k : ∀ b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n, (∀ y ∈ Q, l • y ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n → ∃ z : ℤ, alternating_dot_product b y = z) →
      ∃ z : ℤ, alternating_dot_product x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : pair_of_rational_vectors n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 relative_measure_of_cell_submodule
  have key : ∀ y : pair_of_rational_vectors n, l • y ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n → (f y = 0 ↔ ∃ z : ℤ, alternating_dot_product y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := integer_valued_sequences.mem_2.1 hy
    choose u hu using h1
    choose v boolean_component_weight using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace boolean_component_weight : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (boolean_component_weight i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : pair_of_rational_vectors n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : pair_of_rational_vectors n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← boolean_component_weight] <;>
        field_simp
    have e' : alternating_dot_product y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [alternating_dot_product, dotProduct, ← hu, ← boolean_component_weight, mul_assoc, mul_left_comm]
    have : f y = (alternating_dot_product y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n → ∃ z : ℤ, alternating_dot_product (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [pairing_antisymmetric_sigma_decomposition_and_lattice, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (integrality_criterion_sigma_decomposition_and_lattice fun y a => q y (h a) (nsmul_mem a l)) q))

end sigma_decomposition_and_lattice
