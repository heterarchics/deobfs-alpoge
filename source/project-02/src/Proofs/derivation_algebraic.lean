import Proofs.transcendental_degree_conjectures

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField derivation_extension_lattice_reduction
open scoped Classical

private theorem derivation_vanishes_on_algebraic_elements_transcendental_degree_main_implications {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (D : Derivation ℤ Ω Ω) (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) :
    D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem frame_transfer_conjecture_from_bundled_structure : extended_scheme_implies_frame_transfer := by
  intro extended_scheme_structure_instance g hg Ω F _ _ _ _ hG Ω' F' _ _ _ _ _ i j hj X'
  have := hG.def_X
  have := hG.alg
  obtain ⟨closure_ext_witness, h_ratio_well_def, -⟩ := extended_scheme_structure_instance.ext.1 Ω F Ω' F' i.toRingHom j hj
  have : alg_closed_char_zero_with_transcendental_ext Ω' F' := closure_ext_witness
  have hgg : genus_2 Ω' F' = g := by rw [h_ratio_well_def, hG.v_rank_eq_g]
  have : FaithfulSMul ℂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hc := hy.cardinalMk_eq_trdeg
  rw [hG.dim, Cardinal.mk_eq_nat_iff] at hc
  obtain ⟨e⟩ := hc
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card ι = 3 * g - 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  choose d moller_character_formula hdy using fun l : ι =>
    ((extended_scheme_structure_instance.derive ℂ Ω).1 ι y hy 0 (fun m => if m = l then 1 else 0)).exists
  letI : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℂ Ω).injective
  have : FaithfulSMul Ω Ω' := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' Ω Ω'
  choose d' d_prime_prop d_prime using fun l : ι =>
    ((extended_scheme_structure_instance.derive Ω Ω').1 κ z hz ((Algebra.linearMap Ω Ω').compDer (d l)) 0).exists
  have d_commute : ∀ l c, d' l (i c) = i (d l c) := fun l c => d_prime_prop l c
  have h_jacobian_comp : ∀ l, linear_constraints (d' l) := by
    intro l w
    have h1 : algebraMap ℂ Ω' w = i (algebraMap ℂ Ω w) := (i.commutes w).symm
    rw [h1, d_commute l, moller_character_formula l w]
    simp
  have bounded_integer_matrix_span : ∀ c : ι → Ω', Flat F' (∑ l, c l • d' l) → c = 0 := by
    intro c hc
    have alg_hom_result := extended_scheme_structure_instance.sieve_swap_invariance Ω' F' (by omega) _ (by
      intro w
      simp [fun l => h_jacobian_comp l w]) hc
    letI : Algebra (finite_set_of_pullbacks Ω F) Ω' := (i.toRingHom.comp (algebraMap (finite_set_of_pullbacks Ω F) Ω)).toAlgebra
    have : CharZero (finite_set_of_pullbacks Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    let ι₀ : Ω →ₐ[finite_set_of_pullbacks Ω F] Ω' := { i.toRingHom with commutes' := fun μ => rfl }
    have h_forall_b_y : ∀ x : Ω, (∑ l, c l • d' l) (i x) = 0 := by
      intro x
      exact derivation_vanishes_on_algebraic_elements_transcendental_degree_main_implications (K := finite_set_of_pullbacks Ω F) _
        (fun μ => alg_hom_result _ (extended_scheme_structure_instance.complex_ext_aut_fixed_pts Ω F Ω' F' i j hj μ.1 μ.2 1).1)
        ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι₀)
    funext m
    have h1 := h_forall_b_y (y m)
    simp [d_commute, hdy] at h1
    simpa using h1
  intro q hq h
  choose a ha using fun l => ((extended_scheme_structure_instance.pairing Ω' F' X').1 (d' l) 0).exists
  exact (extended_scheme_structure_instance.square Ω' F' X' ι d' a (by omega) (by rw [hcard, hgg]; omega)
    (fun l => (ha l).1)).1 bounded_integer_matrix_span q hq (fun l => h _ _ (ha l).1)

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
