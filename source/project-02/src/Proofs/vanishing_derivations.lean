import Proofs.flat_derivation_extension
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds

open bounded_height_framework.reduced_basis_valuation

def vanishing_derivations_submodule (Ω : Type) [Field Ω] [Algebra ℂ Ω] : Submodule Ω (Derivation ℤ Ω Ω) where
  carrier := {d | linear_constraints d}
  add_mem' := by
    intro a b ha hb c
    rw [Derivation.add_apply, ha c, hb c, add_zero]
  zero_mem' := by
    intro c
    rfl
  smul_mem' := by
    intro r d hd c
    rw [Derivation.smul_apply, hd c, smul_zero]

private theorem derivation_vanishing_on_transcendence_basis_is_zero (hD : derivation_nondegeneracy) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    {y : ι → Ω} (hy : IsTranscendenceBasis ℂ y) {d : Derivation ℤ Ω Ω} (hd : linear_constraints d)
    (h0 : ∀ i, d (y i) = 0) : d = 0 := by
  obtain ⟨e, -, he⟩ := (hD ℂ Ω).1 ι y hy 0 0
  have h1 := he d ⟨fun c => by rw [hd c]; rfl, fun i => by rw [h0 i]; rfl⟩
  have h2 := he 0 ⟨fun c => rfl, fun i => rfl⟩
  rw [h1, h2]

theorem vanishing_derivations_finite_dimensional (hD : derivation_nondegeneracy) (Ω : Type) [Field Ω] [Algebra ℂ Ω] {s : ℕ}
    (hs : Algebra.trdeg ℂ Ω = s) :
    Module.Finite Ω (vanishing_derivations_submodule Ω) ∧ Module.finrank Ω (vanishing_derivations_submodule Ω) = s := by
  have : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).mpr (algebraMap ℂ Ω).injective
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hcard : Cardinal.mk ι = s := hy.cardinalMk_eq_trdeg.trans hs
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := s))
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = s := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let f : vanishing_derivations_submodule Ω →ₗ[Ω] (ι → Ω) :=
    { toFun := fun d i => (d : Derivation ℤ Ω Ω) (y i)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      exact derivation_vanishing_on_transcendence_basis_is_zero hD hy d.2 (fun i => congrFun hd i)
    · intro v
      obtain ⟨e, ⟨he1, e2_intertwining⟩, -⟩ := (hD ℂ Ω).1 ι y hy 0 v
      exact ⟨⟨e, fun c => by rw [he1 c]; rfl⟩, funext fun i => e2_intertwining i⟩
  let eqv := LinearEquiv.ofBijective f hbij
  refine ⟨Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq, Module.finrank_fintype_fun_eq_card, hc]

private def kernel_of_derivation_frame_existence_construction {Ω : Type} [Field Ω] [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) (hd : linear_constraints d) :
    IntermediateField ℂ Ω where
  carrier := {z | d z = 0}
  mul_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => hd c
  inv_mem' := by
    intro a ha
    change d a = 0 at ha
    change d a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem derivation_vanishing_on_algebraic_set_is_zero (hD : derivation_nondegeneracy) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S : Set Ω)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ S) Ω) (d : Derivation ℤ Ω Ω)
    (hd : linear_constraints d) (hS : ∀ z ∈ S, d z = 0) : d = 0 := by
  set K := IntermediateField.adjoin ℂ S
  have hK : K ≤ kernel_of_derivation_frame_existence_construction d hd := IntermediateField.adjoin_le_iff.mpr hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  ext z
  have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
  exact ((hD K Ω).2 z).mp hz d (fun c => hK c.2)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem valuation_of_zero_is_zero_derivation_lifts_and_valuation_bounds : (0 : divisor_data k F).degree_2 = 0 := by
  simp [divisor_data.degree_2]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) :
    divisor_data.degree_2 (Finsupp.single P n) = n := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_single_index rfl

theorem frame_rank_formula_derivation_lifts_and_valuation_bounds (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) :
    (Module.finrank k (X.R 2 0) : ℤ) = 3 * genus_2 k F - 3 + Module.finrank k (X.R (-1) 0) := by
  have h := hL.linear_dim_growth k F X ((2 : ℤ) • X.K + 0)
  have hK := hL.rank_formula_3 k F X
  have hE : X.K - ((2 : ℤ) • X.K + 0) = (-1 : ℤ) • X.K + 0 := by abel
  rw [hE, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, valuation_of_zero_is_zero_derivation_lifts_and_valuation_bounds, hK] at h
  unfold Frame.R
  linarith

theorem rank_of_finsupp_module (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {N : ℕ}
    (hN : 2 * (genus_2 k F : ℤ) - 2 < N) :
    (Module.finrank k (bounded_element_submodule k (Finsupp.single P (N : ℤ))) : ℤ) = N + 1 - genus_2 k F := by
  have h := hL.finrank_degree k F (Finsupp.single P (N : ℤ)) (by rw [witt_vector_single_valuation]; exact hN)
  rw [witt_vector_single_valuation] at h
  exact h

theorem torsion_point_exponential (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {N : ℕ} (hN : 2 * genus_2 k F ≤ N + 1) :
    ∃ u ∈ bounded_element_submodule k (Finsupp.single P ((N + 1 : ℕ) : ℤ)), ¬ P.upper_tail_sup (-N) u := by
  have hE : Finsupp.single P ((N + 1 : ℕ) : ℤ) - Finsupp.single P 1 = Finsupp.single P (N : ℤ) := by
    rw [← Finsupp.single_sub]
    congr 1
    push_cast
    ring
  have h := hL.rank_decrease k F (Finsupp.single P ((N + 1 : ℕ) : ℤ)) P (by rw [witt_vector_single_valuation]; exact_mod_cast hN)
  rw [hE] at h
  by_contra hno
  push Not at hno
  have hle : bounded_element_submodule k (Finsupp.single P ((N + 1 : ℕ) : ℤ)) ≤ bounded_element_submodule k (Finsupp.single P (N : ℤ)) := by
    intro u hu
    have hu' := (hL.valuation_ring_membership k F _ u).mp hu
    rw [hL.valuation_ring_membership k F]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simpa using hno u hu
    · simpa [Finsupp.single_apply, Ne.symm hQ] using hu' Q
  have : FiniteDimensional k (bounded_element_submodule k (Finsupp.single P (N : ℤ))) := hL.h_finite_dim_7 k F _
  have := Submodule.finrank_mono hle
  omega

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds
