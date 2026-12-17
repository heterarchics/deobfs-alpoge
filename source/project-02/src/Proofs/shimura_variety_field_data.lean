import Proofs.laurent_series_valuation_4

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField

structure compatible_field_extension {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (i : k →+* k') (j : F →+* F') : Prop where
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  gen : adjoin k' (Set.range j) = ⊤
  free : ∃ x, Transcendental k' (j x)

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def finite_set_of_pullbacks : IntermediateField ℂ Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), compatible_field_extension i.toRingHom j → compatible_field_extension e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

structure good_hypothesis (g : ℕ) : Prop where
  def_X : alg_closed_char_zero_with_transcendental_ext Ω F
  v_rank_eq_g : genus_2 Ω F = g
  dim : Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ)
  alg : Algebra.IsAlgebraic (finite_set_of_pullbacks Ω F) Ω

def exists_shimura_data_for_all_genus : Prop :=
  ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F), good_hypothesis Ω F g

def canonical_field_finitely_generated_bound : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F],
  2 ≤ genus_2 Ω F → (finite_set_of_pullbacks Ω F).FG ∧ Algebra.trdeg ℂ (finite_set_of_pullbacks Ω F) ≤ (3 * genus_2 Ω F - 3 : ℕ)

end bounded_height_framework.reduced_basis_valuation
