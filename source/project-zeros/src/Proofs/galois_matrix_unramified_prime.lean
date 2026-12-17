module
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Proofs.matroid_entropy_localization

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def basis_matrix_lift {R : Type} [CommRing R] [Module R O] (b : Module.Basis D R O) {ι κ : Type} (t : Matrix κ ι O) :
    Matrix (κ × D) (ι × D) R :=
  fun p q => b.repr (t p.1 q.1 * b q.2) p.2

def row {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) : Matrix Unit D R :=
  fun _ c => f (b c)

def basis_ring_hom_matrix {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) (κ : Type) [DecidableEq κ] :
    Matrix κ (κ × D) R :=
  fun k p => if k = p.1 then f (b p.2) else 0

def galois_action_matrix_field_valuation_galois {L : Type} [Field L] [Algebra ℚ L] (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) : Matrix D D ℚ :=
  fun a c => b.repr (σ (b c)) a

structure Pair (O : Type) [CommRing O] where
  P : Nat.Primes
  ι : O →+* algebraic_closure_zmod P

def Pair.ker_2 (p : Pair O) : Ideal O := RingHom.ker p.ι

theorem prime_in_ker {P : Nat.Primes} (ι : O →+* algebraic_closure_zmod P) : ((P : ℕ) : O) ∈ RingHom.ker ι := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

def good_function_structure_probabilistic_independence_bounds (L : Type) [Field L] [NumberField L] (P : Nat.Primes) : Prop :=
  ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr L

def wt (L : Type) [Field L] [NumberField L] (𝔓 : Ideal (𝓞 L)) : ℝ :=
  Real.log (Ideal.absNorm 𝔓 : ℝ) / (Module.finrank ℚ L : ℝ)

def ramification_index_log (L : Type) [Field L] [NumberField L] (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) : ℕ :=
  Nat.log P (Ideal.absNorm 𝔓)

abbrev vec_mod_q (D : Type) (q : ℕ) : Type := D → ZMod q

def lift_vec_to_O (b : Module.Basis D ℤ O) {q : ℕ} (x : vec_mod_q D q) : O := ∑ c, ((x c).val : ℤ) • b c

def frobenius_compatible (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (algebraic_closure_zmod P)) (S : A.M.Sub κ),
    finite_strict_complete_distance.is_pow_of_succ (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      finite_strict_complete_distance.is_pow_of_succ (M := (A.res P).M) ((A.red P S).map t)

end additive_combinatorics_sieve.Field
