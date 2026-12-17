import Mathlib

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.conjugated_derivations_and_germs

open Filter Polynomial

abbrev germ_at_infinity_conjugated_derivations_and_germs (β : Type) : Type := Germ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) β

variable {A B : Type}

def germ_map_of_ring_hom_sequence [Semiring A] [Semiring B] (φ : ℕ → A →+* B) : germ_at_infinity_conjugated_derivations_and_germs A →+* germ_at_infinity_conjugated_derivations_and_germs B where
  toFun g := Germ.map₂ (fun (ψ : A →+* B) a => ψ a) (φ : germ_at_infinity_conjugated_derivations_and_germs (A →+* B)) g
  map_one' := congrArg (fun g : ℕ → B => (g : germ_at_infinity_conjugated_derivations_and_germs B)) (funext fun n => map_one (φ n))
  map_mul' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : germ_at_infinity_conjugated_derivations_and_germs B)) (funext fun n => map_mul (φ n) (a n) (b n))
  map_zero' := congrArg (fun g : ℕ → B => (g : germ_at_infinity_conjugated_derivations_and_germs B)) (funext fun n => map_zero (φ n))
  map_add' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : germ_at_infinity_conjugated_derivations_and_germs B)) (funext fun n => map_add (φ n) (a n) (b n))

theorem germ_map_of_ring_hom_sequence_apply [Semiring A] [Semiring B] (φ : ℕ → A →+* B) (a : ℕ → A) :
    germ_map_of_ring_hom_sequence φ (a : germ_at_infinity_conjugated_derivations_and_germs A) = ((fun n => φ n (a n) : ℕ → B) : germ_at_infinity_conjugated_derivations_and_germs B) := rfl

def const_map_witt_vector_valuation_filtration_2 (A : Type) [Semiring A] : A →+* germ_at_infinity_conjugated_derivations_and_germs A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ℕ A)

theorem constant_germ_eq_const_fun [Semiring A] (a : A) : const_map_witt_vector_valuation_filtration_2 A a = ((fun _ => a : ℕ → A) : germ_at_infinity_conjugated_derivations_and_germs A) := rfl

theorem injective_germ_of_injective_family [Semiring A] [Semiring B] (φ : ℕ → A →+* B)
    (h : ∀ n, Function.Injective (φ n)) : Function.Injective (germ_map_of_ring_hom_sequence φ) := by
  intro a b
  refine Germ.inductionOn₂ a b fun a b hab => ?_
  rw [germ_map_of_ring_hom_sequence_apply, germ_map_of_ring_hom_sequence_apply, Germ.coe_eq] at hab
  exact Germ.coe_eq.mpr (hab.mono fun n hn => h n hn)

theorem germ_div_eq_pointwise_div {F : Type} [Field F] (a b : ℕ → F) :
    ((fun n => a n / b n : ℕ → F) : germ_at_infinity_conjugated_derivations_and_germs F) = (a : germ_at_infinity_conjugated_derivations_and_germs F) / b := rfl

theorem germ_eq_implies_infinite_agreement {a b : ℕ → A} (h : (a : germ_at_infinity_conjugated_derivations_and_germs A) = b) : {n | a n = b n}.Infinite :=
  fun hf => hf.notMem_hyperfilter (Germ.coe_eq.mp h)

def polynomial_germ_eval_hom (A : Type) [CommSemiring A] : (germ_at_infinity_conjugated_derivations_and_germs A)[X] →+* germ_at_infinity_conjugated_derivations_and_germs A[X] :=
  eval₂RingHom (germ_map_of_ring_hom_sequence fun _ => C) (const_map_witt_vector_valuation_filtration_2 _ X)

theorem coeff_map_germ_polynomial_eval [CommSemiring A] (p : (germ_at_infinity_conjugated_derivations_and_germs A)[X]) (k : ℕ) :
    Germ.map (fun q : A[X] => q.coeff k) (polynomial_germ_eval_hom A p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq]
    refine Germ.inductionOn₂ (polynomial_germ_eval_hom A p) (polynomial_germ_eval_hom A q) fun a b => ?_
    exact congrArg (fun g : ℕ → A => (g : germ_at_infinity_conjugated_derivations_and_germs A)) (funext fun n => coeff_add _ _ _)
  | monomial m a =>
    refine Germ.inductionOn a fun a => ?_
    rw [polynomial_germ_eval_hom, coe_eval₂RingHom, eval₂_monomial, germ_map_of_ring_hom_sequence_apply, constant_germ_eq_const_fun, ← Germ.coe_pow,
      ← Germ.coe_mul, Germ.map_coe, coeff_monomial]
    by_cases hk : m = k
    · subst hk
      simp only [↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : germ_at_infinity_conjugated_derivations_and_germs A)) (funext fun n => by simp)
    · simp only [hk, ↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : germ_at_infinity_conjugated_derivations_and_germs A)) (funext fun n => by simp [coeff_X_pow, Ne.symm hk])

theorem polynomial_germ_eval_injective [CommRing A] : Function.Injective (polynomial_germ_eval_hom A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  rw [← coeff_map_germ_polynomial_eval, hp, Polynomial.coeff_zero]
  exact congrArg (fun g : ℕ → A => (g : germ_at_infinity_conjugated_derivations_and_germs A)) (funext fun _ => Polynomial.coeff_zero k)

theorem transcendental_eval_injective {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) :
    Function.Injective (eval₂RingHom (germ_map_of_ring_hom_sequence fun _ => algebraMap Ω F) (t : germ_at_infinity_conjugated_derivations_and_germs F)) := by
  have he : eval₂RingHom (germ_map_of_ring_hom_sequence fun _ => algebraMap Ω F) (t : germ_at_infinity_conjugated_derivations_and_germs F) =
      (germ_map_of_ring_hom_sequence fun n => eval₂RingHom (algebraMap Ω F) (t n)).comp (polynomial_germ_eval_hom Ω) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · refine Germ.inductionOn a fun a => ?_
      simp [polynomial_germ_eval_hom, germ_map_of_ring_hom_sequence_apply]
    · simp [polynomial_germ_eval_hom, constant_germ_eq_const_fun, germ_map_of_ring_hom_sequence_apply]
  rw [he]
  refine (injective_germ_of_injective_family _ fun n => ?_).comp polynomial_germ_eval_injective
  have := transcendental_iff_injective.mp (ht n)
  exact fun a b h => this (by simpa [aeval_def] using h)

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.conjugated_derivations_and_germs
