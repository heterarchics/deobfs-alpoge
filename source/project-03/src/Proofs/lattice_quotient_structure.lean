import Proofs.proportional_stability_cover
import Proofs.schematization_data

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry MvPolynomial galois_stabilizer_arithmetic kz_exponential_property Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure group_action_frame (k : intermediate_field_Q_galois_stabilizer_arithmetic) {G ι : Type} [MulAction (stabilizer_of_intermediate_field k) G] (x : G → ι → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : algebraic_closure_Q_galois_stabilizer_arithmetic), x a = c • x b → a = b
  smul : ∀ (g : stabilizer_of_intermediate_field k) a, ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic, y ≠ 0 → (∀ p : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic,
    (∀ a (c : algebraic_closure_Q_galois_stabilizer_arithmetic), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : algebraic_closure_Q_galois_stabilizer_arithmetic), y = c • x a
  irreducible_of_monic_mod_maximal : ∀ p q : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ a (c : algebraic_closure_Q_galois_stabilizer_arithmetic), eval (c • x a) (p * q) = 0) →
    (∀ a (c : algebraic_closure_Q_galois_stabilizer_arithmetic), eval (c • x a) p = 0) ∨ ∀ a (c : algebraic_closure_Q_galois_stabilizer_arithmetic), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure complex_analytic_structure (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  derivative_injectivity : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  q_bounded_closed_is_compact : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic), f z = c • fun i => e (y i)

def ring_aut_compatibility {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure surjective_lattice_quotient_structure (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {k : intermediate_field_Q_galois_stabilizer_arithmetic} (A : proper_integral_group_object_galois_stabilizer_arithmetic k) {ι : Type} (c : affine_cover_data_vanishing_ideal_cone_geometry A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ tree_truncation_data A (e.comp (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.solution_point_data (u z).additive_spec_hom_left_component (f z)

end vanishing_ideal_cone_geometry
