import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Proofs.compatible_morphism_props

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev phase_space_pair (n : Type) : Type := (n → ℝ) × (n → ℝ)

def valid_kahler_potential (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def complex_exponential_factor (t : ℂ) : ℂ := exp (Real.pi * I * t)

def embed_real_to_complex_gaussian_sum_identities (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def shifted_momentum (Ω : Matrix n n ℂ) (a : phase_space_pair n) : n → ℂ :=
  Ω *ᵥ embed_real_to_complex_gaussian_sum_identities a.1 + embed_real_to_complex_gaussian_sum_identities a.2

def symplectic_form_gaussian_sum_identities (a b : phase_space_pair n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def cast_integer_to_real_pair (l : (n → ℤ) × (n → ℤ)) : phase_space_pair n := (fun i => l.1 i, fun i => l.2 i)

def rational_phase_space_point (a : phase_space_pair n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = cast_integer_to_real_pair l

def oscillatory_integrand_class (Ω : Matrix n n ℂ) (k : ℝ) (F : phase_space_pair n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = complex_exponential_factor (k * (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) * f (shifted_momentum Ω a)

noncomputable def gauss_kernel_twist (k : ℝ) (b : phase_space_pair n) (F : phase_space_pair n →
    ℂ) (a : phase_space_pair n) : ℂ := complex_exponential_factor (k * symplectic_form_gaussian_sum_identities b a) * F (a + b)

noncomputable def gauss_sum_theta (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, complex_exponential_factor ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def gauss_sum_shifted (Ω : Matrix n n ℂ) (a : phase_space_pair n) : ℂ :=
  complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a) * gauss_sum_theta Ω (shifted_momentum Ω a)

noncomputable def scale_lattice_point {m : ℕ} (b : pair_of_fin_functions n m) : phase_space_pair n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def gauss_sum_eval_scaled (m : ℕ) (Ω : Matrix n n ℂ) (a : phase_space_pair n)
    (b : pair_of_fin_functions n m) : ℂ :=
  gauss_kernel_twist 1 (scale_lattice_point b) (gauss_sum_shifted Ω) ((m : ℝ) • a)

noncomputable def gauss_sum_full_term (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : pair_of_fin_functions n m) : ℂ :=
  complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities (scale_lattice_point b).1 ⬝ᵥ (shifted_momentum Ω (scale_lattice_point b) +
    (2 * m : ℂ) • z)) * gauss_sum_theta Ω ((m : ℂ) • z + shifted_momentum Ω (scale_lattice_point b))

end multivariate_polynomial_homogeneous.gaussian_sum_identities

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev rational_pair_type (n : Type) : Type := (n → ℚ) × (n → ℚ)

def rational_symplectic_form (a b : rational_pair_type n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def integer_lattice_subgroup (n : Type) : AddSubgroup (rational_pair_type n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def scale_lattice_point_rat {m : ℕ} (b : pair_of_fin_functions n m) : rational_pair_type n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def cast_rat_to_real_pair (a : rational_pair_type n) : phase_space_pair n := (fun i => a.1 i, fun i => a.2 i)

structure weil_representation_structure (r : ℕ) (e : ℚ → k) (θ : rational_pair_type n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  almost_everywhere_main_result : ∀ a, ∀ l ∈ integer_lattice_subgroup n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + rational_symplectic_form a l) * θ a
  exists_beta_product_norm_inequality : ∃ c : pair_of_fin_functions n r → ℚ, ∀ a : Fin (2 * r) → rational_pair_type n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j)) * ∏ i,
        θ (a i + scale_lattice_point_rat b)

def theta_nonvanishing_gaussian_sum_identities (r : ℕ) (θ : rational_pair_type n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ integer_lattice_subgroup n ∧ θ (a + b) ≠ 0

def weil_summand (m : ℕ) (e : ℚ → k) (θ : rational_pair_type n → k) (a : rational_pair_type n) (b : pair_of_fin_functions n m) :
    k :=
  e (rational_symplectic_form (scale_lattice_point_rat b) (m • a)) * θ (m • a + scale_lattice_point_rat b)

end multivariate_polynomial_homogeneous.gaussian_sum_identities

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def weil_galois_action {k : Type} [Field k] (E : ℚ → k) (θ : rational_pair_type n → k) (g : k → k) (N : ℕ)
    (U : rational_pair_type n →ₗ[ℚ] rational_pair_type n) : Prop :=
  (∀ l ∈ integer_lattice_subgroup n, U l ∈ integer_lattice_subgroup n) ∧ ∀ a, N • a ∈ integer_lattice_subgroup n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ integer_lattice_subgroup n → g (E (rational_symplectic_form a b)) = E (rational_symplectic_form (U a) (U b))

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}

def _root_.multivariate_polynomial_homogeneous.differentiable_lattice_structure.symplectic_matrix_action {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def all_m_th_roots_are_primitive (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end multivariate_polynomial_homogeneous.gaussian_sum_identities

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem weighted_homogeneous_eval_scaling_gaussian_sum_identities {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities
