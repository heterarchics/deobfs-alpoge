module
public import Proofs.frobenius_det_vanishing

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

structure torsion_valuation_setup (k : Type) [Field k] where
  Base : Type
  Red : Type
  noether_normalization_data : Type
  Func : Type
  witt_vector_height_bounds : Type
  Frame : Type
  Coord : Type
  [frame_subring : CommRing Base]
  [inst_comm_ring : CommRing Red]
  [algebra_instance_9 : Algebra k Red]
  [h_fintype_monic : Fintype witt_vector_height_bounds]
  [h_func_finite : Fintype Func]
  [coord_fintype : Fintype Coord]
  [h_decidable_eq_8 : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  aux_threshold : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [cohomology_at_zero : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  dim_nat : ℕ
  jacobian_grade : ∀ f, red (jacobian f) ∈ grade dim_nat
  graded_degree : ℤ
  helper_composition_qt : ℤ
  degree_field : ℤ

attribute [instance] torsion_valuation_setup.frame_subring torsion_valuation_setup.inst_comm_ring torsion_valuation_setup.algebra_instance_9 torsion_valuation_setup.h_fintype_monic
  torsion_valuation_setup.h_func_finite torsion_valuation_setup.coord_fintype torsion_valuation_setup.h_decidable_eq_8 torsion_valuation_setup.cohomology_at_zero

variable {k : Type} [Field k]

abbrev torsion_valuation_setup.rational_approximation_data (𝒮 : torsion_valuation_setup k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.witt_vector_height_bounds)

def torsion_valuation_setup.action_2 (𝒮 : torsion_valuation_setup k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.graded_degree + (𝒮.dim + 𝒮.rank) * 𝒮.helper_composition_qt +
    p * (𝒮.degree_field + 𝒮.dim * 𝒮.dim_nat)

structure presentation_data_descent_data_frobenius_lifting (𝒮 : torsion_valuation_setup k) (R : Type) [CommRing R] [Algebra k R] where
  poly_system_type : Type
  Lift : Type
  Total : Type
  [comm_ring_inst : CommRing poly_system_type]
  [comm_ring_lift : CommRing Lift]
  [h_total_ring : CommRing Total]
  [alg_ooL_K_prime_2 : Algebra 𝒮.Base poly_system_type]
  [liftAlgebra : Algebra poly_system_type Lift]
  [alg_instance_6 : Algebra R Total]
  lattice_polarization_property : descent_data_descent_data_frobenius_lifting 𝒮.dim 𝒮.order 𝒮.aux_threshold 𝒮.noether_normalization_data poly_system_type Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  base_eq_coord : ∀ t, lattice_polarization_property.base (algebraMap 𝒮.Base poly_system_type t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ poly_system_type
  formally_smooth_4 : Algebra.FormallySmooth 𝒮.Base poly_system_type
  comm_ring_polynomial_derivative_structure : ∀ f, kaehler_derivation_splitting ℤ (fun i => algebraMap 𝒮.Base poly_system_type (𝒮.frame f i))
    (algebraMap 𝒮.Base poly_system_type (𝒮.jacobian f))
  dual_number_component_extraction : lattice_polarization_property.dual_basis_data_structure_descent_data_morphisms_pole_submodules 𝒮.Func 𝒮.witt_vector_height_bounds
  unit_valued_at_one : dual_number_component_extraction.matrix_column_space 𝒮.rank

attribute [instance] presentation_data_descent_data_frobenius_lifting.comm_ring_inst presentation_data_descent_data_frobenius_lifting.comm_ring_lift presentation_data_descent_data_frobenius_lifting.h_total_ring presentation_data_descent_data_frobenius_lifting.alg_ooL_K_prime_2
  presentation_data_descent_data_frobenius_lifting.liftAlgebra presentation_data_descent_data_frobenius_lifting.alg_instance_6

structure presentation_data_descent_data_frobenius_lifting.morphism_of_presentations {𝒮 : torsion_valuation_setup k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : presentation_data_descent_data_frobenius_lifting 𝒮 R) (M' : presentation_data_descent_data_frobenius_lifting 𝒮 R')
    extends M.lattice_polarization_property.strong_morphism_of_descent_data M'.lattice_polarization_property where
  base_map_compat_2 : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.poly_system_type t
  coord_map : ∀ a, map_coeff_addHom (M.coord a) = M'.coord a
  coeff_map_injective : Function.Injective map_coeff_addHom
  compatible : M.dual_number_component_extraction.scaling_condition_determinant_construction_bilinear_forms M'.dual_number_component_extraction tomorphism_of_descent_data 1 1
  det_constraint : matrix.det = 1

structure presentation_data_descent_data_frobenius_lifting.grading_automorphism {𝒮 : torsion_valuation_setup k} {R : Type} [CommRing R] [Algebra k R] (M : presentation_data_descent_data_frobenius_lifting 𝒮 R)
    (Γ : M.lattice_polarization_property.graded_torsor_data) (t : kˣ) extends M.lattice_polarization_property.morphism_of_descent_data M.lattice_polarization_property where
  grading_aut : 𝒮.Red →ₐ[k] 𝒮.Red
  h_grade_action : ∀ d, ∀ a ∈ 𝒮.grade d, grading_aut a = (t : k) ^ d • a
  coord_map : ∀ a, map_coeff_addHom (M.coord a) = M.coord (grading_aut a)
  h_degree_bound_37 : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.lattice_polarization_property.red v) = algebraMap k R ((t : k) ^ d) • M.lattice_polarization_property.red v
  compatible : M.dual_number_component_extraction.scaling_condition_determinant_construction_bilinear_forms M.dual_number_component_extraction tomorphism_of_descent_data (algebraMap k R (t ^ 𝒮.graded_degree))
    (algebraMap k R (t ^ 𝒮.helper_composition_qt))
  det_constraint : matrix.det = algebraMap k R (t ^ 𝒮.degree_field)

structure covering_data_divisor_valuation_covering_data (𝒮 : torsion_valuation_setup k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [h_comm_ring_gen : CommRing Gen]
  [h_nontrivial_2 : Nontrivial Gen]
  [h_algebra_instance : Algebra k Gen]
  [loc_is_subring : ∀ a, CommRing (Loc a)]
  [h_algebra_loc : ∀ a, Algebra k (Loc a)]
  gen : presentation_data_descent_data_frobenius_lifting 𝒮 Gen
  loc : ∀ a, presentation_data_descent_data_frobenius_lifting 𝒮 (Loc a)
  res : ∀ a, (loc a).morphism_of_presentations gen
  cochain_map_injective : Function.Injective gen.coord
  nonzero_fibonacci_coefficient : ∀ z : Gen, (∀ a, ∃ w, (res a).map_coeff_addHom w = z) → ∃ w, gen.coord w = z
  jacobian_coord_is_unit : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).dual_number_component_extraction.matrix_split_data
  filtered_subalgebra_def : gen.lattice_polarization_property.graded_torsor_data
  frame_in_filtered_alg : ∀ f i, algebraMap _ gen.poly_system_type (𝒮.frame f i) ∈ filtered_subalgebra_def.graded_torsor_sets 1
  graded_unit_scaling_alg_hom : ∀ t, gen.grading_automorphism filtered_subalgebra_def t

attribute [instance] covering_data_divisor_valuation_covering_data.h_comm_ring_gen covering_data_divisor_valuation_covering_data.h_nontrivial_2 covering_data_divisor_valuation_covering_data.h_algebra_instance covering_data_divisor_valuation_covering_data.loc_is_subring
  covering_data_divisor_valuation_covering_data.h_algebra_loc

namespace covering_data_divisor_valuation_covering_data

variable {𝒮 : torsion_valuation_setup k} (𝒜 : covering_data_divisor_valuation_covering_data 𝒮) {A : Type} [CommRing A]

def locally_factorable (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def integrality_condition_valuation_transcendence (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).lattice_polarization_property.invert_coordinate (𝒜.loc a).lattice_polarization_property.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).dual_number_component_extraction.weierstrass_triple y
      ((𝒜.loc a).lattice_polarization_property.derivation_map_descent_data_morphisms_pole_submodules ((𝒜.loc a).dual_number_component_extraction.func (β b)))

end covering_data_divisor_valuation_covering_data

noncomputable def torsion_valuation_setup.extend_eval_to_K (𝒮 : torsion_valuation_setup k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure covering_data_divisor_valuation_covering_data.bounded_degree_polynomial_family {𝒮 : torsion_valuation_setup k} (𝒜 : covering_data_divisor_valuation_covering_data 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.action_2 p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.locally_factorable x →
    p_derivative_structure p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.extend_eval_to_K x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.extend_eval_to_K x δ f' (P f')

def existence_of_nonvanishing_polynomial_descent_data_frobenius_lifting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : torsion_valuation_setup k)
    (𝒜 : covering_data_divisor_valuation_covering_data 𝒮), ∃ P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.bounded_degree_polynomial_family p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.integrality_condition_valuation_transcendence x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def simultaneous_nonvanishing_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : torsion_valuation_setup k)
    (𝒜 : covering_data_divisor_valuation_covering_data 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.integrality_condition_valuation_transcendence (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.bounded_degree_polynomial_family p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
