import Statements.EffectiveSubspace
import Proofs.orthogonal_vector_bound

theorem smooth_curve_correspondence.all_definitions_match_external :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.infinite_place_sup_norm_height_and_lattice_definitions ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.finite_place_sup_norm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.height_product_height_and_lattice_definitions ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.degree_weight_finsupp ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.height_with_unity_prepended ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.sup_height_over_rows ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.lhs ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.pair_nonvanishing_indexed_family ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.complexity_bound_exp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_correspondence.T_r_determine_point :
    EffectiveSubspace.Statement = (type_of% @multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.orthogonal_vector_bound) :=
  rfl

theorem smooth_curve_correspondence.abc_inequality_proved : EffectiveSubspace.Statement :=
  @multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.orthogonal_vector_bound
