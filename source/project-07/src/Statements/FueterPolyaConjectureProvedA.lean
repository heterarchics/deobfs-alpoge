import Statements.FueterPolyaConjecture
import Proofs.hilbert_irreducibility

theorem smooth_curve_field_corr.binary_values_identification :
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial = @_root_.bounded_height_framework.valid_construction.hilbert_irreducibility_main.lie_adjoint_and_bilinear_forms ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.bounded_height_framework.valid_construction.hilbert_irreducibility_main.ev ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.bounded_height_framework.valid_construction.hilbert_irreducibility_main.val ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat = @_root_.bounded_height_framework.valid_construction.hilbert_irreducibility_main.range_not_natural_numbers ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique = @_root_.bounded_height_framework.valid_construction.hilbert_irreducibility_main.mv_poly_pairing_uniqueness_hilbert_irreducibility_main_3 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing = @_root_.bounded_height_framework.valid_construction.hilbert_irreducibility_main.no_bivariate_polynomial_bijects_to_rationals :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_field_corr.T_r_determine_point :
    FueterPolyaConjecture.IntegerStatement = ((type_of% @bounded_height_framework.valid_construction.hilbert_irreducibility_main.mv_poly_pairing_uniqueness_hilbert_irreducibility_main_2) ∧
      (type_of% @bounded_height_framework.valid_construction.hilbert_irreducibility_main.bivariate_poly_range_not_naturals) ∧
      (type_of% @bounded_height_framework.valid_construction.hilbert_irreducibility_main.no_bijection_to_rationals)) :=
  rfl

theorem smooth_curve_field_corr.sectors_holds : FueterPolyaConjecture.IntegerStatement :=
  ⟨@bounded_height_framework.valid_construction.hilbert_irreducibility_main.mv_poly_pairing_uniqueness_hilbert_irreducibility_main_2,
    @bounded_height_framework.valid_construction.hilbert_irreducibility_main.bivariate_poly_range_not_naturals,
    @bounded_height_framework.valid_construction.hilbert_irreducibility_main.no_bijection_to_rationals⟩
