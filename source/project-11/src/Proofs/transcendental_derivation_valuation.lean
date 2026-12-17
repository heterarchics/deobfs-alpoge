import Proofs.valuation_bounded_modules
import Proofs.derivation_valuation_properties
import Proofs.intermediate_field_express

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
variable (k) in
def transcendental_separable_char_p_frobenius_coefficients (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
variable (k) in
open Classical in
def dual_derivation (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def valuation_via_derivation (x : F) (P : place_type_measure_minkowski_constructions k F) : ℤ := P.to_fin_conversion (dual_derivation k P.u x)

variable (k) in
open Classical in
def finsupp_valuation (x : F) : valuation_finsupp_type k F :=
  if h : (Function.support fun P : place_type_measure_minkowski_constructions k F => valuation_via_derivation k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def def_zsmul_submodule (x : F) (n : ℕ) : Submodule k F := bounded_element_submodule ((n : ℤ) • finsupp_valuation k x)

end multivariate_polynomial_homogeneous.valuation_trace_derivations
