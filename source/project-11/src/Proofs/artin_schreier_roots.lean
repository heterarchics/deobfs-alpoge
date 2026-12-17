import Proofs.smooth_point_derivations

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
open Classical in
def artin_schreier_unique_roots (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
def artin_schreier_root_char_p_frobenius_coefficients (x h : F) : F := artin_schreier_unique_roots p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end multivariate_polynomial_homogeneous.valuation_trace_derivations
