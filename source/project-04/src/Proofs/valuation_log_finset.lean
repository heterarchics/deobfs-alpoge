import Proofs.valuation_subring_extension_3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]


def linear_indep_span (a : Finset Φ) : Prop := ∃ x ∈ a, x ≠ 0
def finset_coe_to_set (a : Finset Φ) : Set Φ := quotient_set_of_family fun x : a => (x : Φ)
def valuation_log_sup (v : surjective_valuation_structure κ Φ) (a : Finset Φ) : ℤ := WithZero.log (a.sup v.val)
def scaled_image_finset (v : surjective_valuation_structure κ Φ) (a : Finset Φ) : Finset (approximation_data_structure_inner_product_convergence v) := a.image fun x => valuation_reduced_set v (x * v.pair_AD_satisfies ^ valuation_log_sup v a)

end
end reduction_valuation_roth
