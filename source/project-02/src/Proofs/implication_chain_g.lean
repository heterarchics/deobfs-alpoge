import Proofs.measurable_finite_family
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open MvPolynomial polynomial_height_and_algebraicity

theorem implication_chain_g_holds_transcendence_main_implications_3 : implication_chain_g_transcendence_main_implications_2 := by
  intro T D
  have schanuel_style_algebraicity := T.bounded
  exact {
    graph := bounded_naturality_characterization D
    eq := bounded_extensionality D
    ne := fun h h' => D.not (bounded_extensionality D h h')
    zero := zero_family_is_algebraic schanuel_style_algebraicity D
    one := one_family_is_algebraic schanuel_style_algebraicity D
    nat := nat_cast_family_is_algebraic schanuel_style_algebraicity D
    int := theorem_on_weighted_sum schanuel_style_algebraicity D
    add := add_is_algebraic schanuel_style_algebraicity D
    sub := sub_is_algebraic schanuel_style_algebraicity D
    neg := neg_is_algebraic schanuel_style_algebraicity D
    mul := mul_is_algebraic schanuel_style_algebraicity D
    inv := inv_is_algebraic schanuel_style_algebraicity D
    div := div_is_algebraic schanuel_style_algebraicity D
    pow := pow_is_algebraic schanuel_style_algebraicity D
    ite := ite_is_algebraic D
    sum := measurable_sum_under_homomorphism schanuel_style_algebraicity D
    prod := measurable_prod_under_homomorphism schanuel_style_algebraicity D
    det := measurable_det_matrix_family schanuel_style_algebraicity D
    aeval := aeval_preserves_bounded_coefficient_sum schanuel_style_algebraicity D
    elim := bounded_sum_direct_sum
    indep := measurable_linear_independence_family schanuel_style_algebraicity D }

end bounded_height_framework.algebraic_independence_bounding
