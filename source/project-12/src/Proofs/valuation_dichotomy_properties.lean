import Proofs.polynomial_valuation_dichotomy

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex

def perm_invariant_valuation_property {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ solution_form D w δ q (u ∘ σ) E ∧ valuation_lt_r w (u ∘ σ) E = total_rank_sum D w δ u

def seventh_power_product_identity : Prop := Loc → Val fun D u w δ q => w (u 0) < norm_sup w u → w (u 1) < norm_sup w u → perm_invariant_valuation_property D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = total_rank_sum D w δ u
def valuation_ordering_transfer : Prop := Loc → Val fun D u w δ q => cross_pair_norm D w u < pair_sup D w u → w (u 0) = norm_sup w u → perm_invariant_valuation_property D w δ q u 0 →
  perm_invariant_valuation_property D w δ q u 1
def valuation_equality_and_ratio_bound : Prop := Loc → Val fun D u w δ q => ¬ exists_small_pair D w u → perm_invariant_valuation_property D w δ q u 0 → perm_invariant_valuation_property D w δ q u 1 →
  ¬ perm_invariant_valuation_property D w δ q u 2 → ¬ perm_invariant_valuation_property D w δ q u 3 → w (u 0) = norm_sup w u ∧ w (u 1) = norm_sup w u ∧
    (w (u 2) = norm_sup w u → w (u 3) = norm_sup w u → w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) < w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))
def valuation_sum_and_ratio_property : Prop := type_c fun D u => ∀ w, cross_pair_norm D w u < pair_sup D w u → w (u 0 + u 1) < norm_sup w u ∧
  ((∀ i, w (u i) = norm_sup w u) → w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) < w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))
def conjunction_implies_opaque_result_def : Prop := seventh_power_product_identity → valuation_ordering_transfer → valuation_equality_and_ratio_bound → valuation_sum_and_ratio_property → full_conditions_imply_no_decrease_pair

end bounded_height_framework.valuation_dichotomy_main
