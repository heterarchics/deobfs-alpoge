import Proofs.valuation_eighth_root_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := pairwise_wronskian D a i j / (a i * a j)

def valuation_bound_condition_valuation_derivation_core (D : Derivation K F F) (a : Fin 4 → F) (drop_first_var_aeval : K) (sc_nnreal : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = norm_sup w a → w (a j) = norm_sup w a →
    w (la D a i j / algebraMap K F drop_first_var_aeval - algebraMap K F (sc_nnreal j - sc_nnreal i)) < 1
end

def h_permutation_agree.nat_power_inequalities : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 → valuation_family_main_theorem.sub_equiv_inductive D b → valuation_family_main_theorem.term_qmmesj w b < 1 →
  (valuation_family_main_theorem.term_qmmesj w b * pair_sup D w b) ^ 2 ≤ X → valuation_family_main_theorem.def_valuation_family_main_theorem_6 D w b * pair_sup D w b ≤ X → valuation_family_main_theorem.sup_of_transformed_values D w δ b < X →
  valuation_family_main_theorem.extended_model D w δ b 2 ^ 2 < X ∧ valuation_family_main_theorem.def_valuation_family_main_theorem_6 D w b * pair_sup D w b < X

def h_permutation_agree.valuation_subring_matrix_transfer : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → valuation_family_main_theorem.sub_equiv_inductive D a →
  valuation_family_main_theorem.main_conjunction_structure D w δ a ζ X → (∀ q, ¬ valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ q) < 1) ∧ pair_sup D w a ^ 2 ≤ X

def h_permutation_agree.lie_adjoint_and_bilinear_forms : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → valuation_family_main_theorem.sub_equiv_inductive D a →
  valuation_family_main_theorem.main_conjunction_structure D w δ a ζ X → (∀ i, w (a i) = norm_sup w a) →
  valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a ≤ pair_sup D w a ∧ pair_sup D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def h_permutation_agree.valuation_structure_valuation_core_properties : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, valuation_int_part (S.w d g) = 0

def h_permutation_agree.main_prop_valuation_derivation_core_5 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (drop_first_var_aeval : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → valuation_family_main_theorem.sub_equiv_inductive D a → valuation_family_main_theorem.max_valuation_uniform K a → valuation_respects_norm K S.base_valuation → Nonempty S.Dir →
  (∀ d, valuation_family_main_theorem.main_conjunction_structure D (S.w d) (S.δ d) a (algebraMap K F ζ) X) → S.base_valuation (algebraMap K F drop_first_var_aeval) ^ 2 = X →
  ∃ sc_nnreal : Fin 4 → K, sc_nnreal 3 = 0 ∧ sc_nnreal 0 = sc_nnreal 1 + sc_nnreal 2 ∧ (∀ i, ‖sc_nnreal i‖ ≤ 1) ∧
    valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval sc_nnreal S.base_valuation ∧ ∀ d, valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval sc_nnreal (S.w d)

def h_permutation_agree.main_prop_valuation_derivation_core_6 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (drop_first_var_aeval : K)
  (sc_nnreal : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → valuation_family_main_theorem.sub_equiv_inductive D a → valuation_family_main_theorem.max_valuation_uniform K a → valuation_respects_norm K S.base_valuation →
  Nonempty S.Dir → (∀ d, valuation_family_main_theorem.main_conjunction_structure D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.base_valuation (algebraMap K F drop_first_var_aeval) ^ 2 = X → sc_nnreal 3 = 0 → sc_nnreal 0 = sc_nnreal 1 + sc_nnreal 2 → (∀ i, ‖sc_nnreal i‖ ≤ 1) →
  valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval sc_nnreal S.base_valuation → (∀ d, valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval sc_nnreal (S.w d)) →
  (∃ w ∈ height_bound_system K (a 1 / a 3), S.base_valuation.IsEquiv w) →
  ‖sc_nnreal 1‖ = 1 ∧ (∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a) ∧
  (∀ i j, S.base_valuation (pairwise_wronskian D a i j / a 3 ^ 2) ≤ S.base_valuation (algebraMap K F (drop_first_var_aeval * sc_nnreal 1))) ∧
  S.base_valuation (pairwise_wronskian D a 2 0 / (a 3 ^ 2 * algebraMap K F (drop_first_var_aeval * sc_nnreal 1)) - a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = sc_nnreal 2 / sc_nnreal 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.base_valuation (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.base_valuation (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end bounded_height_framework.valuation_derivation_core
