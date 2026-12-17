module
public import Proofs.sieve_existence_statement
public import Proofs.zmod_lift_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

abbrev index_type_sieve_approximation_main_theorems (G : Type) (κ m : ℕ) : Type := (G × Fin κ) × Fin (m + 1)

def lift_residue_map {G : Type} {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) {q : index_type_sieve_approximation_main_theorems G κ m → ℕ}
    (Z : ∀ α, ZMod (q α)) (γ : G → lifted_state 𝓔 N) : ∀ α, ZMod (q α) :=
  sieve_equidistribution.add_int_to_zmod Z fun α => lifted_eval 𝓔 N (γ α.1.1) (α.1.2, α.2)

def weighted_sum_indicator_sieve_approximation_main_theorems (g : Parameters) {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound),
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) *
      (g.pairing_map i).indicator 1 μ

def triple_weighted_sum_sieve_approximation_main_theorems (ρ : option_int_type → ℝ≥0) : ℝ≥0 := ∑ i : Fin 3, mk_renaming_perm (example_values i) * ρ (example_values i)


section cone_truncation_and_extension

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def zmod_pair_equiv (q q' : σ → ℕ) : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  toFun V := (fun α => V.1 α - ((V.2 α).val : ZMod (q α)), V.2)
  invFun V := (fun α => V.1 α + ((V.2 α).val : ZMod (q α)), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def combine_residue_vectors (lam c : ℝ≥0) (y₁ : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (y₂ : approximation_data_field_sieve_construction w (∀ α, ZMod (q' α))) :
    approximation_data_field_sieve_construction w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  matrix_word_data.perturbed_element_construction lam Prod.snd
    (matrix_word_data.add (matrix_word_data.preimage_2 (zmod_pair_equiv q q') (matrix_word_data.equiv_is_valid _) (matrix_word_data.preimage_2 Prod.fst matrix_word_data.prod_fst_is_valid y₁))
      (matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid (approximation_data_field_sieve_construction.smul c y₂)))

end cone_truncation_and_extension

section Degrees

variable {κ m k : ℕ}

def extend_index_set (k : ℕ) (D : is_norm_on_R2 κ k → ℤ) : is_norm_on_R2 κ m → ℤ :=
  fun α => if h : (α.2 : ℕ) ≤ k then D (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) else 0

def add_residue_contribution (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) (finset_input : Finset (is_norm_on_R2 κ k → ℤ)) (modulus_exponent_shifted : ℕ) (x : lifted_state 𝓔 N)
    (γ : lifted_state finset_input modulus_exponent_shifted) : lifted_state 𝓔 N :=
  (x.1, fun α => x.2 α + (extend_index_set k (lifted_eval finset_input modulus_exponent_shifted γ) α : ZMod N))

def add_zmod_contribution (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) {N₁ : ℕ} (x : lifted_state 𝓔 N) (D : is_norm_on_R2 κ k → ZMod N₁) : lifted_state 𝓔 N :=
  (x.1, fun α => x.2 α + (extend_index_set k (fun β => ((D β).val : ℤ)) α : ZMod N))

def dimension_gap (m k : ℕ) : option_int_type → ℝ≥0
  | none => 0
  | some _ => ((m - k : ℕ) : ℝ≥0)

end Degrees

end spectral_character_approximation.pairing_pattern_structure
