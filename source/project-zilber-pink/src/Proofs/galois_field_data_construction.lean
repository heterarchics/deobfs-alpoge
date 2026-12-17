module
public import Proofs.galois_ideal_short_vector
public import Proofs.basis_repr_zmod_quotient
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

structure main_construction_data_additive_combinatorics_sieve (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends masking_structure L where
  supported_by_K_only : ℝ
  m0 : ℕ
  entropy_admissible : entropy_admissibility tomasking_structure supported_by_K_only m0
  implies_cohomological_bound_hypotheses_3 : prime_interval_and_condition_prop
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, dense_data_structure (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure (digits P)
  multiplicative_submultiplicative : Set Nat.Primes
  good_func_indep : ∀ P ∈ multiplicative_submultiplicative, good_function_structure_probabilistic_independence_bounds L P
  ι : ∀ P : Nat.Primes, P ∈ multiplicative_submultiplicative → 𝓞 L →+* algebraic_closure_zmod P
  ring_hom_map : ∀ P : Nat.Primes, P ∈ multiplicative_submultiplicative → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  galois_approximation_bound : ∀ (P : Nat.Primes) (hP : P ∈ multiplicative_submultiplicative) (n : ℕ) (a : 𝓞 L),
    (((ring_hom_map P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = ring_hom_map P hP n a
  iota_def : ∀ (P : Nat.Primes) (hP : P ∈ multiplicative_submultiplicative) (a : 𝓞 L), ι P hP a = (((ring_hom_map P hP 1 a).val : ℕ) : algebraic_closure_zmod P)


namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def omega_is_good : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve := ⟨w.A, w.deg, w.f_prime_additive, w.exact, w.implies_cohomological_bound_hypotheses_3, w.core, w.digits, w.sys⟩

open Classical in
def gamma_existence_2 (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.multiplicative_submultiplicative then (w.ring_hom_map P hP n).toAddMonoidHom else 0

open Classical in
def truncated_composition_in_kernel (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.multiplicative_submultiplicative then w.field_map ⟨⟨P, w.ι P hP⟩, w.good_func_indep P hP⟩ y else 0

def prime_index_pair (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) : transcendental_witness L := ⟨⟨P, w.ι P hP⟩, w.good_func_indep P hP⟩

abbrev twisted_module_map (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : saturation_set → uniform_ball w.D q) : saturation_set → 𝓞 L := fun o => inv_apply_2 (w.ext_galois_basis β) (X o)

abbrev elementary_row_map (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : saturation_set → uniform_ball w.D q) (t : saturation_set → 𝓞 L) : saturation_set → uniform_ball w.D q :=
  fun o => add_basis_repr_to_zmod (w.ext_galois_basis β) (X o) (t o)



def monotone_predicate_le (ω : prime_weight_structure) : Prop := ↑ω.S ⊆ w.multiplicative_submultiplicative

def good_reduction_condition_field_sieve_construction (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : saturation_set → ZMod ((P : ℕ) ^ n))
    (V : saturation_set → 𝓞 L) : Prop :=
  proper_analytic_action_data E ∧ probability_x (fun o => E o ≠ w.gamma_existence_2 P n (V o)) ≤ τ

def permutation_encoding_structure (ω : prime_weight_structure) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : saturation_set → uniform_ball w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.weight_exception_sum_bound ε fun P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ n), w.good_reduction_condition_field_sieve_construction P n τ E (fun o => inv_apply_2 (w.ext_galois_basis β) (X o)) →
    dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.span_membership_set P n a E) ≤ e

structure approximation_structure_field_sieve_construction (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (saturation_set → uniform_ball w.D q) → w.W.M.F
  eqv : Eqv Y
  valid_implies_well_formed : ∀ X, proper_analytic_action_data X → is_nonpositive_on_special_set (Y X)
  fix : ∀ X, proper_analytic_action_data X → stabilizer_of_coloring X (Y X)
  approx : ∀ X, proper_analytic_action_data X → w.approximation_sequence (Y X) R B e
  names : ∀ X, proper_analytic_action_data X → w.permutation_encoding_structure ω n a β X (Y X) e τ ε

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
