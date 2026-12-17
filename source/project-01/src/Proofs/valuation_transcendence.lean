import Proofs.transcendence_witness
import Proofs.valuation_height_bounds_13

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField Set
open Filter hiding map
open derivation_approximation_framework (for_all_char_zero_fields for_alg_closed_char_zero induction_scheme_height_bound_dynamical_systems transcendence_basis_special_element ht)
open derivation_frame_existence.primcodable_structure (prime_ideal_containment_set)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open E291425 (surjective_valuation_structure transcendental_extension_class_derivation_conductor_valuation degree_2)
open Fintype (card)
section feasible_set_def
variable {k K ι ν τ τ' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def det_nonzero_adjoin (O : ValuationSubring K) (F : MvPolynomial τ K) : O.ValueGroup := F.support.sup fun α => O.valuation (F.coeff α)
def condition_P (δ : ℕ) (P : MvPolynomial τ (MvPolynomial ι k)) : Prop := (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ (P.support.sup fun α => (P.coeff α).totalDegree) = δ
def eval_mv_poly_map (y : ι → K) (P : MvPolynomial τ (MvPolynomial ι k)) : MvPolynomial τ K := map (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom P
def successor_via (c : K) (R : MvPolynomial (Option τ) K) : MvPolynomial τ K := aeval (fun o : Option τ => o.elim (C c) X) R
def pointwise_subset_of_family_eq (t : ν → k) (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) : MvPolynomial τ (MvPolynomial ι k) := aeval (Sum.elim X (Sum.elim (C ∘ X) (C ∘ C ∘ t))) N
def iterated_sumset_valuation_filtration (v : surjective_valuation_structure k K) (α : ν → K) (t : ν → k) : Prop := ∀ j, v.valuation_bound_by_exp (α j - algebraMap k K (t j)) 1
def specialization_structure_main (X : Set (ν → k)) (x x' : ν → k) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : transcendental_extension_class_derivation_conductor_valuation k E) (α : ν → E) (v v' : surjective_valuation_structure k E), iterated_sumset_valuation_filtration v α x ∧ iterated_sumset_valuation_filtration v' α x' ∧ ∀ w t, iterated_sumset_valuation_filtration w α t → t ∈ X
variable (k) (y : ι → K)
def is_good_valuation_subring_transcendence_main_conjectures (O : ValuationSubring K) : Prop := Over k O ∧ ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), condition_P δ P → det_nonzero_adjoin O (eval_mv_poly_map y P) = ht y O ^ δ
def valuation_subring_not_mem_iff (F : MvPolynomial τ K) : MvPolynomial τ (AlgebraicClosure K) := ∏ᶠ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, map s.toRingHom F
def matrix_entries_are_polynomials_of_bounded_degree (δ : ℕ) (F : MvPolynomial τ K) : Prop := ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k), condition_P δ P ∧ valuation_subring_not_mem_iff k y F = C c * eval_mv_poly_map (algebraMap K _ ∘ y) P
def Le (g : ℕ) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) : Prop := ∃ φ ≠ (0 : K), ∀ O, is_good_valuation_subring_transcendence_main_conjectures k y O → O.valuation φ * det_nonzero_adjoin O F ≤ det_nonzero_adjoin O G * ht y O ^ g
def bounded_degree_representability (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring K) (b : ι) : Prop := y b ≠ 0 ∧ (∀ l, y l / y b ∈ O) ∧ ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ ∀ j ≠ i, u j ∈ range fun l => y l / y b
end feasible_set_def
def universal_over_base (p : ∀ (k K ι τ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι], (ι → K) → Prop) : Prop :=
  induction_scheme_height_bound_dynamical_systems fun k K ι _ _ _ _ _ => IsAlgClosed k → Nonempty ι → ∀ (τ : Type) (y : ι → K), IsTranscendenceBasis k y → p k K ι τ y

def height_multiplicative_transcendence_main_conjectures : Prop := ∀ (K τ : Type) [Field K] (O : ValuationSubring K) (F G : MvPolynomial τ K), det_nonzero_adjoin O (F * G) = det_nonzero_adjoin O F * det_nonzero_adjoin O G
def degree_bound_from_height_transcendence_main_conjectures : Prop := for_all_char_zero_fields fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → K), AlgebraicIndependent k y → ∀ a ∈ adjoin k (range y), a ≠ 0 → ∀ δ δ' : ℕ,
  (∀ O, is_good_valuation_subring_transcendence_main_conjectures k y O → O.valuation a * ht y O ^ δ' ≤ ht y O ^ δ) → ∃ p : MvPolynomial ι k, a = aeval y p ∧ p.totalDegree + δ' ≤ δ
def norm_coefficient_and_degree_property : Prop := universal_over_base fun k K _ τ _ _ _ _ y => ∀ F : MvPolynomial τ K, (∀ α, (valuation_subring_not_mem_iff k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (F ≠ 0 ↔ ∃ δ, matrix_entries_are_polynomials_of_bounded_degree k y δ F)
def degree_additivity_and_le_symmetry : Prop := universal_over_base fun k K _ τ _ _ _ _ y => (∀ φ ≠ (0 : K), matrix_entries_are_polynomials_of_bounded_degree k y 0 (C φ : MvPolynomial τ K)) ∧ ∀ (F : MvPolynomial τ K) δ δ', matrix_entries_are_polynomials_of_bounded_degree k y δ F → (∀ G, matrix_entries_are_polynomials_of_bounded_degree k y δ' G → matrix_entries_are_polynomials_of_bounded_degree k y (δ + δ') (F * G)) ∧
  ∀ (τ' : Type) (G : MvPolynomial τ' K), matrix_entries_are_polynomials_of_bounded_degree k y δ' G → Le k y 0 F G → δ ≤ δ' ∧ Le k y (δ' - δ) G F
def eventual_degree_stabilization : Prop := universal_over_base fun k K _ τ _ _ _ _ y => ∀ R : MvPolynomial (Option τ) K, (∀ c, successor_via (algebraMap k K c) R ≠ 0) →
  ∃ (δ : ℕ) (B : MvPolynomial (Option τ) K), matrix_entries_are_polynomials_of_bounded_degree k y δ B ∧ (∀ c, Le k y 0 (successor_via (algebraMap k K c) R) B) ∧ ∀ᶠ c in cofinite, matrix_entries_are_polynomials_of_bounded_degree k y δ (successor_via (algebraMap k K c) R)
def approx_symmetry : Prop := valuation_height_framework.fintype_indexed_property fun k E _ _ _ ψ => ∀ (ν : Type) [Fintype ν], ∀ α ≠ (0 : ν → E), ∃ R : MvPolynomial (Option ν) k, ∀ c : k, ∃ (v : Fin (degree_2 k ψ) → surjective_valuation_structure k E) (t : Fin (degree_2 k ψ) → ν → k),
  successor_via c R = ∏ i, ∑ j, C (t i j) * X j ∧ range v = {w | w.valuation_bound_by_exp (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, iterated_sumset_valuation_filtration (v i) (e • α) (t i)
def linear_combination_height_bound_transcendence_main_conjectures : Prop := universal_over_base fun k K _ τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (X : Set (ν → k)) δ x x', (∀ t ∈ X, matrix_entries_are_polynomials_of_bounded_degree k y δ (∑ j, t j • μ j)) → specialization_structure_main X x x' →
  ∃ g, ∀ J, Le k y g ((∑ j, x' j • μ j) ^ J) ((∑ j, x j • μ j) ^ J)

def eventual_universal_property : Prop := for_all_char_zero_fields fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), ∃ n ≤ card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ derivation_approximation_framework.card_product_bound_T k ξ) ∧
  (∀ O, Over k O → ht ξ O = ht y O) ∧ ∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)
def dominant_point_existence : Prop := for_alg_closed_char_zero fun k _ => ∀ (K ι ν : Type) [Field K] [Algebra k K] [Fintype ι] [Fintype ν] (ξ : ν → K) (a : ι → ν → k), let y := fun i => ∑ j, a i j • ξ j; let X := {x : ν → k | witt_ideal k ξ ≤ witt_ideal k x}
  AlgebraicIndependent k y → (∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)) → ∀ x ∈ X, ∃ s ∈ X, (∀ i, ∑ j, a i j * s j = 0) ∧ (x = s ∨ specialization_structure_main X x s)
def finite_dominating_set : Prop := prime_ideal_containment_set fun σ B => for_alg_closed_char_zero fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), derivation_approximation_framework.field_data.main_sieve_estimate σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ specialization_structure_main X x s
def matrix_extension_degree_bound : Prop := for_alg_closed_char_zero fun k _ => ∀ (ι τ : Type) [Fintype ι] δ (P : MvPolynomial τ (MvPolynomial ι k)), condition_P δ P ↔ (∀ α, (P.coeff α).totalDegree ≤ δ) ∧ ∃ (p q : ι → k) (A : (τ →₀ ℕ) → Polynomial k),
  let r := fun α => aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (P.coeff α); (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (A α).natDegree ≤ δ) ∧ ∑ α ∈ P.support, A α * r α = 1
def self_product_condition : Prop := prime_ideal_containment_set fun σ B => for_alg_closed_char_zero fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), derivation_approximation_framework.field_data.main_sieve_estimate B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), condition_P δ P ∧ pointwise_subset_of_family_eq t N = C c * P}
def linear_form_degree_bound_transcendence_main_conjectures : Prop := universal_over_base fun k K ι τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (c : ℕ), (∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → det_nonzero_adjoin O (μ j) ≤ ht y O ^ c) →
  ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * Module.finrank (adjoin k (range y)) K ∧ ∀ t, valuation_subring_not_mem_iff k y (∑ j, t j • μ j) = eval_mv_poly_map (algebraMap K _ ∘ y) (pointwise_subset_of_family_eq t N)
def transcendence_basis_height_transfer : Prop := induction_scheme_height_bound_dynamical_systems fun k K σ _ _ _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K), 1 ∈ range x → IsTranscendenceBasis k y → (∀ O, Over k O → ht x O = ht y O) →
  ∀ O b, bounded_degree_representability k x σ O b → is_good_valuation_subring_transcendence_main_conjectures k y O
def algebraically_closed_height_comparison : Prop := prime_ideal_containment_set fun s B => induction_scheme_height_bound_dynamical_systems fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → root_coefficient_relations k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ derivation_approximation_framework.card_product_bound_T k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, bounded_degree_representability k x σ O b → O.valuation φ * value_group_of_family O (U j) ^ J ≤ value_group_of_family O (U i) ^ J * ht x O ^ g
def main_implication_chain_transcendence_main_conjectures_2 : Prop := eventual_universal_property → linear_form_degree_bound_transcendence_main_conjectures → self_product_condition → finite_dominating_set → linear_combination_height_bound_transcendence_main_conjectures → transcendence_basis_height_transfer → algebraically_closed_height_comparison
end transcendence_main_conjectures
