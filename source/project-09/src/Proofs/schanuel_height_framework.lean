import Proofs.computable_poly_axioms
import Proofs.scheme_ideal_approximation

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial NumberField Module Height diophantine_approximation_height_bounds V.extended_scheme_height_properties V.algebraic_independence_bounding

def matrix_determinant_algebraic_height_bounds_5 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K) (z : Fin n → K) : K :=
  (Matrix.of fun i j => δ j (z i)).det

def schanuel_condition (K : Type) [Field K] [CharZero K] : Prop := ∀ (n : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K)), 0 < n →
  ∃ (m : ℕ) (f : Fin (n + 1) → K), (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧
    ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => z e a}

def adjoin_initial_segment (N : ℕ) (x : ℕ → ℂ) : IntermediateField ℚ ℂ := .adjoin ℚ (x '' Set.Iio N)

def main_arithmetic_geometry_results (c : ℕ → ℕ) (N : ℕ) (x : ℕ → ℂ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* ℂ) (y : Fin N → F),
  (∀ j, i (y j) = x j) → logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ c (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def computable_fin_encoding : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∃ P : (ℕ × List signed_nat_list) × ℕ → Prop, REPred P ∧ ∀ N E,
  (∀ s, P ((N, E), s) → ∀ x, satisfiable_by_interleave E x → main_arithmetic_geometry_results (c s) N x) ∧
    ((∀ x, satisfiable_by_interleave E x → schanuel_condition (adjoin_initial_segment N x)) → ∃ s, P ((N, E), s))

def auxiliary_height_bound_computable_polynomial_axioms_and_schanuel (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K),
  P.M + P.r ≤ g → AlgebraicIndependent ℚ (P.x ∘ T) → (∀ b, bounded_dependence_with_constant g (P.x ∘ T) (P.x b)) → (∀ j, main_estimates_and_descent g (P.g j)) →
  m + (P.n + 1) ≤ g → (∀ i, bounded_rational_expression g P.x (f i / P.determinant_ratio (P.x ∘ T) ^ m)) → (∃ j, P.g j = 1) →
  (∀ i, P.decomposition_property m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y → has_small_degree_annihilator (G g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

abbrev certificate_type : Type := signed_nat_list × List signed_nat_list × List signed_nat_list × ℕ × List (signed_nat_list × signed_nat_list) × List signed_nat_list ×
  List (List (ℕ × List (signed_nat_list × List (List ℕ))))

def alg_hom_smoothness (Q : signed_nat_list) (a : ℂ) (t : ℕ → ℂ) : Prop := Q.val (cons_nat a t) = 0 ∧ (Q.expand_by_count 0).val (cons_nat a t) ≠ 0

namespace certificate_type

variable (c : certificate_type) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

def mv_polynomial_var_image (j : ℕ) : ℂ := (c.2.1.getD j []).val (cons_nat (1 / c.1.val (indicator_fin2 T η)) (indicator_fin2 (List.range N) η))

def ratio_mod_p (l j : ℕ) : ℂ := 0 - ((c.2.2.1.getD j []).expand_by_count (l + 1)).val (cons_nat (c.mv_polynomial_var_image N T η j) (indicator_fin2 T η)) /
  ((c.2.2.1.getD j []).expand_by_count 0).val (cons_nat (c.mv_polynomial_var_image N T η j) (indicator_fin2 T η))

def submodule_x (i : ℕ) : ℂ :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (c.mv_polynomial_var_image N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (c.mv_polynomial_var_image N T η)

def reindexed_matrix_det (b : ℕ) (I : List ℕ) : ℂ := (Matrix.of fun a l : Fin T.length =>
  (c.ratio_mod_p N T η l (I.getD a 0) * c.mv_polynomial_var_image N T η b - c.mv_polynomial_var_image N T η (I.getD a 0) * c.ratio_mod_p N T η l b) /
    c.mv_polynomial_var_image N T η b ^ 2).det

def good_hypotheses : Prop := c.1.val (indicator_fin2 T η) ≠ 0 ∧ c.mv_polynomial_var_image N T η 0 = 1 ∧ c.2.2.1.length = c.2.1.length ∧
  (∀ j < c.2.1.length, c.mv_polynomial_var_image N T η j ≠ 0 ∧ alg_hom_smoothness (c.2.2.1.getD j []) (c.mv_polynomial_var_image N T η j) (indicator_fin2 T η)) ∧
  (∀ i < N, η i = 0 ∨ ∃ j < c.2.1.length, η i = c.mv_polynomial_var_image N T η j) ∧
  (∀ l < T.length, alg_hom_smoothness (c.2.2.2.2.2.1.getD l []) (indicator_fin2 T η l)
    (indicator_fin2 (List.range T.length) fun i => c.submodule_x N T η (i + 1) / c.submodule_x N T η 0)) ∧
  ∀ i < T.length + 1, ∀ b < c.2.1.length, let e := (c.2.2.2.2.2.2.getD i []).getD b (0, [])
    (e.1 + 1) * c.submodule_x N T η i = (e.2.map fun u => u.1.val (fun j => c.mv_polynomial_var_image N T η j / c.mv_polynomial_var_image N T η b) *
      ((List.range c.2.2.2.1).map fun k => c.reindexed_matrix_det N T η b (u.2.getD k [])).prod).sum

end certificate_type

def equiv_structure (N : ℕ) (η x : ℕ → ℂ) : Prop := zero_preserving_map (fun i : Fin N => η i) fun i => x i

def indexed_height_bound (s : ℕ) (T : List ℕ) (x : ℕ → ℂ) : Prop := has_small_degree_annihilator s fun l : Fin T.length => x (T.get l)

def non_indep_bounded_is_small (s N r : ℕ) (x : ℕ → ℂ) : Prop := ∀ T : List ℕ, T.length = r → (∀ i ∈ T, i < N) → indexed_height_bound s T x

def covers_indices_or_vanishes (N : ℕ) (T : List ℕ) (Q : List signed_nat_list) (x : ℕ → ℂ) : Prop :=
  ∀ i < N, i ∈ T ∨ alg_hom_smoothness (Q.getD i []) (x i) (indicator_fin2 T x)

def conjunction_two_universal_props : Prop := (bi_arithmetically_definable fun (a : (ℕ × List ℕ) × certificate_type) η => a.2.good_hypotheses a.1.1 a.1.2 η) ∧
  bi_arithmetically_definable fun (a : (ℕ × List ℕ) × List signed_nat_list) η => covers_indices_or_vanishes a.1.1 a.1.2 a.2 η

def computable_bound_disjunction : Prop := ∃ σ : List ℕ × certificate_type → ℕ, Computable σ ∧ ∀ G : ℕ → ℕ, auxiliary_height_bound_computable_polynomial_axioms_and_schanuel G → ∀ N T c η x s,
  (∀ i ∈ T, i < N) → good_hypothesis T η → certificate_type.good_hypotheses c N T η → equiv_structure N η x → σ (T, c) ≤ s →
    indexed_height_bound (G s + s) T x ∨ main_arithmetic_geometry_results (fun d => d * G (s + d)) N x

def field_transcendence_structured_decomposition : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K))
  (η : Fin N → K), 0 < n → IntermediateField.adjoin ℚ (Set.range η) = ⊤ → schanuel_condition K →
    ∃ (M m : ℕ) (x : Fin (M + 1) → K) (f : Fin (n + 1) → K), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ (∀ i, η i = 0 ∨ ∃ j, η i = x j) ∧
      (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧ ∀ i b,
        f i ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
          (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => x (I e a) / x b)

def transcendence_basis_dual_derivations_computable_polynomial_axioms_and_schanuel : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis ℚ t →
  (∃ δ : Basis (Fin n) K (Derivation ℚ K K), ∀ l a, δ l (t a) = if l = a then 1 else 0) ∧ ∀ a : K, ∃ Q : signed_nat_list,
    Q.val (cons_nat a ((List.ofFn t).getD · 0)) = 0 ∧ (Q.expand_by_count 0).val (cons_nat a ((List.ofFn t).getD · 0)) ≠ 0

def existence_of_covering_object_computable_polynomial_axioms_and_schanuel : Prop := ∀ N T Q η, T ≠ [] → (∀ i ∈ T, i < N) → good_hypothesis T η → covers_indices_or_vanishes N T Q η → schanuel_condition (adjoin_initial_segment N η) →
  ∃ c : certificate_type, c.good_hypotheses N T η

def extension_with_nodup_and_vanishing : Prop := ∀ N T Q x, T.Nodup → (∀ i ∈ T, i < N) → covers_indices_or_vanishes N T Q x →
  ∃ η, good_hypothesis T η ∧ covers_indices_or_vanishes N T Q η ∧ equiv_structure N η x

def minimal_prime_specialization : Prop := ∀ N T Q, (∀ i ∈ T, i < N) →
  (∃ Z : Finset (ℕ → ℂ), ∀ η, good_hypothesis T η → covers_indices_or_vanishes N T Q η → ∃ ζ ∈ Z, equiv_structure N η ζ ∧ equiv_structure N ζ η) ∧
    ∀ η x, good_hypothesis T x → covers_indices_or_vanishes N T Q η → equiv_structure N η x → ∃ σ : ℂ →+* ℂ, ∀ i < N, σ (η i) = x i

def computable_list_produces_cover_or_schwarz_computable_polynomial_axioms_and_schanuel_2 : Prop := ∃ l : (ℕ × ℕ) × ℕ → List (List signed_nat_list), Computable l ∧ ∀ s N T x, (∀ i ∈ T, i < N) →
  non_indep_bounded_is_small s N (T.length + 1) x → indexed_height_bound (s * s + s + 1) T x ∨ T.Nodup ∧ ∃ Q ∈ l ((N, T.length), s), covers_indices_or_vanishes N T Q x

def ultrametric_height_bounds : Prop := ∀ s N x, non_indep_bounded_is_small s N 1 x → main_arithmetic_geometry_results (fun d => d * (N * (s + 1))) N x

def repeating_predicate_eventual_stabilization_computable_polynomial_axioms_and_schanuel_2 : Prop := ∃ P : ((ℕ × List signed_nat_list) × List ℕ × List signed_nat_list) × ℕ → Prop, REPred P ∧ ∀ N E T Q, (∀ i ∈ T, i < N) →
  (∀ s, P (((N, E), T, Q), s) → ∀ G : ℕ → ℕ, auxiliary_height_bound_computable_polynomial_axioms_and_schanuel G → T.Nodup → ∀ x, satisfiable_by_interleave E x → covers_indices_or_vanishes N T Q x →
    indexed_height_bound (G s + s) T x ∨ main_arithmetic_geometry_results (fun d => d * G (s + d)) N x) ∧
  (T ≠ [] → (∀ x, satisfiable_by_interleave E x → schanuel_condition (adjoin_initial_segment N x)) → ∃ s₀, ∀ s, s₀ ≤ s → P (((N, E), T, Q), s))

def number_field_and_isomorphism_invariance : Prop := (∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    has_transcendence_basis k K n → (0 < n → property_v_valuation_subring_cover k K n) → schanuel_condition K) ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L], K ≃+* L → schanuel_condition K → schanuel_condition L

def homogeneous_polynomial_adjoin_condition : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S Δ : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N) (e : ℕ) (h : MvPolynomial (Fin N) k), main_multivariable_approximation.separated_set_condition S Δ → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → h.IsHomogeneous e → (∀ x ∈ Δ, aeval x h = 0) → aeval y h ≠ 0 →
      schanuel_condition (IntermediateField.adjoin k (Set.range y))

def implication_chain_to_conjunction : Prop := computable_polynomial_axioms → arithmetically_definable_relation_axioms → recursion_scheme_axioms → conjunction_two_universal_props

def rational_function_pair_decomposition : Prop := eval_ring_homomorphism_properties → polynomial_l1_norm_height → computable_polynomial_axioms → property_v_pair_membership → transcendence_basis_dual_derivations_computable_polynomial_axioms_and_schanuel → computable_bound_disjunction

def prime_condition_prop : Prop := property_v_evaluation_determinant → differential_form_localization_property → field_transcendence_structured_decomposition

def transcendence_basis_derivation : Prop := eval_ring_homomorphism_properties → property_v_derivations_basis_kahler_differential_scheme_theory_2 → transcendence_basis_dual_derivations_computable_polynomial_axioms_and_schanuel

def adjoin_polynomial_representation : Prop := eval_ring_homomorphism_properties → transcendence_basis_dual_derivations_computable_polynomial_axioms_and_schanuel → field_transcendence_structured_decomposition → existence_of_covering_object_computable_polynomial_axioms_and_schanuel

def complex_embedding_hensel_lift : Prop := eval_ring_homomorphism_properties → extension_with_nodup_and_vanishing

def algebraic_dependence_main_result : Prop := eval_ring_homomorphism_properties → minimal_prime_specialization

def degree_bounds_and_partial_derivatives : Prop := eval_ring_homomorphism_properties → polynomial_l1_norm_height → computable_polynomial_axioms → computable_relation_axioms → computable_list_produces_cover_or_schwarz_computable_polynomial_axioms_and_schanuel_2

def computable_witness_evaluation : Prop := eval_ring_homomorphism_properties → polynomial_l1_norm_height → computable_polynomial_axioms → computable_relation_axioms → arithmetically_definable_relation_axioms → recursion_scheme_axioms → generic_point_condition_nash_blowing_up_tower →
  computable_repred_separation → conjunction_two_universal_props → computable_bound_disjunction → existence_of_covering_object_computable_polynomial_axioms_and_schanuel → extension_with_nodup_and_vanishing → minimal_prime_specialization → repeating_predicate_eventual_stabilization_computable_polynomial_axioms_and_schanuel_2

def prop_implication : Prop := (∃ G, Computable G ∧ Monotone G ∧ auxiliary_height_bound_computable_polynomial_axioms_and_schanuel G) → polynomial_l1_norm_height → computable_relation_axioms → computable_list_produces_cover_or_schwarz_computable_polynomial_axioms_and_schanuel_2 →
  ultrametric_height_bounds → repeating_predicate_eventual_stabilization_computable_polynomial_axioms_and_schanuel_2 → computable_fin_encoding

def prop_implication_i : Prop := property_v_rational_descent → property_v_derivations_basis_kahler_differential_scheme_theory_2 → property_v_evaluation_determinant → number_field_and_isomorphism_invariance

def prop_implication_j : Prop := main_multivariable_approximation.homogeneous_poly_ideal_implication_main_multivariable_approximation → number_field_and_isomorphism_invariance → homogeneous_polynomial_adjoin_condition

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
