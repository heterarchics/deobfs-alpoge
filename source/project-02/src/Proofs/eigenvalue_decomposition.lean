import Proofs.eigenspace_galois_action

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedVariables false

def eigenvalue_decomposition_main_claim : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V)
  (W : Submodule L V), multiplicative_homomorphism_structure e ζ T W → ∑ j ∈ range e, summand_weight ζ T W j = finrank L W ∧
  ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W ∧
  ∀ (ι : Type) [Fintype ι] (v : ι → V) (k : ι → ℕ), LinearIndependent L v → (∀ i, v i ∈ W) →
    (∀ i, T (v i) = ζ ^ k i • v i) → ∑ i, ((k i % e : ℕ) : ℝ) / e ≤ weighted_eigenspace_rank_sum e ζ T W ∧
      (Submodule.span L (Set.range v) = W → weighted_eigenspace_rank_sum e ζ T W = ∑ i, ((k i % e : ℕ) : ℝ) / e ∧
        eigenspace_rank_sum_unweighted e ζ T W = (univ.filter fun i => k i % e ≠ 0).card)

def eigenvalue_decomposition_functoriality : Prop := ∀ (L V V' : Type) [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  (e : ℕ) (ζ : L) (T : End L V) (T' : End L V') (W : Submodule L V) (f : V →ₗ[L] V'), multiplicative_homomorphism_structure e ζ T W →
  (∀ v ∈ W, f (T v) = T' (f v)) → multiplicative_homomorphism_structure e ζ T (W ⊓ LinearMap.ker f) ∧ multiplicative_homomorphism_structure e ζ T' (W.map f) ∧
    ∀ j, summand_weight ζ T W j = summand_weight ζ T (W ⊓ LinearMap.ker f) j + summand_weight ζ T' (W.map f) j

def char_poly_additivity_over_independent_submodules : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (ζ : L) (T : End L V)
  (W : ι → Submodule L V), iSupIndep W → (∀ i, Module.Finite L (W i)) → (∀ i, ∀ v ∈ W i, T v ∈ W i) →
    ∀ j, summand_weight ζ T (⨆ i, W i) j = ∑ i, summand_weight ζ T (W i) j

def cyclic_chain_rank_bound : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V) (o : ℕ)
  (W : ZMod (o + 2) → Submodule L V), multiplicative_homomorphism_structure e ζ T (⨆ i, W i) → o + 2 ∣ e → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (i + 1)) → (finrank L ↥(⨆ i, W i) : ℝ) ≤ 4 * weighted_eigenspace_rank_sum e ζ T (⨆ i, W i)

def lattice_reduction_axioms_reduced_basis_valuation : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (e : ℕ) (ζ : L)
  (T : End L V) (W : ι → Submodule L V) (σ : Equiv.Perm ι), multiplicative_homomorphism_structure e ζ T (⨆ i, W i) → σ ^ e = 1 → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (σ i)) → ∃ B : ℝ, weighted_eigenspace_rank_sum e ζ T (⨆ i, W i) = ∑ i with σ i = i, weighted_eigenspace_rank_sum e ζ T (W i) + B ∧
    eigenspace_rank_sum_unweighted e ζ T (⨆ i, W i) ≤ ∑ i with σ i = i, eigenspace_rank_sum_unweighted e ζ T (W i) + 4 * B ∧
    ∑ i with σ i ≠ i, (finrank L (W i) : ℝ) ≤ 4 * B

def height_data_structure_ultrafilter_limit_independence : Prop := ∀ (L α : Type) [Field L] (e : ℕ) (ζ : L) (E : Finset α) (tail_span : α → α) (π : Equiv.Perm α),
  0 < e → IsPrimitiveRoot ζ e → π ^ e = 1 →
  (∀ β ∈ E, π β ∈ E ∧ tail_span β ∈ E ∧ tail_span β ≠ β ∧ tail_span (tail_span β) = β ∧ tail_span (π β) = π (tail_span β)) →
    eigenspace_rank_sum_unweighted e ζ (LinearMap.funLeft L L π.symm) (grid_pairs L E tail_span) ≤
      4 * weighted_eigenspace_rank_sum e ζ (LinearMap.funLeft L L π.symm) (grid_pairs L E tail_span) ∧
    ((E.filter fun β => π β ≠ β ∧ π β ≠ tail_span β).card : ℝ) ≤ 8 * weighted_eigenspace_rank_sum e ζ (LinearMap.funLeft L L π.symm) (grid_pairs L E tail_span)

def ultraproduct_transfer_framework : Prop := ∀ (n D : ℕ) (m : ℕ → ℕ), 2 ≤ n → n ≤ 16 * (D + 1) → ∑ i ∈ range n, m i = D →
  (∀ i, 3 * n * m i ≤ 3 * n + 4 * D) → n * ∑ i ∈ Ico 1 n, m i ≤ 2000 * ∑ i ∈ range n, m i * i ∧
    (4000 ≤ D → 2 * n ≤ ∑ i ∈ range n, m i * i)

def modular_arithmetic_bound_lattice_reduction_main : Prop := ∀ (n r d g s : ℕ) (O : Finset ℕ), 0 < r → r < n → 0 < d → d + 2 = 2 * g + s →
  O.card + 1 = d + g → (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) → (∀ j, 1 ≤ j → j < d → j ∈ O) → (g = 1 → 2 ∈ O) →
  (n ≤ d ∨ (∃ o, o ∣ n ∧ n = d + o ∧ 2 ≤ s ∧ s - 1 ∣ n) ∨ (s = 1 ∧ (n ≤ 3 * d ∨ n ≤ 2 * d + 4))) →
    n ≤ r + ∑ j ∈ O, j * r % n ∨ (g = 1 ∧ d = 1 ∧ n ≤ 4 * r + ∑ j ∈ O, j * r % n) ∨
      (n = 3 ∧ s = 4 ∧ d = 2) ∨ (n = 2 ∧ s = 3 ∧ d = 1)

def permutation_agreement_data : Prop := ∀ (L K K' : Type) [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K'] [alg_closed_char_zero_with_transcendental_ext L K]
  [alg_closed_char_zero_with_transcendental_ext L K'] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K'), X'.D (φ X.x) ≠ 0 ∧
  (∀ f, X'.D (φ f) = φ (X.D f) * X'.D (φ X.x)) ∧
  ∀ (P : valuation_subring_data_reduced_basis_valuation L K) (P' : valuation_subring_data_reduced_basis_valuation L K'), P' = P.map_3 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ →
    (∀ q, q ≠ 0 → P'.to_fin_conversion (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.to_fin_conversion q + 2 * X.K P) ∧
    ∀ q, P.upper_tail_sup (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.frame_K_of_other_place / X'.D P'.frame_K_of_other_place) ^ 2) = P.val (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2)

def group_action_on_matroid : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (X : Frame L K),
  (∀ P : valuation_subring_data_reduced_basis_valuation L K, base_tag_true 1 P = P ∧ galois_ratio_value 1 P = 1) ∧ pull X 1 = 1 ∧ ∀ φ ψ : K ≃ₐ[L] K,
    (∀ P, base_tag_true (φ * ψ) P = base_tag_true φ (base_tag_true ψ P)) ∧ pull X (φ * ψ) = pull X φ * pull X ψ ∧
    (∀ n : ℕ, base_tag_true (φ ^ n) = (base_tag_true φ)^[n] ∧ pull X (φ ^ n) = pull X φ ^ n) ∧ Function.Bijective (base_tag_true φ) ∧
    (∀ P f, (base_tag_true φ P).to_fin_conversion (φ f) = P.to_fin_conversion f ∧ (base_tag_true φ P).val (φ f) = P.val f) ∧
    (IsOfFinOrder φ → ∀ P, 0 < galois_action_period φ P ∧ galois_action_period φ P ∣ orderOf φ) ∧
    ∀ P, base_tag_true φ P = P → (∀ f, f ≠ 0 → P.to_fin_conversion (φ f / f) = 0 ∧ P.val (φ f / f) = galois_ratio_value φ P ^ P.to_fin_conversion f) ∧
      (∀ q, q ≠ 0 → P.to_fin_conversion (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = galois_ratio_value φ P ^ (P.to_fin_conversion q + 2 * X.K P + 2)) ∧
      (base_tag_true ψ P = P → galois_ratio_value (φ * ψ) P = galois_ratio_value φ P * galois_ratio_value ψ P)

def meromorphic_order_bound : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (φ : K ≃ₐ[L] K)
  (P : valuation_subring_data_reduced_basis_valuation L K), IsOfFinOrder φ → base_tag_true φ P = P → IsPrimitiveRoot (galois_ratio_value φ P) (orderOf φ)

def ramification_formula : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∃ (h : ℕ) (Z : Finset (valuation_subring_data_reduced_basis_valuation L K)), (∀ P, P ∈ Z ↔ galois_action_period φ P ≠ orderOf φ) ∧
    2 * (genus_2 L K : ℤ) - 2 = orderOf φ * (2 * (h : ℤ) - 2) + ∑ P ∈ Z, (((orderOf φ / galois_action_period φ P : ℕ) : ℤ) - 1)

def frame_branch_basis_condition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∀ Q, galois_action_period φ Q < orderOf φ → galois_action_period φ Q ≤ 2 * genus_2 L K + 2 ∧
    ∀ P, base_tag_true φ P = P → P ≠ Q → galois_action_period φ Q ≤ 2 * genus_2 L K + 1

def ramification_decomposition_existence : Prop := frame_predicate_universal_quantifier fun L K _ _ _ _ E φ _ _ d s => ∃ (h : ℕ) (R : Finset (valuation_subring_data_reduced_basis_valuation L K)),
  (d : ℤ) = orderOf φ * (2 * (h : ℤ) - 2) + ∑ Q ∈ R, ((orderOf φ : ℤ) - (1 - E Q) * galois_action_period φ Q) ∧
  (s : ℤ) = ∑ Q ∈ R, E Q * galois_action_period φ Q ∧ (∀ Q ∈ R, E Q = 1 ∨ galois_action_period φ Q < orderOf φ) ∧
  ∀ P, E P = 1 → base_tag_true φ P = P → P ∈ R

def order_of_bounded_by_degree : Prop := frame_predicate_universal_quantifier fun _ _ _ _ _ _ _ φ _ _ d _ => orderOf φ ≤ 16 * d

def order_dichotomy : Prop := frame_predicate_universal_quantifier fun _ _ _ _ _ _ E φ _ _ d s => ∀ P, E P = 1 → base_tag_true φ P = P → orderOf φ ≤ d ∨
  (∃ o, o ∣ orderOf φ ∧ orderOf φ = d + o ∧ ∃ Q, E Q = 1 ∧ s = galois_action_period φ Q + 1) ∨
  (s = 1 ∧ (orderOf φ ≤ 3 * d ∨ orderOf φ ≤ 2 * d + 4))

def valuation_linear_independence_and_rank : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (P : valuation_subring_data_reduced_basis_valuation L K),
  (∀ (ι : Type) (v : ι → K), (∀ i, v i ≠ 0) → (Function.Injective fun i => P.to_fin_conversion (v i)) → LinearIndependent L v) ∧
  ∀ W : Submodule L K, Module.Finite L W →
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.to_fin_conversion q = j

def eigenvalue_order_divisibility : Prop := frame_predicate_universal_quantifier fun L K _ _ _ X E φ e ζ d s => multiplicative_homomorphism_structure e ζ (pull X φ) (X.R 2 E) ∧
  finrank L (X.R 2 E) + 1 = d + genus_2 L K ∧ ((2 : ℤ) • X.K + E).degree_2 + s = 2 * d ∧
  ∀ j, summand_weight ζ (pull X φ) (X.R 2 E) j ≠ 0 → e ∣ j * orderOf φ

def pullback_order_finite_rank_bound_lattice_reduction_main_2 : Prop := frame_predicate_universal_quantifier fun L _ _ _ _ X E φ _ ζ _ _ => ∀ j,
  3 * orderOf φ * summand_weight ζ (pull X φ) (X.R 2 E) j ≤ 3 * orderOf φ + 4 * finrank L (X.R 2 E)

def tree_data_validity : Prop := frame_predicate_universal_quantifier fun _ _ _ _ _ X E φ e ζ d _ =>
  eigenspace_rank_sum_unweighted e ζ (pull X φ) (X.R 2 E) ≤ 2000 * weighted_eigenspace_rank_sum e ζ (pull X φ) (X.R 2 E) ∧
    (φ ≠ 1 → 5000 ≤ d → 2 ≤ weighted_eigenspace_rank_sum e ζ (pull X φ) (X.R 2 E))

def l_function_analytic : Prop := frame_predicate_universal_quantifier fun L K _ _ _ X E _ _ _ d s => ∀ P, E P = 1 → ∃ O : Finset ℕ,
  O.card + 1 = d + genus_2 L K ∧ (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) ∧ (∀ j, 1 ≤ j → j < d → j ∈ O) ∧
  (genus_2 L K = 1 → 2 ∈ O) ∧ ∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.to_fin_conversion q + 2 * X.K P + 2 = j

def combinatorial_structure_probabilistic_independence_bounds_2 : Prop := frame_predicate_universal_quantifier fun _ _ _ _ _ X E φ e ζ _ _ => ∀ P k (O : Finset ℕ), base_tag_true φ P = P → galois_ratio_value φ P = ζ ^ k →
  (∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.to_fin_conversion q + 2 * X.K P + 2 = j) →
    ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e ≤ weighted_eigenspace_rank_sum e ζ (pull X φ) (X.R 2 E)

def tower_solution : Prop := frame_predicate_universal_quantifier fun L K _ _ _ X E φ e ζ d _ => φ ≠ 1 → ∀ P (k : ℕ), E P = 1 → base_tag_true φ P = P →
  galois_ratio_value φ P = ζ ^ k → 1 ≤ (k : ℝ) / e + weighted_eigenspace_rank_sum e ζ (pull X φ) (X.R 2 E) ∨
    (genus_2 L K = 1 ∧ d = 1 ∧ 1 ≤ 4 * ((k : ℝ) / e) + weighted_eigenspace_rank_sum e ζ (pull X φ) (X.R 2 E)) ∨
    (1 / 4 ≤ (k : ℝ) / e ∧ ∃ Q, E Q = 1 ∧ galois_action_period φ Q = 3) ∨
    (1 / 2 ≤ (k : ℝ) / e ∧ φ ^ 2 = 1 ∧ ∃ Q, E Q = 1 ∧ galois_action_period φ Q = 2)

def extended_scheme_height_properties : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (X : Frame L K)
  (P Q : valuation_subring_data_reduced_basis_valuation L K), genus_2 L K = 0 → P ≠ Q →
  (∀ φ : K ≃ₐ[L] K, (base_tag_true φ P = P → base_tag_true φ Q = Q → galois_ratio_value φ P * galois_ratio_value φ Q = 1) ∧ (base_tag_true φ P = Q → base_tag_true φ Q = P → φ ^ 2 = 1)) ∧
  ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) = 1 ∧
    Q.val (y * (Q.frame_K_of_other_place / X.D Q.frame_K_of_other_place) ^ 2) = 1

def exists_unit_value_at_scaled_element : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (X : Frame L K) (E : divisor_data L K),
  (∀ P, E P = 0 ∨ E P = 1) → 0 < (X.K + E).degree_2 → ∀ P, E P = 1 →
    ∃ q ∈ X.R 2 (E + .single P 1), P.val (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) = 1

def group_action_compatibility_conditions : Prop := descent_theorem_universal_quantifier fun L _ S G e ζ _ => G.σ ^ e = 1 ∧ G.π ^ e = 1 ∧
  (∀ (k : ℕ) β, ((G.π ^ k) β).1 = (G.σ ^ k) β.1 ∧ (G.π ^ k) (S.H_dominates_image β) = S.H_dominates_image ((G.π ^ k) β)) ∧
  (∀ β, (G.π β ∈ S.count_in_N ↔ β ∈ S.count_in_N) ∧ (G.π β ∈ S.two_element_finset ↔ β ∈ S.two_element_finset)) ∧
  (∀ β ∈ S.two_element_finset, S.tail_span (G.π β) = G.π (S.tail_span β)) ∧ (∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.solution_point_data k i φ) ∧
  (∀ k i φ, G.solution_point_data k i φ → (∀ ψ, G.solution_point_data k i ψ → ψ = φ) ∧ (∀ m, G.solution_point_data (k * m) i (φ ^ m)) ∧
    (0 < S.d i → extended_curve_data (S.X i) (S.indicator_divisor i) φ e ζ (S.d i).toNat (S.val i))) ∧ ((∀ i, G.stabilizer_of_fixed_point i) → G.Φ = 1)

def linear_map_T_compatibility : Prop := descent_theorem_universal_quantifier fun L _ S G e ζ _ => multiplicative_homomorphism_structure e ζ G.T (S.poly_degree_bound_structure 2 0) ∧ G.T ^ e = 1 ∧
  (∀ i, ∀ q ∈ index_var S i, G.T q ∈ index_var S (G.σ i)) ∧
  (∀ i φ, G.solution_point_data 1 i φ → ∀ y, G.T (Pi.single i y) = Pi.single i (pull (S.X i) φ y)) ∧
  ∀ q ∈ S.poly_degree_bound_structure 2 0, ∀ β ∈ S.count_in_N,
    (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ))

def short_element_data : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L), S.degree_parity_condition → ∃ f : (∀ i, S.K i) →ₗ[L] (S.dependent_pair_type → L),
  (∀ q ∈ S.poly_degree_bound_structure 2 0, ∀ β, f q β = if β ∈ S.two_element_finset then β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) else 0) ∧
  S.poly_degree_bound_structure 2 0 ⊓ LinearMap.ker f = ⨆ i, index_var S i ∧ (S.poly_degree_bound_structure 2 0).map f = grid_pairs L S.two_element_finset S.tail_span ∧
  ∀ i, S.d i = 0 → index_var S i = ⊥

def uniformly_bounded_params : Prop := descent_theorem_universal_quantifier fun L _ S G e ζ _ => eigenspace_rank_sum_unweighted e ζ G.T (S.poly_degree_bound_structure 2 0) ≤ 2000 * G.A e ζ ∧
  (∀ i φ, G.solution_point_data 1 i φ → 0 < S.d i → weighted_eigenspace_rank_sum e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.indicator_divisor i)) ≤ G.A e ζ) ∧
  (∀ i, ¬G.stabilizer_of_fixed_point i → 5000 ≤ S.d i → 2 ≤ G.A e ζ) ∧ (G.normalized_aeval.card : ℝ) ≤ 8 * G.A e ζ

def character_product_formula : Prop := descent_theorem_universal_quantifier fun _ _ S G _ ζ lam => ∀ β ∈ S.two_element_finset,
  (∀ k φ φ', (G.π ^ k) β = β → G.solution_point_data k β.1 φ → G.solution_point_data k (S.tail_span β).1 φ' →
    galois_ratio_value φ β.2 * galois_ratio_value φ' (S.tail_span β).2 = ζ ^ (k * (lam β + lam (S.tail_span β)))) ∧
  ∀ φ, G.π β = S.tail_span β → G.solution_point_data 2 β.1 φ → galois_ratio_value φ β.2 = ζ ^ (lam β + lam (S.tail_span β))

def noncontracting_embedding : Prop := descent_theorem_universal_quantifier fun _ _ S G e _ lam => ∀ β ∈ S.two_element_finset,
  (G.stabilizer_of_fixed_point β.1 → G.stabilizer_of_fixed_point (S.tail_span β).1 → 1 ≤ cross_rel S e lam β) ∧ (G.stabilizer_of_fixed_point (S.tail_span β).1 → G.π β = β) ∧
  (β ∉ G.normalized_aeval → (G.stabilizer_of_fixed_point β.1 ∨ S.d β.1 < 5000) → (G.stabilizer_of_fixed_point (S.tail_span β).1 ∨ S.d (S.tail_span β).1 < 5000) →
    1 / 10 ^ 11 ≤ cross_rel S e lam β)

def character_bound_disjunction : Prop := descent_theorem_universal_quantifier fun L _ S G e ζ lam => ∀ β ∈ S.two_element_finset, ¬G.stabilizer_of_fixed_point β.1 → G.stabilizer_of_fixed_point (S.tail_span β).1 →
  1 ≤ cross_rel S e lam β + G.A e ζ ∨ (genus_2 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ 1 ≤ 4 * cross_rel S e lam β + G.A e ζ) ∨
  (1 / 2 ≤ cross_rel S e lam β ∧ ∃ β' ∈ S.two_element_finset, β'.1 = β.1 ∧ (S.tail_span β').1 = β.1 ∧ 1 ≤ cross_rel S e lam β')

def partition_and_degree_sum_conditions : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L), S.degree_parity_condition → S.group_action_transitive →
  (∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) → ∃ β ∈ S.two_element_finset, β.1 ∉ s ∧ (S.tail_span β).1 ∈ s) ∧
  (S.count_in_N = ∅ → ∀ i, 0 < S.d i) ∧ (S.count_in_N ≠ ∅ → ∃ β ∈ S.two_element_finset, (S.tail_span β).1 ≠ β.1 ∨ S.d β.1 = ∑ i, S.d i) ∧
  ∀ c : ℤ, (∀ i, S.d i < c) → c ≤ ∑ i, S.d i → ∑ i, S.d i ≤ c * S.two_element_finset.card

def weighted_sum_lower_bound_criterion : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (l : S.dependent_pair_type → ℝ) (p : ℝ), S.degree_parity_condition →
  (∀ β ∈ S.two_element_finset, 0 ≤ l β ∧ l (S.tail_span β) = l β) → (p ≤ 0 ∨ p ≤ (∑ β ∈ S.two_element_finset, l β) / 4 ∨
    (∃ β ∈ S.two_element_finset, ((S.tail_span β).1 ≠ β.1 ∨ 2 ≤ S.d β.1) ∧ p ≤ l β) ∨
    ∃ β ∈ S.two_element_finset, ∃ β' ∈ S.two_element_finset, (S.tail_span β).1 ≠ β.1 ∧ β'.1 = β.1 ∧ (S.tail_span β').1 = β.1 ∧ p ≤ l β / 2 + 3 / 4 * l β') →
      dominated_by_weights S l p

def approximation_data_structure_dual_basis_and_approximation : Prop := descent_theorem_universal_quantifier fun _ _ S G e ζ lam => 10 ^ 20 ≤ ∑ i, S.d i → (S.count_in_N ≠ ∅ ∨ G.Φ ≠ 1) →
  dominated_by_weights S (cross_rel S e lam) (1 - G.A e ζ) ∧ (2 ≤ G.A e ζ ∨ ∃ β ∈ S.two_element_finset, 1 / 10 ^ 11 ≤ cross_rel S e lam β)

def exists_lattice_reduction_main : Prop := inductive_predicate_on_curves fun _ _ _ _ _ _ _ _ _ C b _ M => ∃ N', reduction_stability C b M N'

def valuation_ratio_bound_lattice_reduction_main : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N N' : finite_intermediate_fields L t) (b : ring_hom_data L t), (∃ e u ζ γ, admissible_growth N N' b e u ζ γ) ∧ ∀ e u ζ γ, admissible_growth N N' b e u ζ γ →
    ∀ (k n : ℕ) (c : Ω), c ≠ 0 → neg_log (b.1 c) = n * neg_log (b.1 u) →
      b.1 ((γ ^ k) c / c - algebraMap L Ω (ζ ^ (k * n))) < 1

def galois_action_invariant : Prop := inductive_predicate_on_curves fun _ Ω _ _ _ _ _ _ _ C b S M => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.row_op_closed_property γ b →
  ∃ G : galois_descent_data_lattice_reduction_main S, (∀ k, valuation_compatibility_lattice_reduction_main M (equivalence_instance C (γ ^ k)) G k) ∧ ∀ β, M.edge_length (G.π β) = M.edge_length β

def fixed_point_valuation_condition : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (j : FieldIsomorphism Ω F F) (G : galois_descent_data_lattice_reduction_main S) (k : ℕ),
  valuation_compatibility_lattice_reduction_main M j G k → ∀ β ∈ S.count_in_N, ∀ φ φ' (c : Ω) (η : L), (G.π ^ k) β = β → (G.π ^ k) (S.H_dominates_image β) = S.H_dominates_image β →
  G.solution_point_data k β.1 φ → G.solution_point_data k (S.H_dominates_image β).1 φ' → M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c →
  b (j.τ c / c - algebraMap L Ω η) < 1 → galois_ratio_value φ β.2 * galois_ratio_value φ' (S.H_dominates_image β).2 = η

def linear_equivariance_condition : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ (j : FieldIsomorphism Ω F F) (G : galois_descent_data_lattice_reduction_main S), valuation_compatibility_lattice_reduction_main M j G 1 → j.σ X.x = X.x → ∀ q, (∀ i, M.minimal_bound_implies_main X 2 i q ≤ 1) →
    M.scaled_reduction X 2 (j.σ q) = G.T (M.scaled_reduction X 2 q)) ∧
  ∀ q (a : Ω) (η : L), (∀ i, M.minimal_bound_implies_main X 2 i q ≤ 1) → b (a - algebraMap L Ω η) < 1 → M.scaled_reduction X 2 (a • q) = η • M.scaled_reduction X 2 q

def span_surjectivity_condition : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R 2 0 → orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X 2 b) q → (∀ j i, M.minimal_bound_implies_main X 2 i (q j) ≤ 1) ∧
    LinearIndependent L (fun j => M.scaled_reduction X 2 (q j)) ∧
    Submodule.span L (Set.range fun j => M.scaled_reduction X 2 (q j)) = S.poly_degree_bound_structure 2 0

def galois_witness_conclusion : Prop := inductive_predicate_on_curves fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : galois_descent_data_lattice_reduction_main S), reduction_stability C b M N' →
  admissible_growth C.N N' b e u ζ γ → (∀ k, valuation_compatibility_lattice_reduction_main M (equivalence_instance C (γ ^ k)) G k) → (∀ β, M.edge_length (G.π β) = M.edge_length β) →
  (∀ β ∈ S.count_in_N, ∃ c ∈ N'.1, M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c) →
    (∃ lam, matrix_step_function_data_structure S G e ζ lam ∧ ∀ β ∈ S.two_element_finset, M.chain_property β = cross_rel S e lam β * b.stdBasis_x C.N) ∧
      (S.count_in_N = ∅ → G.Φ = 1 → C.good_function_structure_probabilistic_independence_bounds b)

def cardinality_sum_identity : Prop := inductive_predicate_on_curves fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : galois_descent_data_lattice_reduction_main S) (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), admissible_growth C.N N' b e u ζ γ → valuation_compatibility_lattice_reduction_main M (equivalence_instance C γ) G 1 → multiplicative_homomorphism_structure e ζ G.T (S.poly_degree_bound_structure 2 0) → eigenbasis_span_condition C b q c →
  (∀ j, c j ∈ N'.1) → G.A e ζ * b.stdBasis_x C.N = ∑ j, neg_log (b.1 (c j)) ∧
    eigenspace_rank_sum_unweighted e ζ G.T (S.poly_degree_bound_structure 2 0) = (univ.filter fun j => neg_log (b.1 (c j)) ≠ 0).card

def valuation_cardinality_bound_lattice_reduction_main : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genus_2 Ω F → ∀ b (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), eigenbasis_span_condition C b q c → (∀ p ≤ 0, valuation_threshold_property L C.X b.1 p) ∧ 0 ≤ delta L C.X b.1 ∧
    (univ.filter fun j => neg_log (b.1 (c j)) ≠ 0).card * b.stdBasis_x C.N ≤ 2000 * ∑ j, neg_log (b.1 (c j)) ∧
    (¬C.good_function_structure_probabilistic_independence_bounds b → (∀ p ≤ b.stdBasis_x C.N - ∑ j, neg_log (b.1 (c j)), valuation_threshold_property L C.X b.1 p) ∧
      2 * b.stdBasis_x C.N ≤ ∑ j, neg_log (b.1 (c j)) + 10 ^ 12 * delta L C.X b.1)

def exists_data_lattice_reduction_main : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => ∀ b r, r + 3 = 3 * genus_2 Ω F →
  ∃ (q : Fin r → F) (c : Fin r → Ω), eigenbasis_span_condition C b q c

def drop_bound_by_cardinality : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => ∀ b (r : ℕ) (q : Fin r → F) (c : Fin r → Ω),
  eigenbasis_span_condition C b q c →
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ (univ.filter fun j => neg_log (b.1 (c j)) ≠ 0).card * b.stdBasis_x C.N

def properties_lattice_reduction_main : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ N : finite_intermediate_fields L t,
  finite_dg_structure (defect_bound_expression N) ∧ step_mean (defect_bound_expression N) = N.defect_value

def shifted_derivation_valuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ N : finite_intermediate_fields L t,
  (∀ c, (∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) → c ∈ N.1) ∧ ∀ d : Derivation ℤ Ω Ω, (d t = 0 ∨ d t = 1) →
    (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
      (∀ c ∈ N.1, d c ∈ N.1) ∧ ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c)

def derivation_valuation_extremal : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t) (d : Derivation ℤ Ω Ω), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) →
  ∀ w ∈ N.1, neg_log (b.1 w) = b.stdBasis_x N → d w ≠ 0 ∧ neg_log (b.1 (d w)) = -defect_bound_expression N b ∧
    ∀ c ∈ N.1, b.1 c ≤ 1 → b.1 (d c) ≤ b.1 (d w)

def valuation_height_bounds_2 : Prop := inductive_predicate_on_derivations fun L _ _ _ _ _ _ _ t C _ d₀ d a₀ a => ∀ b : ring_hom_data L t, ∀ w ∈ C.N.1,
  neg_log (b.1 w) = b.stdBasis_x C.N → ∀ q ∈ C.X.R 2 0,
    b.1 ((if C.good_function_structure_probabilistic_independence_bounds b then 1 else w) / d₀ w * frame_deriv_sum C.X a₀ q) ≤ C.ν 2 b q ∧
    ∀ i, b.1 (frame_deriv_sum C.X (a i) q - d i w / d₀ w * frame_deriv_sum C.X a₀ q) ≤ C.ν 2 b q

def basis_nonvanishing_det_property : Prop := inductive_predicate_on_derivations fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => frame_separates_derivations C.X ∧
  (∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) → frame_deriv_sum C.X a₀ q ∈ C.N.1 ∧ ∀ i, frame_deriv_sum C.X (a i) q ∈ C.N.1) ∧
  (∃ f : F →ₗ[Ω] Ω, (∀ q ∈ C.X.R 2 0, f q = frame_deriv_sum C.X a₀ q) ∧ (C.X.R 2 0).map f = ⊤) ∧
  (∃ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0) ∧
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → LinearIndependent Ω e ∧ derivative_product C.X a₀ a e ≠ 0 ∧
    ∀ g : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, derivative_product C.X a₀ a (fun i => ∑ j, g i j • e j) = g.det * derivative_product C.X a₀ a e

def delta_function_structure : Prop := inductive_predicate_on_derivations fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => ∀ b (q e : Fin (r + 1) → F) (c : Fin (r + 1) → Ω),
  eigenbasis_span_condition C b q c → Submodule.span Ω (Set.range e) = C.X.R 2 0 →
    negative_inner_sum C a₀ a e b ≤ (if C.good_function_structure_probabilistic_independence_bounds b then 0 else b.stdBasis_x C.N) - ∑ j, neg_log (b.1 (c j))

def main_estimate_property : Prop := inductive_predicate_on_derivations fun L Ω F _ _ _ _ _ _ C r _ _ a₀ a => 10 ^ 20 ≤ genus_2 Ω F →
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → ∀ b, valuation_threshold_property L C.X b.1 (negative_inner_sum C a₀ a e b) ∧
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ 2000 * (10 ^ 12 * delta L C.X b.1 - 2 * negative_inner_sum C a₀ a e b) ∧
    ∀ q ∈ C.X.R 2 0, (b.1 (frame_deriv_sum C.X a₀ q) : ℝ) ≤
      Real.exp (defect_bound_expression C.N b + 10 ^ 12 * delta L C.X b.1 - negative_inner_sum C a₀ a e b) * C.ν 2 b q

def kernel_intersection_bound : Prop := ∀ (L Ω V : Type) [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] (t : Ω),
  transcendental_extension_setup L t → ∀ (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (f : V →ₗ[Ω] Ω) (ψ : ring_hom_data L t → ℝ), admissible_norm ν W →
  W.map f = ⊤ → finite_dg_structure ψ → (∀ b, ∀ v ∈ W, (b.1 (f v) : ℝ) ≤ Real.exp (ψ b) * ν b v) →
    volume_of_submodule ν W - step_mean ψ ≤ volume_of_submodule ν (W ⊓ LinearMap.ker f)

def eigenvalue_decomposition_hypothesis_a : Prop := eigenvalue_decomposition_main_claim
def eigenvalue_implication_a_to_b : Prop := eigenvalue_decomposition_main_claim → eigenvalue_decomposition_functoriality
def eigenvalue_decomposition_hypothesis_c : Prop := char_poly_additivity_over_independent_submodules
def implication_a_to_d_prop : Prop := eigenvalue_decomposition_main_claim → cyclic_chain_rank_bound
def implication_a_c_d_to_e_prop : Prop := eigenvalue_decomposition_main_claim → char_poly_additivity_over_independent_submodules → cyclic_chain_rank_bound → lattice_reduction_axioms_reduced_basis_valuation
def implication_a_e_to_f_prop : Prop := eigenvalue_decomposition_main_claim → lattice_reduction_axioms_reduced_basis_valuation → height_data_structure_ultrafilter_limit_independence
def rank_two_boundedness_prop : Prop := ultraproduct_transfer_framework
def hypothesis_h_prop : Prop := modular_arithmetic_bound_lattice_reduction_main
def full_axioms_to_frame_compat_prop : Prop := conjecture_bundle_reduced_basis_valuation → permutation_agreement_data
def implication_i_j_to_k_prop : Prop := conjecture_bundle_reduced_basis_valuation → permutation_agreement_data → group_action_on_matroid
def implication_i_k_to_l_prop : Prop := conjecture_bundle_reduced_basis_valuation → group_action_on_matroid → meromorphic_order_bound
def implication_i_k_to_m : Prop := conjecture_bundle_reduced_basis_valuation → group_action_on_matroid → ramification_formula
def good_element_alias : Prop := group_action_on_matroid → ramification_formula → frame_branch_basis_condition
def ramification_decomposition_from_group_action : Prop := group_action_on_matroid → ramification_formula → ramification_decomposition_existence
def order_bounded_from_decomposition : Prop := group_action_on_matroid → frame_branch_basis_condition → ramification_decomposition_existence → order_of_bounded_by_degree
def order_dichotomy_from_decomposition : Prop := group_action_on_matroid → frame_branch_basis_condition → ramification_decomposition_existence → order_dichotomy
def valuation_rank_from_lattice_axioms : Prop := conjecture_bundle_reduced_basis_valuation → valuation_linear_independence_and_rank
def eigenvalue_divisibility_from_axioms : Prop := conjecture_bundle_reduced_basis_valuation → permutation_agreement_data → group_action_on_matroid → eigenvalue_order_divisibility
def pullback_rank_bound_from_all_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → permutation_agreement_data → group_action_on_matroid → ramification_formula → valuation_linear_independence_and_rank → eigenvalue_order_divisibility → pullback_order_finite_rank_bound_lattice_reduction_main_2
def cardinality_bounded_property : Prop := eigenvalue_decomposition_main_claim → ultraproduct_transfer_framework → order_of_bounded_by_degree → eigenvalue_order_divisibility → pullback_order_finite_rank_bound_lattice_reduction_main_2 → tree_data_validity
def val_prop_3 : Prop := conjecture_bundle_reduced_basis_valuation → valuation_linear_independence_and_rank → eigenvalue_order_divisibility → l_function_analytic
def lattice_axioms_to_linear_independence_vanishing : Prop := conjecture_bundle_reduced_basis_valuation → eigenvalue_decomposition_main_claim → group_action_on_matroid → valuation_linear_independence_and_rank → eigenvalue_order_divisibility → combinatorial_structure_probabilistic_independence_bounds_2
def implies_field_extension_valuation_4 : Prop := modular_arithmetic_bound_lattice_reduction_main → group_action_on_matroid → meromorphic_order_bound → order_dichotomy → l_function_analytic → combinatorial_structure_probabilistic_independence_bounds_2 → tower_solution
def lattice_axioms_to_two_point_galois_norm : Prop := conjecture_bundle_reduced_basis_valuation → group_action_on_matroid → extended_scheme_height_properties
def lattice_axioms_to_unit_value_existence : Prop := conjecture_bundle_reduced_basis_valuation → exists_unit_value_at_scaled_element
def lattice_skeleton_action_to_compatibility : Prop := conjecture_bundle_reduced_basis_valuation → skeleton_axioms → group_action_on_matroid → group_action_compatibility_conditions
def lattice_skeleton_frame_to_linear_map_compatibility : Prop := conjecture_bundle_reduced_basis_valuation → skeleton_axioms → permutation_agreement_data → group_action_compatibility_conditions → linear_map_T_compatibility
def configuration_from_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → skeleton_axioms → extended_scheme_height_properties → exists_unit_value_at_scaled_element → short_element_data
def prop_implication_a_lattice_reduction_main_2 : Prop := skeleton_axioms → eigenvalue_decomposition_main_claim → eigenvalue_decomposition_functoriality → lattice_reduction_axioms_reduced_basis_valuation → height_data_structure_ultrafilter_limit_independence → eigenvalue_order_divisibility → tree_data_validity → group_action_compatibility_conditions → linear_map_T_compatibility →
  short_element_data → uniformly_bounded_params
def prop_5_hypothesis_chain : Prop := skeleton_axioms → group_action_on_matroid → extended_scheme_height_properties → group_action_compatibility_conditions → character_product_formula
def local_four_hypothesis_implication : Prop := skeleton_axioms → group_action_on_matroid → meromorphic_order_bound → order_of_bounded_by_degree → group_action_compatibility_conditions → character_product_formula → noncontracting_embedding
def prop_8_hypothesis_chain : Prop := skeleton_axioms → group_action_on_matroid → tower_solution → group_action_compatibility_conditions → uniformly_bounded_params → character_product_formula → noncontracting_embedding → character_bound_disjunction
def prop_single_hypothesis_a : Prop := skeleton_axioms → partition_and_degree_sum_conditions
def prop_single_hypothesis_b : Prop := skeleton_axioms → weighted_sum_lower_bound_criterion
def prop_8_hypothesis_chain_b : Prop := skeleton_axioms → group_action_compatibility_conditions → uniformly_bounded_params → noncontracting_embedding → character_bound_disjunction → partition_and_degree_sum_conditions → weighted_sum_lower_bound_criterion → approximation_data_structure_dual_basis_and_approximation
def prop3_hypothesis_chain_a_variant : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → exists_lattice_reduction_main
def prop2_hypothesis_chain_a_variant : Prop := combined_axioms_bundle → valuation_ratio_bound_lattice_reduction_main
def implication_prop_f_g_to_h : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → galois_action_invariant
def prop4_hypothesis_chain_a_variant : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → group_action_on_matroid → fixed_point_valuation_condition
def prop4_hypothesis_chain_b_variant : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → linear_equivariance_condition
def prop_hypothesis_chain_four : Prop := combined_axioms_bundle → main_structure_reduced_basis_valuation → differential_operator_structure → linear_equivariance_condition → span_surjectivity_condition
def prop5_hypothesis_chain_c_variant : Prop := main_structure_reduced_basis_valuation → def_derivation_height_main_2 → valuation_ratio_bound_lattice_reduction_main → fixed_point_valuation_condition → galois_witness_conclusion
def prop5_hypothesis_chain_d_variant : Prop := eigenvalue_decomposition_main_claim → valuation_ratio_bound_lattice_reduction_main → linear_equivariance_condition → span_surjectivity_condition → cardinality_sum_identity
def prop_13_hypothesis_chain : Prop := combined_axioms_bundle → main_structure_reduced_basis_valuation → frame_existence_property_reduced_basis_valuation → delta_function_and_lacunary_formula → linear_map_T_compatibility → uniformly_bounded_params → approximation_data_structure_dual_basis_and_approximation → exists_lattice_reduction_main →
  valuation_ratio_bound_lattice_reduction_main → galois_action_invariant → galois_witness_conclusion → cardinality_sum_identity → valuation_cardinality_bound_lattice_reduction_main
def prop_implication_a_lattice_reduction_main_3 : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → exists_data_lattice_reduction_main
def prop_implication_chain_12_lattice_reduction_main : Prop := combined_axioms_bundle → valuation_growth_and_submultiplicativity → drop_bound_by_cardinality
def prop_implication_c_lattice_reduction_main : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → properties_lattice_reduction_main
def main_implication_8_extended_scheme_cofinal_bounds : Prop := conjecture_bundle_reduced_basis_valuation → shifted_derivation_valuation
def prop_implication_e_lattice_reduction_main : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → shifted_derivation_valuation → derivation_valuation_extremal
def prop_implication_f_lattice_reduction_main : Prop := combined_axioms_bundle → derivation_extension_and_trace → sublevel_set_inclusion → divisibility_condition_artin_hasse_witt_product → derivation_valuation_extremal → valuation_height_bounds_2
def evaluation_bounds_and_jacobian : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → shifted_derivation_valuation → basis_nonvanishing_det_property
def prop_a_implies_prop_e : Prop := combined_axioms_bundle → shifted_derivation_valuation → derivation_valuation_extremal → valuation_height_bounds_2 → basis_nonvanishing_det_property → delta_function_structure
def prop_implication_i_lattice_reduction_main_3 : Prop := combined_axioms_bundle → valuation_cardinality_bound_lattice_reduction_main → exists_data_lattice_reduction_main → drop_bound_by_cardinality → derivation_valuation_extremal → valuation_height_bounds_2 → delta_function_structure → main_estimate_property
def localization_and_integral_closure : Prop := combined_axioms_bundle → kernel_intersection_bound
def universal_sum_bound : Prop := combined_axioms_bundle → valuation_growth_and_submultiplicativity → delta_function_and_lacunary_formula → nonnegativity_and_upper_bound → power_condition → properties_lattice_reduction_main → valuation_height_bounds_2 → basis_nonvanishing_det_property → main_estimate_property →
  kernel_intersection_bound → bounded_depth_valuation_condition

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
