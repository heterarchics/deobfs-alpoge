import Proofs.poly_variable_generators

namespace bounded_height_framework.witt_vector_valuation_filtration
open Fintype (card)
open polynomial_variable_generators (variable_index_type_polynomial_variable_generators)

namespace variable_index_cardinality_cubic_bound

theorem variable_index_type_cardinality_formula (s r : ℕ) (φ : Type) [Fintype φ] :
    card (variable_index_type_polynomial_variable_generators s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [variable_index_type_polynomial_variable_generators, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem cubic_bound_s_plus_one {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem cubic_bound_linear_plus_product {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end variable_index_cardinality_cubic_bound

theorem cardinality_bound_conjecture_witt_vector_valuation_filtration_3_2 : variable_index_cardinality_cubic_bound := by
  intro s r φ _
  rw [variable_index_cardinality_cubic_bound.variable_index_type_cardinality_formula]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := variable_index_cardinality_cubic_bound.cubic_bound_s_plus_one (n := s + r) hs
  have h2 := variable_index_cardinality_cubic_bound.cubic_bound_linear_plus_product (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

theorem product_valuation_bound_holds : product_valuation_bound_witt_vector_valuation_filtration_3 := by
  intro hL σ ι _ F a N B b k ha hF
  have house_pow_le_pow_house : ∀ i, main_estimates_and_descent (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have H_product_rule : main_estimates_and_descent (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => house_pow_le_pow_house i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha H_product_rule

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators
open Fintype (card)

namespace polynomial_height_bounds_3

variable {σ : Type}

theorem height_le_mono (hL : polynomial_l1_norm_height) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hL σ σ g g' P P).1 h hP

theorem of_zero_x (hL : polynomial_l1_norm_height) (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem height_variable_polynomial_height_bounds_3 (hL : polynomial_l1_norm_height) (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem degree_one_is_any (hL : polynomial_l1_norm_height) : main_estimates_and_descent 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem degree_pderiv (hL : polynomial_l1_norm_height) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (i : σ) :
    main_estimates_and_descent (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem height_rename_preserves {τ : Type} (hL : polynomial_l1_norm_height) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P)
    (f : σ → τ) : main_estimates_and_descent g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem gheight_matrix_det (hL : polynomial_l1_norm_height) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, main_estimates_and_descent g (M i j)) : main_estimates_and_descent (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem height_matrix_entry (hL : polynomial_l1_norm_height) {s r : ℕ} {φ γ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    main_estimates_and_descent 1 (P.param_matrix (variable_bundle (γ := γ) (φ := φ)) j l k) := by
  unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
  split_ifs
  · exact height_variable_polynomial_height_bounds_3 hL _
  · exact degree_one_is_any hL
  · exact of_zero_x hL 1

theorem height_matrix_transform (hL : polynomial_l1_norm_height) {s r : ℕ} {φ γ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : ℕ) :
    main_estimates_and_descent ((s + r) * (1 + (s + r))) (determinant_polynomial_polynomial_variable_generators (γ := γ) (φ := φ) P j) :=
  gheight_matrix_det hL _ fun _ _ => height_matrix_entry hL P j _ _

theorem height_lattice_construction (hL : polynomial_l1_norm_height) {s r g : ℕ} {φ : Type} (𝓛 : system_data (Fin s) r)
    (h : 𝓛.size_parameter_class g) : main_estimates_and_descent (r * (2 * g + r)) (labeled_matrix_polynomial (φ := φ) 𝓛) := by
  unfold labeled_matrix_polynomial jacobian_matrix_outside_set
  refine height_rename_preserves hL (gheight_matrix_det hL _ fun i j => ?_) _
  exact degree_pderiv hL (height_rename_preserves hL (h.2.2 i) _) _

end polynomial_height_bounds_3

open polynomial_height_bounds_3 in
theorem height_module_assembly : polynomial_height_bounds_3 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact height_le_mono hL h1 (height_variable_polynomial_height_bounds_3 hL _)
  · exact height_le_mono hL h1 (height_variable_polynomial_height_bounds_3 hL _)
  · exact height_le_mono hL h1 (by simpa [indexed_polynomial_family, size] using height_variable_polynomial_height_bounds_3 hL _)
  · refine height_le_mono hL ?_ (height_matrix_transform hL P j)
    nlinarith
  · refine height_le_mono hL h1 ?_
    show main_estimates_and_descent 1 (pair_generator _ _ _)
    simpa [pair_generator] using height_variable_polynomial_height_bounds_3 hL _
  · refine height_le_mono hL ?_ (height_lattice_construction hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators
open Fintype (card)

namespace main_valuation_bounds

theorem card_bounded {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (simplified_variable_index_type s r φ) ≤ (g + 2) ^ 3 := by
  simp only [simplified_variable_index_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem preserved_under_cardinality_polynomial_bounds (hL : polynomial_l1_norm_height) (hF : product_valuation_bound_witt_vector_valuation_filtration_3) (hU : polynomial_height_bounds_3)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {𝓛 : system_data (Fin s) r}
    (hP : bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛) (k : simplified_variable_index_type s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : main_estimates_and_descent b a) : main_estimates_and_descent (b + 9 * (g + 2) ^ 7) (adjusted_powered_product P 𝓛 g k a) := by
  have hc : card (simplified_variable_index_type s r φ) ≤ (g + 2) ^ 3 :=
    card_bounded (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (indexed_polynomial_family P 𝓛) a (place_valuation_count g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (simplified_variable_index_type s r φ) * (place_valuation_count g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (place_valuation_count g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_weight_3 : (g + 2) ^ 3 * (place_valuation_count g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [place_valuation_count]; ring
  omega

theorem ten_g_plus_two_pow7_le_pow20 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end main_valuation_bounds

open main_valuation_bounds in
theorem holds_witt_vector_valuation_filtration_3_2 : main_valuation_bounds := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have eval_sum_result := ten_g_plus_two_pow7_le_pow20 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : main_estimates_and_descent 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := preserved_under_cardinality_polynomial_bounds hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : adjusted_powered_product P 𝓛 g (fun _ => 0) 1 = pair_with_bool P 𝓛 g := by
      simp [adjusted_powered_product, pair_with_bool]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := preserved_under_cardinality_polynomial_bounds hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

namespace integrality_hypothesis

variable {σ : Type}

private lemma mono (hL : polynomial_l1_norm_height) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma variable_degree_one_ball_containment_degree (hL : polynomial_l1_norm_height) (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma zero_satisfies_property_ball_containment_degree (hL : polynomial_l1_norm_height) (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma one_satisfies_property_ball_containment_degree (hL : polynomial_l1_norm_height) (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma variable_power_degree (hL : polynomial_l1_norm_height) (i : σ) (k : ℕ) :
    main_estimates_and_descent k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (variable_degree_one_ball_containment_degree hL i) k

private lemma mixed_monomial_degree (hL : polynomial_l1_norm_height) (i i' : σ) (k : ℕ) :
    main_estimates_and_descent (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (variable_degree_one_ball_containment_degree hL i) (variable_power_degree hL i' k)

end integrality_hypothesis

open integrality_hypothesis in
theorem property_holds_for_all_polynomials : integrality_hypothesis := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, main_estimates_and_descent ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (variable_degree_one_ball_containment_degree hL i)
  have h0 : main_estimates_and_descent ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := zero_satisfies_property_ball_containment_degree hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact one_satisfies_property_ball_containment_degree hL _
  · unfold pair_generator
    split_ifs
    · exact hX _
    · exact h0
  · unfold kind_one_indicator
    split_ifs
    · exact hX _
    · exact h0
  · unfold poly_scaled_by_shape_exponent_neg single_entry_row bool_generator
    have := hW f l
    exact mono hL (by omega) (mixed_monomial_degree hL _ _ _)
  · unfold poly_scaled_by_shape_exponent_pos bool_generator
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (variable_power_degree hL _ _)
  · unfold base_element_power_by_sign single_entry_row
    exact mono hL (by split_ifs <;> omega) (variable_power_degree hL _ _)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

private theorem height_le_mono (hL : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem degree_one_is_any (hL : polynomial_l1_norm_height) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : main_estimates_and_descent 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem integer_height_bound_height_bound_arithmetic_3 (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : main_estimates_and_descent g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem height_bound_neg (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem grade_additivity_sum (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) : main_estimates_and_descent (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem valuation_mul_mem (hL : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_bound_pow (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) (k : ℕ) : main_estimates_and_descent (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem height_bound_finset_sum_prod (hL : polynomial_l1_norm_height) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) ∧ main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem gheight_matrix_det (hL : polynomial_l1_norm_height) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, main_estimates_and_descent g (M i j)) :
    main_estimates_and_descent (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem height_bound_matrix_entry (hL : polynomial_l1_norm_height) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : main_estimates_and_descent 1 (pair_generator (γ := γ) j f q) := by
  apply degree_one_is_any hL
  unfold pair_generator
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem g_divides_adjugate_entry (hL : polynomial_l1_norm_height) (𝓛 : system_data (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    main_estimates_and_descent ((s + r) * (1 + (s + r))) ((square_matrix_from (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := gheight_matrix_det hL (g := 1) ((square_matrix_from (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply degree_one_is_any hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact height_bound_matrix_entry hL j f (a, b))
  simpa using h

private theorem height_bound_linear_map_entry (hL : polynomial_l1_norm_height) {g : ℕ} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (𝓛 : system_data (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : main_estimates_and_descent (g + 2) (matrix_entry_sigma_v P 𝓛 j f l k) := by
  have hu : main_estimates_and_descent 1 (bool_generator (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    degree_one_is_any hL (Or.inl ⟨_, rfl⟩)
  have boolean_component_weight : main_estimates_and_descent 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply degree_one_is_any hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : main_estimates_and_descent 1 (P.param_matrix (variable_bundle (γ := 𝓛.γ)) j l k) := by
    apply degree_one_is_any hL
    unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := valuation_mul_mem hL (valuation_mul_mem hL hu (height_bound_pow hL boolean_component_weight (P.σ j k))) hF
  refine height_le_mono hL ?_ h
  have := hσ j k
  omega

theorem main_result_placeholder_witt_vector_valuation_filtration_3 : cross_term_valuation_bound_witt_vector_valuation_filtration_3 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, h_n_component, witness_3, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (witness_3 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : main_estimates_and_descent (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (height_bound_finset_sum_prod hL Finset.univ _ (fun k _ =>
      valuation_mul_mem hL (height_bound_linear_map_entry hL P 𝓛 hσ j f l k) (g_divides_adjugate_entry hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : main_estimates_and_descent g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply integer_height_bound_height_bound_arithmetic_3 hL
    have h1 := (h_n_component f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : main_estimates_and_descent 1 (kind_one_indicator (γ := 𝓛.γ) P j f i) := by
    apply degree_one_is_any hL
    unfold kind_one_indicator
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : main_estimates_and_descent ((s + r) * 1) (∏ i' : Fin (s + r), pair_generator (γ := 𝓛.γ) j f (i', i')) := by
    have h := (height_bound_finset_sum_prod hL Finset.univ _ (fun i' _ =>
      height_bound_matrix_entry (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := valuation_mul_mem hL (valuation_mul_mem hL he hy) hd
  have hB' : main_estimates_and_descent (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := height_le_mono hL (by omega) hB
  have hsub := grade_additivity_sum hL hA (height_bound_neg hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine height_le_mono hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end bounded_height_framework.witt_vector_valuation_filtration

end
