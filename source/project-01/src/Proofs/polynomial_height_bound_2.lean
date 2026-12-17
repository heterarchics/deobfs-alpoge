import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

private theorem poly_degree_monotone_algebraic_independence_bounding (hL : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem one_has_property (hL : polynomial_l1_norm_height) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : bounded_height_number_field_conditions 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem height_bound_integer_constant_polynomial_height_bound_3 (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem degree_neg_height_degree_bounds_2 (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem degree_add_height_degree_bounds_2 (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g Q) : bounded_height_number_field_conditions (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem coeff_bound_mul_coefficient_bound_shift (hL : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem pow_ball_containment_algebraic_dependence (hL : polynomial_l1_norm_height) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem sum_and_prod (hL : polynomial_l1_norm_height) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) ∧ bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem height_matrix_det_bound (hL : polynomial_l1_norm_height) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, bounded_height_number_field_conditions g (M i j)) :
    bounded_height_number_field_conditions (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem height_bound_matrix_entry (hL : polynomial_l1_norm_height) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : bounded_height_number_field_conditions 1 (pair_generator (γ := γ) j f q) := by
  apply one_has_property hL
  unfold pair_generator
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem height_adjugate_matrix (hL : polynomial_l1_norm_height) (𝓛 : system_data (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    bounded_height_number_field_conditions ((s + r) * (1 + (s + r))) ((square_matrix_from (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := height_matrix_det_bound hL (g := 1) ((square_matrix_from (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply one_has_property hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact height_bound_matrix_entry hL j f (a, b))
  simpa using h

private theorem height_bound_linear_map_entry (hL : polynomial_l1_norm_height) {g : ℕ} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (𝓛 : system_data (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : bounded_height_number_field_conditions (g + 2) (matrix_entry_sigma_v P 𝓛 j f l k) := by
  have hu : bounded_height_number_field_conditions 1 (bool_generator (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    one_has_property hL (Or.inl ⟨_, rfl⟩)
  have ratio_le_sum_cross : bounded_height_number_field_conditions 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply one_has_property hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : bounded_height_number_field_conditions 1 (P.extend_derivations_to_adjoin (variable_bundle (γ := 𝓛.γ)) j l k) := by
    apply one_has_property hL
    unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := coeff_bound_mul_coefficient_bound_shift hL (coeff_bound_mul_coefficient_bound_shift hL hu (pow_ball_containment_algebraic_dependence hL ratio_le_sum_cross (P.σ j k))) hF
  refine poly_degree_monotone_algebraic_independence_bounding hL ?_ h
  have := hσ j k
  omega

theorem main_result_placeholder_witt_vector_valuation_filtration_3 : cross_term_valuation_bound_witt_vector_valuation_filtration_3 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, h_n_component, witness_8, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (witness_8 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : bounded_height_number_field_conditions (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (sum_and_prod hL Finset.univ _ (fun k _ =>
      coeff_bound_mul_coefficient_bound_shift hL (height_bound_linear_map_entry hL P 𝓛 hσ j f l k) (height_adjugate_matrix hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : bounded_height_number_field_conditions g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply height_bound_integer_constant_polynomial_height_bound_3 hL
    have h1 := (h_n_component f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : bounded_height_number_field_conditions 1 (kind_one_indicator (γ := 𝓛.γ) P j f i) := by
    apply one_has_property hL
    unfold kind_one_indicator
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : bounded_height_number_field_conditions ((s + r) * 1) (∏ i' : Fin (s + r), pair_generator (γ := 𝓛.γ) j f (i', i')) := by
    have h := (sum_and_prod hL Finset.univ _ (fun i' _ =>
      height_bound_matrix_entry (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := coeff_bound_mul_coefficient_bound_shift hL (coeff_bound_mul_coefficient_bound_shift hL he hy) hd
  have hB' : bounded_height_number_field_conditions (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := poly_degree_monotone_algebraic_independence_bounding hL (by omega) hB
  have hsub := degree_add_height_degree_bounds_2 hL hA (degree_neg_height_degree_bounds_2 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine poly_degree_monotone_algebraic_independence_bounding hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end bounded_height_framework_2.witt_vector_valuation_filtration
