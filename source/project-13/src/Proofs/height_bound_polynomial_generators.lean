import Proofs.hermite_bound_matrix_data

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One

def algebraic_specialization_preservation (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, main_estimates_and_descent g h → aeval y h = 0 → aeval w h = 0

abbrev extended_index_type_height_bound_main_4 (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def build_triple {ι S : Type} {s s' r' : ℕ} (z : matrix_data_bundle ι s s' r' S) : extended_index_type_height_bound_main_4 ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mv_polynomial_generators (ι : Type) (s s' r' : ℕ) : matrix_data_bundle ι s s' r' (MvPolynomial (extended_index_type_height_bound_main_4 ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def degree_bound_formula_height_bound_main_4 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def aux_bound_nwdl (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def aux_bound_ng (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def combined_degree_bound_height_bound_main_4 (N g W D l' : ℕ) : ℕ := 4 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + N * N + 4)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

def rational_function_split : Prop := polynomial_l1_norm_height →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, bounded_rational_expression e w (q f)) → main_estimates_and_descent g P →
      main_estimates_and_descent g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    bounded_rational_expression (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def denominator_clearing_height : Prop := polynomial_l1_norm_height →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  algebraic_specialization_preservation (2 * (g + 1) * (card Ψ * e + 1)) y w → algebraic_specialization_preservation g (Sum.elim y q) (Sum.elim w q')

def cramer_rule_determinant : Prop := polynomial_l1_norm_height → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, main_estimates_and_descent g (M i j)) →
  (∀ i, main_estimates_and_descent g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      bounded_rational_expression ((card ι + 1) * (g + card ι + 1)) w (y j)

def kappa_map_commutes : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.reduction_leading_minor (z.map f) i = f (κ.reduction_leading_minor z i)) ∧ κ.pair_def (z.map f) = f (κ.pair_def z) ∧
    (∀ i, κ.indicator_map (z.map f) i = Prod.map f (Prod.map f id) (κ.indicator_map z i)) ∧
    κ.power_param (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.power_param z D W l')

def polynomial_height_bound : Prop := polynomial_l1_norm_height → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r), s' ≤ card σ → κ.bounded_error_term W →
  let z := mv_polynomial_generators (σ ⊕ Fin r) s s' r'
  let b := aux_bound_nwdl (card σ + r) W D l'
  (∀ i, main_estimates_and_descent b (κ.reduction_leading_minor z i)) ∧ main_estimates_and_descent b (κ.pair_def z) ∧
    (∀ i, main_estimates_and_descent b (κ.indicator_map z i).1 ∧ main_estimates_and_descent b (κ.indicator_map z i).2.1) ∧
    main_estimates_and_descent b (κ.power_param z D W l').1 ∧ main_estimates_and_descent b (κ.power_param z D W l').2.1

def problem_data_encoding : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r | κ.bounded_error_term W}.Finite ∧
    Set.ncard {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r | κ.bounded_error_term W} ≤ degree_bound_formula_height_bound_main_4 (card σ + r) s' W

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

def bad_set_cardinality_bound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (degree_bound_formula_height_bound_main_4 N s' W + 1)

def height_bound_expression_height_bound_main_4 (N g W D l' : ℕ) : ℕ :=
  100 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + 3) * (N + 1) ^ 2 * (aux_bound_ng N g + g + 2)

def extended_polynomial_rename {σ : Type} {r : ℕ} (𝓛 : system_data σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end

section

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open bounded_height_framework.V.four_distinct_indices bounded_height_framework.One

def bounding_exponent (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def chain_of_upper_bounds : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + bad_set_cardinality_bound N s' W ≤ bounding_exponent a g ∧ height_bound_expression_height_bound_main_4 N g W D l' ≤ bounding_exponent a g ∧
    2 * (combined_degree_bound_height_bound_main_4 N g W D l' + 1) * (bad_set_cardinality_bound N s' W * height_bound_expression_height_bound_main_4 N g W D l' + 1) ≤ bounding_exponent a g ∧
    degree_bound_formula_height_bound_main_4 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ bounding_exponent a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        bounding_exponent a g ∧
    bounding_exponent a g ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open Fintype (card)

namespace polynomial_height_bound

section Laws
variable {ι : Type} (hB : polynomial_l1_norm_height)
include hB

theorem height_le_mono {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem of_zero_x (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem height_variable_polynomial_height_bounds_3 (i : ι) : main_estimates_and_descent 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem integer_height_bound_height_bound_arithmetic_3 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    main_estimates_and_descent g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem degree_one_is_any (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial ι ℤ) := by
  simpa using integer_height_bound_height_bound_arithmetic_3 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem height_bound_neg {g : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem grade_additivity_sum {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem valuation_mul_mem {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem height_bound_pow {g : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P) (k : ℕ) :
    main_estimates_and_descent (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem matrix_lead_height_bound {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, main_estimates_and_descent g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : main_estimates_and_descent (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact height_le_mono hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : polynomial_l1_norm_height)
include hB

theorem entry_height_bound_W_plus_2 (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r) (hL : κ.bounded_error_term W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    main_estimates_and_descent (W + 2) (κ.triple_from_pair (mv_polynomial_generators (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, main_estimates_and_descent 1 (Fin.append ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact height_variable_polynomial_height_bounds_3 hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact degree_one_is_any hB 1
      · exact of_zero_x hB 1
  have he : ∀ l, main_estimates_and_descent W ((κ.e l : ℤ) : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    integer_height_bound_height_bound_arithmetic_3 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [filtration_data_structure_submodule_filtration_floor_decomposition.triple_from_pair]
  split_ifs
  · rw [sub_eq_add_neg]
    exact grade_additivity_sum hB (valuation_mul_mem hB (he _) (hcol _))
        (height_bound_neg hB (valuation_mul_mem hB (he _) (hcol _)))
  · exact height_le_mono hB (hcol l) (by omega)

theorem column_and_entry_height_bound (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r) (hL : κ.bounded_error_term W) :
    (∀ i, main_estimates_and_descent ((s + r) * (W + 2 + (s + r))) (κ.reduction_leading_minor (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, main_estimates_and_descent ((s + r) * (W + 2 + (s + r)))
        (next_lead_determinant (κ.triple_from_pair (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => matrix_lead_height_bound hB _ (entry_height_bound_W_plus_2 hB κ hL) _ i,
    fun i _ => matrix_lead_height_bound hB _ (entry_height_bound_W_plus_2 hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem determinant_height_bound_s_prime (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r) :
    main_estimates_and_descent (s' * (1 + s')) (κ.pair_def (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mv_polynomial_generators (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        height_variable_polynomial_height_bounds_3 hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem matrix_leading_coefficient_identity (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    main_estimates_and_descent ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').A l')
        ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine matrix_lead_height_bound hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact height_variable_polynomial_height_bounds_3 hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact height_variable_polynomial_height_bounds_3 hB _

theorem sequence_selector_def [Fintype σ] (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.bounded_error_term W) :
    let z := mv_polynomial_generators (σ ⊕ Fin r) s s' r'
    let b := aux_bound_nwdl (s + r) W D l'
    (∀ i, main_estimates_and_descent b (κ.reduction_leading_minor z i)) ∧ main_estimates_and_descent b (κ.pair_def z) ∧
      (∀ i, main_estimates_and_descent b (κ.indicator_map z i).1 ∧ main_estimates_and_descent b (κ.indicator_map z i).2.1) ∧
      main_estimates_and_descent b (κ.power_param z D W l').1 ∧ main_estimates_and_descent b (κ.power_param z D W l').2.1 := by
  intro z b
  set N := s + r with card_def_2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h_third_component_3 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have finrank_eq_2 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have cl_plus_aj_bound : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) cl_plus_aj_bound
  obtain ⟨h_height_bound_13, exists_orthogonal_nilpotent_element⟩ := column_and_entry_height_bound (r' := r') hB κ hL
  have house_one_le_one_house_function_and_theta_polynomials : main_estimates_and_descent b (1 : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) := degree_one_is_any hB b
  have hx : ∀ l, main_estimates_and_descent b (z.x l) := fun l => height_le_mono hB (height_variable_polynomial_height_bounds_3 hB _) h1
  refine ⟨fun i => height_le_mono hB (h_height_bound_13 i) hP, height_le_mono hB (determinant_height_bound_s_prime hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials⟩
    · exact ⟨hx l, house_one_le_one_house_function_and_theta_polynomials⟩
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, hx l⟩
    · exact ⟨of_zero_x hB b, house_one_le_one_house_function_and_theta_polynomials⟩
    · refine ⟨?_, height_le_mono hB (h_height_bound_13 _) hP⟩
      dsimp only [filtration_data_structure_submodule_filtration_floor_decomposition.indicator_map]
      split_ifs
      · exact height_le_mono hB (exists_orthogonal_nilpotent_element _ _) hP
      · exact of_zero_x hB b
    · refine ⟨height_le_mono hB (valuation_mul_mem hB (g := W) ?_ (matrix_leading_coefficient_identity hB κ a l)) h_third_component_3,
        height_le_mono hB (determinant_height_bound_s_prime hB κ) hbase⟩
      split_ifs
      · exact integer_height_bound_height_bound_arithmetic_3 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact degree_one_is_any hB W
    · refine ⟨?_, height_le_mono hB (h_height_bound_13 _) hP⟩
      dsimp only [filtration_data_structure_submodule_filtration_floor_decomposition.indicator_map]
      split_ifs
      · exact of_zero_x hB b
      · exact height_le_mono hB (exists_orthogonal_nilpotent_element _ _) hP
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials⟩
    · refine ⟨height_le_mono hB (h_height_bound_13 _) hP,
          height_le_mono hB (valuation_mul_mem hB (g := N) ?_ (h_height_bound_13 _)) finrank_eq_2⟩
      split_ifs
      · have h := integer_height_bound_height_bound_arithmetic_3 hB (ι := extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact degree_one_is_any hB N
  · have H_product_rule := ((hB (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => height_variable_polynomial_height_bounds_3 hB _).2
    rw [Finset.card_univ, hN] at H_product_rule
    exact height_le_mono hB (valuation_mul_mem hB (height_bound_pow hB H_product_rule D)
        (height_bound_pow hB (h_height_bound_13 _) l')) cl_plus_aj_bound
  · exact height_le_mono hB (height_bound_pow hB (h_height_bound_13 _) l') hden

end polynomial_height_bound

theorem construction_output_height_bound_height_bound_main_4_3 : polynomial_height_bound := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact polynomial_height_bound.sequence_selector_def hB κ D l' (by omega) hN hL

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Matrix
open Fintype (card)

namespace cramer_rule_determinant

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem det_aeval_commute (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem update_col_preserves_valuation {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, main_estimates_and_descent g (M i k)) (hb : ∀ i, main_estimates_and_descent g (b i)) (i k : ι) :
    main_estimates_and_descent g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem gheight_matrix_det (hL : polynomial_l1_norm_height) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, main_estimates_and_descent g (M i k)) :
    main_estimates_and_descent ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem det_ne_zero_of_injective (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, boolean_component_weight, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact boolean_component_weight (hA v hAv)

theorem cramer_rule_det (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end cramer_rule_determinant

open cramer_rule_determinant in
theorem solve_linear_system_bounded_main : cramer_rule_determinant := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, gheight_matrix_det hL _ (update_col_preserves_valuation M b j hM hb),
      gheight_matrix_det hL M hM, ?_, ?_⟩
  · rw [det_aeval_commute]
    exact det_ne_zero_of_injective A hA
  · rw [det_aeval_commute, det_aeval_commute, Matrix.map_updateCol]
    exact cramer_rule_det A _ y hA (by rw [hmul]; ext i; exact hy i) j

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end
