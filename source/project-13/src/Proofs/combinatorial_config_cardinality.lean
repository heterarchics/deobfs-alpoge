import Proofs.witt_vector_filtration_12
import Proofs.witt_vector_filtration_6
import Proofs.height_product_formula
import Proofs.chamber_height_bounds

namespace bounded_height_framework.witt_vector_valuation_filtration.state_type_cardinality
open Fintype (card)

abbrev combinatorial_config_type (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def combinatorial_config_type.place_valuation_count {s r W : ℕ} (c : combinatorial_config_type s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def combinatorial_config_type.kind {s r W : ℕ} (c : combinatorial_config_type s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.place_valuation_count c.2.2.2.1 = 0 then 2 else c.1

def combinatorial_config_type.extract_sum_type_data {s r W : ℕ} (c : combinatorial_config_type s r W) : monomial_kind (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.place_valuation_count, c.2.2.2.1⟩

theorem combinatorial_config_type.extracted_data_satisfies_predicate {s r W : ℕ} (c : combinatorial_config_type s r W) : c.extract_sum_type_data.bounded_error_term W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [extract_sum_type_data, place_valuation_count]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [extract_sum_type_data, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [place_valuation_count, h]
  · simp only [extract_sum_type_data, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem config_cardinality_formula (s r W : ℕ) :
    card (combinatorial_config_type s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [combinatorial_config_type, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem linear_bound_by_exponential_state_type_cardinality (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem config_cardinality_upper_bound {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (combinatorial_config_type s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [config_cardinality_formula]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have dg_deg_bot_eq : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have reduction_coordinate_height_dichotomy : 6 * K ≤ A ^ (2 * K - 2) :=
      (linear_bound_by_exponential_state_type_cardinality K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase dg_deg_bot_eq)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ reduction_coordinate_height_dichotomy
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end bounded_height_framework.witt_vector_valuation_filtration.state_type_cardinality

namespace bounded_height_framework.witt_vector_valuation_filtration
open Fintype (card)

namespace covering_family_exists

private def equiv_from_composition {s r W : ℕ} (c : state_type_cardinality.combinatorial_config_type s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem equiv_family_existence {s r W : ℕ} (κ : monomial_kind (Fin s ⊕ Fin r)) (hκ : κ.bounded_error_term W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : state_type_cardinality.combinatorial_config_type s r W, c.extract_sum_type_data = κ ∧ equiv_from_composition c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have exp_nilpotent_intertiner : state_type_cardinality.combinatorial_config_type.place_valuation_count
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : state_type_cardinality.combinatorial_config_type s r W) = κ.e := by
      funext l
      simp only [state_type_cardinality.combinatorial_config_type.place_valuation_count]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [state_type_cardinality.combinatorial_config_type.extract_sum_type_data, state_type_cardinality.combinatorial_config_type.kind, exp_nilpotent_intertiner]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [equiv_from_composition]

end covering_family_exists

theorem equiv_family_construction : covering_family_exists := by
  intro s r K W hs hK hW
  refine ⟨state_type_cardinality.combinatorial_config_type s r W, inferInstance, state_type_cardinality.combinatorial_config_type.extract_sum_type_data,
    covering_family_exists.equiv_from_composition, state_type_cardinality.config_cardinality_upper_bound hs hK hW,
    state_type_cardinality.combinatorial_config_type.extracted_data_satisfies_predicate, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := covering_family_exists.equiv_family_existence κ hκ τ
  exact ⟨c, hc, hτ⟩

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main NumberField Module
open diophantine_approximation_height_bounds (ht)

private theorem field_quantity_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ height_offset F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold height_offset
  positivity

private theorem vector_height_nonneg {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ conductor_sum c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold conductor_sum
  linarith

private theorem lower_bound_cubic_witt_vector_valuation_filtration_3 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = tower_growth_function_number_field_approximation_and_witt_vectors 0 b := by simp only [tower_growth_function_number_field_approximation_and_witt_vectors]; ring

private theorem upper_bound_by_witt_vector_valuation_filtration_3 (hF : good_function_property_number_field_approximation_and_witt_vectors) (b : ℕ) : tower_growth_function_number_field_approximation_and_witt_vectors 0 b ≤ step_three 0 2 b := by
  have h := ((hF 0).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem lower_bound_K_W_g (hF : good_function_property_number_field_approximation_and_witt_vectors) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ step_three 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 g := lower_bound_cubic_witt_vector_valuation_filtration_3 g
    _ ≤ step_three 0 2 g := upper_bound_by_witt_vector_valuation_filtration_3 hF g

theorem main_result_growth_to_height : impl_hypothesis_to_witt_vector_valuation_filtration_3_3 := by
  intro hF F _ _ K W g γ _ c J hK hW left_kernel_of_one_minus_eps
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (step_three 0 2 g : ℝ) := by
    exact_mod_cast lower_bound_K_W_g hF hK hW
  have he := field_quantity_nonneg F
  have hh := vector_height_nonneg c
  have hL : (0 : ℝ) ≤ (step_three 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * height_offset F
      ≤ (step_three 0 2 g : ℝ) * height_offset F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (step_three 0 2 g : ℝ) * (conductor_sum c + height_offset F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := left_kernel_of_one_minus_eps

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem matrix_nonvanishing_main_result : matrix_nonvanishing_property :=
  fun _ _ _ _ _ _ _ hs hX hx hV => product_formula_x.valuation_transfer_main.matrix_identity_column_nonvanishing hs hx hV hX

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace subst_eval_pderiv_lemmas

theorem eval_subst_eq_mvpoly_eval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = eval_split_vars_hom c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, eval_split_vars_hom]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [eval_split_vars_hom]

theorem pderiv_subst_commute_jacobian_degree_bounds {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end subst_eval_pderiv_lemmas

open subst_eval_pderiv_lemmas in
theorem vanishing_condition_holds : subst_eval_pderiv_lemmas := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_6, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [kernel_eval_map, Option.elim]
    rw [eval_subst_eq_mvpoly_eval]
    exact h_extra_6.zero i
  · simp only [kernel_eval_map, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [scaled_matrix_by_vector]
      field_simp [h_extra_6.ne_zero l]
    simp_rw [hcol, pderiv_subst_commute_jacobian_degree_bounds, eval_subst_eq_mvpoly_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := h_extra_6.tangent b i
    calc ∑ l, eval_split_vars_hom c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, eval_split_vars_hom c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

private theorem tower_power_monotone {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem tower_monotone_in_L (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    iterated_growth_bound_witt_vector_valuation_filtration_3 d n L ≤ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L' := by
  unfold iterated_growth_bound_witt_vector_valuation_filtration_3 explicit_constant_formula_witt_vector_valuation_filtration_3
  exact Nat.mul_le_mul_left _ (by omega)

private theorem iterated_growth_lower_bound_witt_vector_valuation_filtration_3 (d n L : ℕ) : L < iterated_growth_bound_witt_vector_valuation_filtration_3 d n L := by
  unfold iterated_growth_bound_witt_vector_valuation_filtration_3 explicit_constant_formula_witt_vector_valuation_filtration_3
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem tower_power_upper_bound_witt_vector_valuation_filtration_3 (matrix_reduction_2 : tower_growth_bound_witt_vector_valuation_filtration_3) (d L : ℕ) :
    (tower_level_definition d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (matrix_reduction_2 d L)

private theorem opaque_sequence_tower_bound (h_transfer_2 : tower_monotone_witt_vector_valuation_filtration_3) (matrix_reduction_2 : tower_growth_bound_witt_vector_valuation_filtration_3) (n d L : ℕ) :
    main_product d n 0 L ≤ 2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d) := by
  have h : main_product d n 0 L ≤ tower_level_definition d L := by
    rw [main_product]
    exact h_transfer_2 d _ _ (tower_power_monotone (Nat.le_add_right L (8 * (d + 3))))
  calc main_product d n 0 L ≤ tower_level_definition d L + 2 := by omega
    _ ≤ (tower_level_definition d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := matrix_reduction_2 d L

private theorem product_triple_tower_bound {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_intro_4 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem main_result_chain_implies_product_upper_bound : chain_implies_product_upper_bound := by
  intro h_transfer_2 matrix_reduction_2 d n s
  induction s with
  | zero =>
    intro L
    have h := iterated_growth_lower_bound_witt_vector_valuation_filtration_3 d n (L + (0 + 1) * step_increment_witt_vector_valuation_filtration_3 d)
    exact (opaque_sequence_tower_bound h_transfer_2 matrix_reduction_2 n d L).trans (tower_power_monotone (by omega))
  | succ s ih =>
    intro L
    have h_intro_var_3 : L + step_increment_witt_vector_valuation_filtration_3 d + (s + 1) * step_increment_witt_vector_valuation_filtration_3 d = L + (s + 1 + 1) * step_increment_witt_vector_valuation_filtration_3 d := by
      ring
    have ih_applied := ih (L + step_increment_witt_vector_valuation_filtration_3 d)
    rw [h_intro_var_3] at ih_applied
    have h_step_bound : L + step_increment_witt_vector_valuation_filtration_3 d ≤ L + (s + 1 + 1) * step_increment_witt_vector_valuation_filtration_3 d := by nlinarith
    have h_growth_lower_bound := iterated_growth_lower_bound_witt_vector_valuation_filtration_3 d n (L + (s + 1 + 1) * step_increment_witt_vector_valuation_filtration_3 d)
    rw [main_product]
    exact product_triple_tower_bound (tower_power_monotone (tower_monotone_in_L d n (by omega)))
      ((tower_power_upper_bound_witt_vector_valuation_filtration_3 matrix_reduction_2 d L).trans (tower_power_monotone (by omega))) ih_applied

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration

private theorem two_pow_le_factorial (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem power_bound_128 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem linear_bound_by_quadratic_witt_vector_valuation_filtration_3 (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem combined_product_bound (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem factorial_power_growth_bound : factorial_power_bound_proposition := by
  intro d n hd
  unfold iterated_growth_bound_witt_vector_valuation_filtration_3 explicit_constant_formula_witt_vector_valuation_filtration_3 bounded_height_framework.One.degree_factorial_bound step_increment_witt_vector_valuation_filtration_3
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have h_poly_expr : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((two_pow_le_factorial d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (linear_bound_by_quadratic_witt_vector_valuation_filtration_3 d n).trans (by gcongr)
  exact combined_product_bound d n _ _ _ _ hf h_poly_expr (power_bound_128 _ (by omega)) hB hC

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding

namespace lattice_monotone

theorem height_le_mono {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end lattice_monotone

theorem lattice_index_monotonicity : lattice_monotone := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => lattice_monotone.height_le_mono hg (h.2.1 i),
    fun i => lattice_monotone.height_le_mono hg (h.2.2 i)⟩

end bounded_height_framework.witt_vector_valuation_filtration
