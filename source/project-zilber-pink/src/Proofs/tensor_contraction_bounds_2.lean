module

public import Proofs.encoding_span_realization
public import Proofs.weierstrass_curve_embedding
import Proofs.tensor_contraction_bounds

@[expose] public section

open Finset Filter

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

theorem four_fold_sum_factorization {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have key : ∀ {n : ℕ} (B : Fin (n + 1) → Type) [∀ i, Fintype (B i)] (g : (∀ i, B i) → M),
      ∑ y, g y = ∑ a, ∑ y : ∀ i : Fin n, B i.succ, g (Fin.cons a y) := fun B _ g => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type]; rfl
  simp only [key, Fintype.sum_unique]
  rfl

variable {u : ℕ}

def tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 (t : tensor_table_structure u) (z : augmented_label → Fin (2 ^ u)) : ℤ :=
  ∑ y_sum_var_2, ∑ i₂₃, ∑ w_sum_idx, ∑ idx_sum_four, (t.table 0 (z (weierstrass_curve_four_element_enumeration 0)) y_sum_var_2 w_sum_idx : ℤ) *
    (t.table 1 (z (weierstrass_curve_four_element_enumeration 1)) y_sum_var_2 idx_sum_four : ℤ) *
    (t.table 2 (z (weierstrass_curve_four_element_enumeration 2)) i₂₃ idx_sum_four : ℤ) * (t.table 3 (z (weierstrass_curve_four_element_enumeration 3)) i₂₃ w_sum_idx : ℤ)

theorem tensor_contraction_equals_scaled_sum (t : tensor_table_structure u) (z : augmented_label → Fin (2 ^ u)) :
    t.tensor_table_evaluate (fun v => z (weierstrass_curve_four_element_enumeration v)) = tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 t z / 2 ^ t.h := by
  simp [tensor_table_structure.tensor_table_evaluate, tensor_contraction_sum_weierstrass_curve_lattice_embedding_3]

theorem tensor_contraction_bound_weierstrass_curve_lattice_embedding_3 (t : tensor_table_structure u) (z : augmented_label → Fin (2 ^ u)) :
    |(tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have h := approximation_lower_bounds.tensor_sign_decomposition.sign_type_sum_bounded t.table fun v => z (weierstrass_curve_four_element_enumeration v)
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' t.hp] at h
  change |tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 t z| ≤ _ at h
  calc |(tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 t z : ℝ)| ≤ ((2 : ℝ) ^ u) ^ 2 := by exact_mod_cast h
    _ = 2 ^ (2 * u) := by ring

theorem tensor_contraction_rational_surjectivity (t : tensor_table_structure u) : integer_factorizable (fun z => (tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 t z : ℚ))
    (edge_indicator four_element_lookup fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine integer_factorizable.local_integer_realization weierstrass_curve_four_element_enumeration
    ![fun x y => t.table 0 x (y 0) (y 2), fun x y => t.table 1 x (y 0) (y 3),
      fun x y => t.table 2 x (y 1) (y 3), fun x y => t.table 3 x (y 1) (y 2)] ?_ fun z => ?_
  · intro f x y y' h
    fin_cases f
    · simp [h 0 false (by decide), h 2 false (by decide)]
    · simp [h 0 true (by decide), h 3 false (by decide)]
    · simp [h 1 false (by decide), h 3 true (by decide)]
    · simp [h 1 true (by decide), h 2 true (by decide)]
  · simp only [tensor_contraction_sum_weierstrass_curve_lattice_embedding_3, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul]
    exact (four_fold_sum_factorization (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) fun a b c d =>
      ((t.table 0 (z (weierstrass_curve_four_element_enumeration 0)) a c : ℤ) : ℚ) * ((t.table 1 (z (weierstrass_curve_four_element_enumeration 1)) a d : ℤ) : ℚ) *
        ((t.table 2 (z (weierstrass_curve_four_element_enumeration 2)) b d : ℤ) : ℚ) * ((t.table 3 (z (weierstrass_curve_four_element_enumeration 3)) b c : ℤ) : ℚ)).symm

theorem index_reindexing_identity (z : augmented_label → Fin (2 ^ u)) :
    tensor_balance_indicator _ z = quadruple_equality_indicator u fun v => z (weierstrass_curve_four_element_enumeration v) := by
  unfold tensor_balance_indicator quadruple_equality_indicator
  push_cast
  exact if_congr (by simp [Fin.forall_fin_two, weierstrass_curve_four_element_enumeration, eq_comm]) rfl rfl

theorem sum_abs_rational_bounded {T : (augmented_label → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b := by
  refine (sum_le_sum fun z _ => h z).trans_eq ?_
  simp [pow_mul']

theorem existence_of_approximating_decomposition {J C₀ : ℕ} (hu : 2 ≤ u) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ u)
    (h : approximable_by_tables u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ) (t : Fin J → tensor_table_structure u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 (t j) z : ℚ)) ∧
        matrix_split_data L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := h
  have h4 : (4 : ℝ) ≤ 2 ^ u := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu]
  have one : ∀ n, (1 : ℝ) / 2 ^ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have tower_one_lower_bound : ∀ c : ℝ, c ≤ 2 ^ u → 2 ^ (4 * u) * (c * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := fun c hc => by
    rw [show (2 : ℝ) ^ (8 * u) = 2 ^ (4 * u) * (2 ^ u * 2 ^ (3 * u)) by ring]; gcongr
  set D : (augmented_label → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (tensor_contraction_sum_weierstrass_curve_lattice_embedding_3 (t j) z : ℚ)
  set Z' := fun z : augmented_label → Fin (2 ^ u) => 2 * (Z fun v => z (weierstrass_curve_four_element_enumeration v) : ℚ)
  have key : ∀ z, |((D z : ℚ) : ℝ)| ≤ 2 * 2 ^ (3 * u) ∧
      |(((tensor_balance_indicator (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    set x := fun v => z (weierstrass_curve_four_element_enumeration v)
    have hs : |∑ j, (t j).tensor_table_evaluate x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum
            fun j _ => by
              rw [tensor_contraction_equals_scaled_sum, abs_div, abs_pow, abs_two]
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
                (tensor_contraction_bound_weierstrass_curve_lattice_embedding_3 _ _)
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp; gcongr
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).tensor_table_evaluate x := by
      simp [D, x, tensor_contraction_equals_scaled_sum, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := le_self_pow₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ quadruple_equality_indicator u x ∧ (quadruple_equality_indicator u x : ℝ) ≤ 1 := by
      unfold quadruple_equality_indicator; split_ifs <;> norm_num
    obtain ⟨a₁, a₂⟩ := abs_le.1 (one_point_weighted_sum_probabilistic_independence_bounds x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    have := one ((C₀ + 5) * u)
    simp only [Pi.sub_apply, Z', index_reindexing_identity, abs_le]
    push_cast [hD]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨![D, tensor_balance_indicator _ - D - Z', Z'], t, rfl, ⟨?_, fun z => ⟨Z _, rfl⟩,
    (sum_abs_rational_bounded fun z => (key z).2.1).trans ?_, one _, one_le_pow₀ (by norm_num),
    (sum_abs_rational_bounded fun z => (key z).1).trans (tower_one_lower_bound 2 (by linarith)),
    (sum_abs_rational_bounded fun z => (key z).2.2).trans (tower_one_lower_bound 4 h4)⟩⟩
  · show D + (tensor_balance_indicator _ - D - Z') + Z' = tensor_balance_indicator _
    abel
  · rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
    have : (0 : ℝ) < 2 ^ (C₀ * u) := by positivity
    field_simp
    nlinarith

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
