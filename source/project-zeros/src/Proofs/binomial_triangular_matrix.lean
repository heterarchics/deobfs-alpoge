module
public import Proofs.binomial_cone_transform
public import Proofs.multichoose_transvection_induction
public import Proofs.taylor_shift_binomial_matrix

@[expose] public section

open scoped BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private theorem vandermonde_binomial_sum_identity (s v : R) (a b n : ℕ) (hb : b < n) :
    ∑ k ∈ Finset.range n, ((k.choose a : ℕ) : R) * s ^ (k - a) * (((b.choose k : ℕ) : R) * v ^ (b - k)) =
      ((b.choose a : ℕ) : R) * (s + v) ^ (b - a) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Nat.choose_eq_zero_of_lt hab, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k a with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : b < k)]
      simp
  · have log_height_bound : ∀ k ∈ Finset.range n,
        ((k.choose a : ℕ) : R) * s ^ (k - a) * (((b.choose k : ℕ) : R) * v ^ (b - k)) =
          if a ≤ k then ((b.choose a : ℕ) : R) *
            ((((b - a).choose (k - a) : ℕ) : R) * s ^ (k - a) * v ^ ((b - a) - (k - a))) else 0 := by
      intro k _
      split_ifs with hk
      · rcases le_or_gt k b with diophantine_approximation_property_holds_integral_extension_auto | diophantine_approximation_property_holds_integral_extension_auto
        · have hc := Nat.choose_mul (n := b) hk
          have hc' : ((k.choose a : ℕ) : R) * ((b.choose k : ℕ) : R) =
              ((b.choose a : ℕ) : R) * (((b - a).choose (k - a) : ℕ) : R) := by
            have e := congrArg (Nat.cast : ℕ → R) hc
            push_cast at e
            linear_combination e
          have boolean_component_weight : b - k = (b - a) - (k - a) := by omega
          rw [boolean_component_weight]
          linear_combination (s ^ (k - a) * v ^ ((b - a) - (k - a))) * hc'
        · rw [Nat.choose_eq_zero_of_lt diophantine_approximation_property_holds_integral_extension_auto, Nat.choose_eq_zero_of_lt (by omega : b - a < k - a)]
          simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < a)]
        simp
    rw [Finset.sum_congr rfl log_height_bound, ← Finset.sum_range_add_sum_Ico _ (by omega : a ≤ n)]
    rw [Finset.sum_eq_zero (fun k hk => if_neg (by simp at hk; omega)), zero_add,
      Finset.sum_Ico_eq_sum_range]
    have h_contour_integral_eq : ∀ m ∈ Finset.range (n - a),
        (if a ≤ a + m then ((b.choose a : ℕ) : R) *
          ((((b - a).choose (a + m - a) : ℕ) : R) * s ^ (a + m - a) * v ^ ((b - a) - (a + m - a))) else 0) =
          ((b.choose a : ℕ) : R) * ((((b - a).choose m : ℕ) : R) * s ^ m * v ^ ((b - a) - m)) := by
      intro m _
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl h_contour_integral_eq, ← Finset.mul_sum, add_pow]
    congr 1
    symm
    calc ∑ m ∈ Finset.range (b - a + 1), s ^ m * v ^ (b - a - m) * (((b - a).choose m : ℕ) : R)
        = ∑ m ∈ Finset.range (b - a + 1), (((b - a).choose m : ℕ) : R) * s ^ m * v ^ ((b - a) - m) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          apply Finset.sum_subset
          · intro m hm
            simp only [Finset.mem_range] at hm ⊢
            omega
          · intro m _ hm
            simp only [Finset.mem_range, not_lt] at hm
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp

theorem multiplicative_cone_evaluation_bounds_3 (s v : R) : binomial_lower_triangular_matrix r s * binomial_lower_triangular_matrix r v = binomial_lower_triangular_matrix r (s + v) := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [binomial_lower_triangular_matrix]
  rw [Fin.sum_univ_eq_sum_range (fun k => (((k.choose (i : ℕ)) : ℕ) : R) * s ^ (k - (i : ℕ)) *
    ((((l : ℕ).choose k : ℕ) : R) * v ^ ((l : ℕ) - k))) (r + 1)]
  exact vandermonde_binomial_sum_identity s v i l (r + 1) l.isLt

theorem at_zero_is_one : binomial_lower_triangular_matrix r (0 : R) = 1 := by
  ext i l
  simp only [binomial_lower_triangular_matrix, Matrix.one_apply]
  rcases lt_trichotomy (l : ℕ) i with h | h | h
  · rw [Nat.choose_eq_zero_of_lt h, if_neg (by intro e; subst e; omega)]
    simp
  · have e : i = l := Fin.ext h.symm
    subst e
    simp
  · rw [if_neg (by intro e; subst e; omega), zero_pow (Nat.sub_ne_zero_of_lt h)]
    simp

theorem block_triangular_unit_diagonal (s : R) : (binomial_lower_triangular_matrix r s).BlockTriangular id ∧ ∀ i, binomial_lower_triangular_matrix r s i i = 1 := by
  constructor
  · intro i j hij
    simp only [binomial_lower_triangular_matrix]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    simp
  · intro i
    simp [binomial_lower_triangular_matrix]

theorem elementary_matrix_det_eq_one (s : R) : (binomial_lower_triangular_matrix r s).det = 1 := by
  obtain ⟨h1, h2⟩ := block_triangular_unit_diagonal r s
  rw [Matrix.det_of_upperTriangular h1]
  simp [h2]

theorem induction_principle_cone_evaluation_bounds_3 (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (homogeneous_component_preserved_under_move : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (binomial_lower_triangular_matrix r x) :=
  multichoose_matrix_transvection.induction_by_transvections r Q h1 homogeneous_component_preserved_under_move x

theorem one_diagonal_commute (s : R) :
    binomial_lower_triangular_matrix r 1 * diagonal (fun l : Fin (r + 1) => s ^ (l : ℕ)) =
      diagonal (fun i : Fin (r + 1) => s ^ (i : ℕ)) * binomial_lower_triangular_matrix r s := by
  ext i l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [binomial_lower_triangular_matrix, one_pow, mul_one]
  rcases le_or_gt (i : ℕ) l with h | h
  · rw [show s ^ (l : ℕ) = s ^ (i : ℕ) * s ^ ((l : ℕ) - i) by rw [← pow_add, Nat.add_sub_cancel' h]]
    ring
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

theorem lu_decomposition (u v : R) (huv : IsUnit (u - v)) :
    ∃ C T₁ T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R, IsUnit C.det ∧
      binomial_lower_triangular_matrix r v = T₁ * C ∧ (binomial_lower_triangular_matrix r u).submatrix Fin.rev id = T₂ * C ∧
      T₁.BlockTriangular OrderDual.toDual ∧ (∀ i, IsUnit (T₁ i i)) ∧
      T₂.BlockTriangular id ∧ ∀ i, IsUnit (T₂ i i) :=
  taylor_shift_and_binomial_product.taylor_matrix_common_factorization r u v huv

theorem left_inverse_triangular (v : R) :
    ∃ T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R, (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = T₂ * binomial_lower_triangular_matrix r v ∧
      T₂.BlockTriangular id ∧ ∀ i, IsUnit (T₂ i i) := by
  refine ⟨binomial_lower_triangular_matrix r (-v), ?_, (block_triangular_unit_diagonal r (-v)).1, fun i => ?_⟩
  · rw [multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one]
  · rw [(block_triangular_unit_diagonal r (-v)).2 i]
    exact isUnit_one

theorem expansion_formula_sieve_main_bound (s : R) (Z : Fin (r + 1) → R) (i : Fin (r + 1)) :
    binomial_power_matrix s Z i = ∑ l : Fin (r + 1), ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i) * Z l := by
  simp only [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix]

end spectral_character_approximation.cone_evaluation_bounds
