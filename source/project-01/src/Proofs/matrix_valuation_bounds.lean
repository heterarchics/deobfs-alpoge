import Proofs.valuation_ball_index

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace integral_matrix_smith_normal_form

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem matrix_val_bound_mul {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem matrix_val_bound_mul_closed {U V : Matrix (Fin n) (Fin n) F} (hU : is_integral_matrix w U)
    (hV : is_integral_matrix w V) : is_integral_matrix w (U * V) :=
  ⟨matrix_val_bound_mul w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem permutation_matrix_val_bound (σ : Equiv.Perm (Fin n)) :
    is_integral_matrix w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def lower_unitriangular_matrix (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def upper_unitriangular_matrix (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem lower_unitriangular_weight_bound (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    is_integral_matrix w (lower_unitriangular_matrix c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [lower_unitriangular_matrix, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [lower_unitriangular_matrix]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [lower_unitriangular_matrix, hij'.ne, hj]

theorem upper_unitriangular_weight_bound (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    is_integral_matrix w (upper_unitriangular_matrix c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [upper_unitriangular_matrix, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [upper_unitriangular_matrix]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [upper_unitriangular_matrix, hij'.ne', hi]

theorem identity_weight_bound : is_integral_matrix w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem division_weight_bound {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem gaussian_elimination_step (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    lower_unitriangular_matrix (fun i => -(C i 0 / C 0 0)) * C * upper_unitriangular_matrix (fun k => -(C 0 k / C 0 0)) =
      block_diagonal_extend (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, lower_unitriangular_matrix, upper_unitriangular_matrix, block_diagonal_extend,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end integral_matrix_smith_normal_form

open integral_matrix_smith_normal_form in
theorem integral_matrix_smith_normal_form_exists : integral_matrix_smith_normal_form := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, identity_weight_bound w, identity_weight_bound w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [block_diagonal_extend, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_c_def_3
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_c_def_3, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have valuation_compat_3 : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have weight_bound_3 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, valuation_compat_3]; exact hmax (σ i, τ k)
  have integral_elements : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := valuation_compat_3 ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (weight_bound_3 i k) (apply_nonneg w _)
  refine ⟨lower_unitriangular_matrix (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * upper_unitriangular_matrix (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    matrix_val_bound_mul_closed w (lower_unitriangular_weight_bound w _ fun i => hquot i 0) (permutation_matrix_val_bound w σ),
    matrix_val_bound_mul_closed w (permutation_matrix_val_bound w τ) (upper_unitriangular_weight_bound w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← gaussian_elimination_step C hp, h_c_def_3]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (integral_elements _ _) ?_)
    rw [map_neg_eq_map]
    exact division_weight_bound w (integral_elements _ _) (weight_bound_3 _ _)

end bounded_height_framework_2.witt_vector_valuation_filtration
