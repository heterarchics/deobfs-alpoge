import Mathlib

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {n : ℕ} {R : Type} [CommRing R] {a b : Fin n}

def basis_product (g : Matrix (Fin n) (Fin n) R) (S T : Finset (Fin n)) : R :=
  if h : #T = #S then (g.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin h)).det else 0
def weight_split_data (a b : Fin n) : Prop := a.1 + 1 = b ∨ b.1 + 1 = a
theorem map_castSucc {R' : Type} [CommRing R'] (φ : R →+* R') (g : Matrix (Fin n) (Fin n) R) (S T : Finset (Fin n)) :
    φ (basis_product g S T) = basis_product (g.map φ) S T := by
  unfold basis_product
  split_ifs
  exacts [φ.map_det _, map_zero _]
theorem unit_has_degree_zero (S T : Finset (Fin n)) : basis_product (1 : Matrix (Fin n) (Fin n) R) S T = if S = T then 1 else 0 := by
  unfold basis_product
  split_ifs with h e e
  · subst e
    rw [submatrix_one _ (S.orderEmbOfFin rfl).injective, det_one]
  · obtain ⟨x, u, v⟩ := not_subset.1 fun l : S ⊆ T => e (eq_of_subset_of_card_le l h.le)
    obtain ⟨i, rfl⟩ := (range_orderEmbOfFin S rfl).ge u
    exact det_eq_zero_of_row_eq_zero i fun j => one_apply_ne (ne_of_mem_of_not_mem (orderEmbOfFin_mem T h j) v).symm
  exacts [absurd (e ▸ rfl) h, rfl]
theorem submatrix_det_transvection_update (ad_orthogonality : weight_split_data a b) (g : Matrix (Fin n) (Fin n) R) (t : R) (S T : Finset (Fin n)) : basis_product (g * transvection a b t) S T =
    basis_product g S T + t * if b ∈ T ∧ a ∉ T then basis_product g S (insert a (T.erase b)) else 0 := by
  have c : b ∈ T ∧ a ∉ T → #(insert a (T.erase b)) = #T := fun h => by
    rw [card_insert_of_notMem fun m => h.2 (mem_of_mem_erase m), card_erase_add_one h.1]
  by_cases h : #T = #S
  swap
  · simp +contextual [basis_product, h, c]
  have m := orderEmbOfFin_mem T h
  have sj := fun x (u : x ∈ T) => (range_orderEmbOfFin T h).ge u
  have monomial_to_poly := (T.orderEmbOfFin h).strictMono
  rw [basis_product, basis_product, dif_pos h, dif_pos h]
  generalize T.orderEmbOfFin h = f at m sj monomial_to_poly
  by_cases u : b ∈ T
  swap
  · rw [if_neg fun k => u k.1, mul_zero, add_zero]
    exact congrArg det (Matrix.ext fun i j => mul_transvection_apply_of_ne _ _ _ _ (ne_of_mem_of_not_mem (m j) u) _ _)
  obtain ⟨j, rfl⟩ := sj b u
  rw [show (g * transvection a (f j) t).submatrix (S.orderEmbOfFin rfl) f = (g.submatrix (S.orderEmbOfFin rfl) f).updateCol j
    ((fun i => g.submatrix (S.orderEmbOfFin rfl) f i j) + t • fun i => g (S.orderEmbOfFin rfl i) a) from Matrix.ext fun i k => by
      by_cases e : k = j <;> simp [e], det_updateCol_add, det_updateCol_smul, updateCol_eq_self]
  congr 2
  split_ifs with v
  · rw [basis_product, dif_pos ((c v).trans h), ← orderEmbOfFin_unique ((c v).trans h) (f := Function.update f j a) (fun k => by
      by_cases e : k = j <;> simp [e, m]) fun k l e => by
        have := And.intro (ne_of_mem_of_not_mem (m k) v.2) (ne_of_mem_of_not_mem (m l) v.2)
        have := monomial_to_poly e
        simp only [Function.update_apply, weight_split_data] at ad_orthogonality ⊢
        grind]
    exact congrArg det (Matrix.ext fun i k => by by_cases e : k = j <;> simp [e])
  · obtain ⟨k, rfl⟩ := sj a (by_contra fun z => v ⟨u, z⟩)
    exact det_updateCol_eq_zero (by rintro rfl; simp [weight_split_data] at ad_orthogonality)

theorem special_linear_group_generated_by_transvections {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Prop} (h1 : P 1)
    (h : ∀ a b t g, weight_split_data a b → P g → P (g * transvection a b t)) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : g.det = 1) : P g := by
  let 𝒮 : Submonoid (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
    ⟨⟨{k | ∀ g, P g → P (g * k)}, fun a b g p => mul_assoc g _ _ ▸ b _ (a g p)⟩, fun g p => by rwa [mul_one]⟩
  have t : ∀ a b, a ≠ b → ∀ t, transvection a b t ∈ 𝒮 := fun a b => by
    induction e : (a.1 - b : ℤ).natAbs using Nat.strong_induction_on generalizing a b with | _ k ih => ?_
    intro ne t
    by_cases j : weight_split_data a b
    · exact fun g => h a b t g j
    obtain ⟨c, c1, c2, abs_le_one_cases, main_result_step_three⟩ : ∃ c : Fin (n + 1), a ≠ c ∧ c ≠ b ∧ (a.1 - c : ℤ).natAbs < k ∧ (c.1 - b : ℤ).natAbs < k :=
      ⟨⟨min a.1 b.1 + 1, by simp only [weight_split_data] at j; omega⟩, by simp only [weight_split_data, Ne, Fin.ext_iff] at j ne ⊢; omega⟩
    convert mul_mem (mul_mem (ih _ abs_le_one_cases a c rfl c1 t) (ih _ main_result_step_three c b rfl c2 1)) (mul_mem (ih _ abs_le_one_cases a c rfl c1 (-t)) (ih _ main_result_step_three c b rfl c2 (-1)))
    simp [transvection, mul_add, add_mul, c1.symm, c2.symm, ne.symm, ← single_neg]
    abel
  refine one_mul g ▸ diagonal_transvection_induction (· ∈ 𝒮) g (fun D e => ?_) (fun u => t _ _ u.hij _) (fun _ _ => mul_mem) 1 h1
  rw [d, det_diagonal] at e
  rw [show D = ∏ k, (Pi.mulSingle k (D k) * Pi.mulSingle 0 (D k)⁻¹ : Fin (n + 1) → ℂ) by
    rw [prod_mul_distrib, univ_prod_mulSingle]
    exact funext fun k => by by_cases q : k = 0 <;> simp [q, e]]
  refine prod_mem (S := 𝒮.comap (diagonalRingHom _ ℂ)) fun k _ => ?_
  have z := prod_ne_zero_iff.1 (e.trans_ne one_ne_zero) k (mem_univ k)
  by_cases q : k = 0
  · rw [q, ← Pi.mulSingle_mul, mul_inv_cancel₀ (q ▸ z), Pi.mulSingle_one]
    exact one_mem _
  have q' := Ne.symm q
  convert mul_mem (mul_mem (t _ _ q (D k)) (t _ _ q' (-(D k)⁻¹))) (mul_mem (t _ _ q (D k - 1)) (mul_mem (t _ _ q' 1) (t _ _ q (-1))))
  refine iff_of_eq (congrArg (· ∈ 𝒮) (Matrix.ext fun i j => ?_))
  simp only [transvection, mul_add, add_mul, mul_one, one_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ q,
    single_mul_single_of_ne _ _ _ _ q', mul_zero, add_zero, Matrix.add_apply]
  simp only [diagonalRingHom_apply, diagonal_apply, Pi.mul_apply, Pi.mulSingle_apply, single_apply, one_apply, Matrix.zero_apply]
  by_cases a : k = i <;> by_cases b : 0 = i <;> by_cases c : k = j <;> by_cases e : 0 = j <;>
    simp only [eq_comm (a := i), a, b, c, e, if_true, if_false, and_self, and_false, false_and] <;> grind

end almost_complex_lattice_automorphic.matrix_factorization_inductive
