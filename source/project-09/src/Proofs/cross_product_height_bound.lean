import Proofs.cross_product_height

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

open NumberField Height MvPolynomial

private def cyclic_shift_matrix : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![2, 0], ![0, 1]]

private lemma det_equals_cross_product {F : Type} [Field F] (z y : Fin 3 → F) (a : Fin 3) :
    (Matrix.of fun s t =>
      (Fin.cons z (fun _ : Fin 1 => y) : Fin 2 → Fin 3 → F) s (cyclic_shift_matrix a t)).det = crossProduct z y a := by
  rw [Matrix.det_fin_two]
  fin_cases a <;> simp [cyclic_shift_matrix, cross_apply]

private lemma prod_cyclic_shift_equals_prod_erase {M : Type} [CommMonoid M] (h : Fin 3 → M) (a : Fin 3) :
    ∏ t, h (cyclic_shift_matrix a t) = ∏ l ∈ Finset.univ.erase a, h l := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
    simp [cyclic_shift_matrix, Fin.prod_univ_two]
  · rw [show Finset.univ.erase (1 : Fin 3) = {2, 0} by decide, Finset.prod_pair (by decide)]
    simp [cyclic_shift_matrix, Fin.prod_univ_two]
  · rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]
    simp [cyclic_shift_matrix, Fin.prod_univ_two]

private lemma conditional_product_over_subset {F : Type} [Field F] (Λ : Finset (Fin 3)) (z : Fin 3 → F) (w : F) (a : Fin 3) :
    ∏ t, (if cyclic_shift_matrix a t ∈ Λ then w / z (cyclic_shift_matrix a t) else 1) =
      w ^ (Λ.erase a).card / ∏ l ∈ Λ.erase a, z l := by
  rw [prod_cyclic_shift_equals_prod_erase (fun l => if l ∈ Λ then w / z l else 1), Finset.prod_ite_mem, Finset.erase_inter,
    Finset.univ_inter, Finset.prod_div_distrib, Finset.prod_const]

private lemma prod_option_erase_none_mul_none {F : Type} [Field F] (Λ : Finset (Fin 3)) (z : Fin 3 → F) (a : Fin 3) :
    ∏ l ∈ Λ, z l = (if a ∈ Λ then z a else 1) * ∏ l ∈ Λ.erase a, z l := by
  split_ifs with ha
  · exact (Finset.mul_prod_erase Λ z ha).symm
  · rw [Finset.erase_eq_of_notMem ha, one_mul]

private lemma cross_product_eval_derivative_identity {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
    (z y : Fin 3 → F) (c : F) (hz : ∀ l ∈ Λ, z l ≠ 0)
    (hzy : crossProduct z y = c • fun i => eval z (pderiv i G)) (p : Fin 3 × Fin 3) :
    weighted_minor_determinant (Λ : Set (Fin 3)) z (Fin.cons z fun _ : Fin 1 => y) (cyclic_shift_matrix p.1) (fun _ => p.2) =
      c / (∏ l ∈ Λ, z l) * eval z (row_add_scaled Λ G p) := by
  obtain ⟨a, j⟩ := p
  have h_shift_degree_eq : crossProduct z y a = c * eval z (pderiv a G) := by simpa using congrFun hzy a
  have h_prod_bound : ∏ l ∈ Λ.erase a, z l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => hz l (Finset.mem_of_mem_erase hl)
  unfold weighted_minor_determinant
  simp only [Finset.mem_coe]
  rw [det_equals_cross_product, h_shift_degree_eq, conditional_product_over_subset, prod_option_erase_none_mul_none Λ z a]
  simp only [row_add_scaled, eval_mul, eval_pow, eval_X, apply_ite (eval z), map_one]
  split_ifs with ha
  · have hza : z a ≠ 0 := hz a ha
    field_simp
  · field_simp

theorem log_height_bound_cross_product_main : log_height_bound_cross_product := by
  intro F _ _ Λ G z y c hc hz hzy
  have hs : c / ∏ l ∈ Λ, z l ≠ 0 := div_ne_zero hc (Finset.prod_ne_zero_iff.mpr hz)
  have eval_cons_eq_x : (fun p => eval z (row_add_scaled Λ G p)) = (c / ∏ l ∈ Λ, z l)⁻¹ •
      ((fun q : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) =>
        weighted_minor_determinant (Λ : Set (Fin 3)) z (Fin.cons z fun _ : Fin 1 => y) q.1 q.2) ∘
        fun p : Fin 3 × Fin 3 => (cyclic_shift_matrix p.1, fun _ => p.2)) := by
    funext p
    rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, cross_product_eval_derivative_identity Λ G z y c hz hzy p,
      ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [eval_cons_eq_x, logHeight_smul_eq_logHeight _ (inv_ne_zero hs)]
  exact logHeight_comp_le _ _

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions
