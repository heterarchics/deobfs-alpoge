import Proofs.height_bound_conjectures
import Proofs.auxiliary_height_bound_3

set_option autoImplicit false

noncomputable section
namespace height_comparison_framework.extended_scheme_height_properties
open NumberField Height MvPolynomial Module Filter bounded_height_framework_2.V bounded_height_framework_2.additive_point_functor
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions has_small_degree_annihilator cauchy_determinant)

theorem mv_poly_eventually_bounded {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, bounded_height_number_field_conditions g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem finite_set_satisfying (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | bounded_height_number_field_conditions e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_nat_degree_bound_3 : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_conditions e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_conditions e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_apply_14 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound_3 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound_3 H' h_apply_14 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem existence_nonzero_vanishing_polynomial_height_bound_auxiliary (σ : Type) [Finite σ] (e : ℕ) : ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧
    ∀ (F : Type) [Field F] (x : σ → F), has_small_degree_annihilator e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (finite_set_satisfying σ e).toFinset.erase 0, H, Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH,
    ?_⟩
  rintro F _ x ⟨H, h0, hb, hx⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

variable {m : ℕ}

def evaluation_2 (m : ℕ) : Fin (m + 3) → MvPolynomial (Fin m ⊕ Empty) ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 1 fun k => X (.inl k)))

theorem xi_zero_at_zero : evaluation_2 m 0 = 0 := rfl
theorem at_one_height_bound_auxiliary : evaluation_2 m 1 = 0 := rfl
theorem at_two_height_bound_auxiliary : evaluation_2 m 2 = 1 := rfl
theorem at_succ_embedding (k : Fin m) : evaluation_2 m (image_of_e_as_finset k) = X (.inl k) := rfl

theorem fin_succ_three_induction {P : Fin (m + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ k, P (image_of_e_as_finset k)) (j : Fin (m + 3)) :
    P j := Fin.cases h0 (Fin.cases h1 (Fin.cases h2 h)) j

theorem strict_mono_x : StrictMono (image_of_e_as_finset (m := m)) := fun _ _ h => by simpa [image_of_e_as_finset] using h

theorem pderiv_formula (s : Fin m) (j : Fin (m + 3)) :
    pderiv (.inl s) (evaluation_2 m j) = if j = image_of_e_as_finset s then 1 else 0 := by
  have h2 : (2 : Fin (m + 3)) ≠ image_of_e_as_finset s := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two] at this
    simp [image_of_e_as_finset] at this
  have h0 : (0 : Fin (m + 3)) ≠ image_of_e_as_finset s := (Fin.succ_ne_zero s.succ.succ).symm
  induction j using fin_succ_three_induction with
  | h0 => rw [if_neg h0, xi_zero_at_zero, map_zero]
  | h1 => rw [if_neg (embed_gt_one s).ne, at_one_height_bound_auxiliary, map_zero]
  | h2 => rw [if_neg h2, at_two_height_bound_auxiliary, pderiv_one]
  | h k =>
    rw [at_succ_embedding]
    by_cases hk : k = s
    · rw [hk, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Sum.inl_injective.ne hk), if_neg (strict_mono_x.injective.ne hk)]

def ratio_mod_p (F : Type) [Field F] (s : Fin m) (q : Fin m × Fin (m + 3)) : F :=
  (if image_of_e_as_finset q.1 = image_of_e_as_finset s then 1 else 0) - if q.2 = image_of_e_as_finset s then 1 else 0

theorem det_product_inverse {F : Type} [Field F] (u : Fin m × Fin (m + 3) → F) (p : Fin m → Fin (m + 3))
    (hp : ∀ k, p k < image_of_e_as_finset k) : cauchy_determinant u (ratio_mod_p F) (fun k => (k, p k)) = (∏ k, u (k, p k))⁻¹ := by
  rw [cauchy_determinant, Matrix.det_of_upperTriangular, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, ratio_mod_p, if_pos rfl, if_neg (hp k).ne, sub_zero, one_div]
  · intro s t h
    have h' : image_of_e_as_finset t < image_of_e_as_finset s := strict_mono_x h
    rw [Matrix.of_apply, ratio_mod_p, if_neg h'.ne, if_neg ((hp t).trans h').ne, sub_zero, zero_div]

theorem transcendence_degree_bound_from_height {E : ℕ → ℕ} (hQ : polynomial_height_and_nat_abs_sum E) (m : ℕ) : auxiliary_height_bound_property_height_bound_auxiliary m := by
  obtain ⟨g, ⟨hcard, hg⟩, hb, hb1⟩ := (((eventually_ge_atTop
    (Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)))).and (eventually_ge_atTop (2 * m))).and
    ((eventually_all.2 fun q : Fin m × Fin (m + 3) => mv_poly_eventually_bounded (evaluation_2 m (image_of_e_as_finset q.1) - evaluation_2 m q.2)).and
      (mv_poly_eventually_bounded (1 : MvPolynomial (Fin m ⊕ Empty) ℤ)))).exists
  obtain ⟨H, h_alg_indep_apply, hH⟩ := existence_nonzero_vanishing_polynomial_height_bound_auxiliary (Fin m) (E g)
  refine ⟨H, E g, h_alg_indep_apply, fun F _ _ z z0 term_one_x total_scale hz a b ha hb' => ?_⟩
  have existence_special_eigenvector : ∀ j, aeval (Sum.elim (fun k => z (image_of_e_as_finset k)) fun e : Empty => e.elim) (evaluation_2 m j) = z j := fun j => by
    induction j using fin_succ_three_induction with
    | h0 => rw [z0, xi_zero_at_zero, map_zero]
    | h1 => rw [term_one_x, at_one_height_bound_auxiliary, map_zero]
    | h2 => rw [total_scale, at_two_height_bound_auxiliary, map_one]
    | h k => rw [at_succ_embedding, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => evaluation_2 m (image_of_e_as_finset q.1) - evaluation_2 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (image_of_e_as_finset k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (image_of_e_as_finset q.1) - z q.2) (ratio_mod_p F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [existence_special_eigenvector])
    (fun s q => by simp [ratio_mod_p, Fintype.sum_sum_type, pderiv_formula, apply_ite (aeval _)])
  have a_sq_le_j := fun v => det_product_inverse (fun q => z (image_of_e_as_finset q.1) - z q.2) (a v) fun k => (ha v k).1
  have h_det_product_inverse := fun w => det_product_inverse (fun q => z (image_of_e_as_finset q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [a_sq_le_j]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [h_det_product_inverse]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [height_sum_diophantine_approximation_framework_2_2, a_sq_le_j, h_det_product_inverse, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [height_correction_term_height_bound_auxiliary]
  congr!

end height_comparison_framework.extended_scheme_height_properties
