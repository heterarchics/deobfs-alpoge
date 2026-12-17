module
public import Proofs.norm_log_inequalities
public import Proofs.wronskian_divisibility
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum
open lift_preserves_property_8


section Value
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

private theorem val_agrees_with_phi_height_bound_roth_theorem_2 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold pointed_stalk_hom.val
  simp only [ha, ↓reduceDIte]

private theorem valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_add_height_bound_valuation_framework {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hc, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem valuation_val_mul {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hc, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]
  exact map_one z.φ

private theorem val_preserves_finite_product {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, val_agrees_with_phi_height_bound_roth_theorem_2 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (val_agrees_with_phi_height_bound_roth_theorem_2 z (hf i)).symm

end Value

section Norms
variable (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F)
include hL

private theorem norm_prod_bound_function_properties {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem bound_monotone_in_divisibility_height_bound_valuation_framework {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

end Norms

private theorem factorial_power_dvd_factorial (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem pair_product_identity (P : Pair) (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    P.determinant_ratio u * ∏ i, u i = derivative_product P.shift_deriv u := by
  have h : (Matrix.of fun i j => P.shift_deriv j (u i)) = Matrix.of fun i j => u i * (P.shift_deriv j (u i) / u i) := by
    ext i j
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_column u (Matrix.of fun i j => P.shift_deriv j (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [derivative_product, h, h', Pair.determinant_ratio, mul_comm]

theorem lift_preserves_main_result_valuation_wronskian_derivation_main : lift_preserves_property_8 := by
  intro hL G G' hG hS hT g P T s t b hP hD hs ht hb hO F _ _ z w hz homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  obtain ⟨chi_in_weighted_set, h_norm_bound_3, hsum, hbs, height_one_spectrum_of_maximal, h_approx_cond_2⟩ := sequence_selector_def hG hS hP hD hs ht hb
  set g₁ := G^[3] g
  have h_g_leq : g ≤ g₁ := hG.1.le_iterate_self 3 g
  have h_iterate_le_7 : G g₁ ≤ G' g := by omega
  have hgen : exponent_bound_membership (G g₁) (cone_mk P T hP.2.1).y z := fun f hf =>
    hz f ((show bounded_dependence_with_constant (G g₁) (P.x ∘ T) f from hf).elim fun H hH =>
      ⟨H, hH.1, ⟨hH.2.1.1.trans h_iterate_le_7, hH.2.1.2.trans (Nat.pow_le_pow_right (by norm_num) h_iterate_le_7)⟩, hH.2.2⟩)
  have h_boundary_ne_top_4 : ∀ j, w.norm (z.val (t j)) ≤ w.bound (nat_factorial g₁) := fun j =>
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure j).trans (bound_monotone_in_divisibility_height_bound_valuation_framework hL w (by simpa [nat_factorial] using Nat.factorial_dvd_factorial h_g_leq))
  obtain ⟨I, hI⟩ := hT (cone_mk P T hP.2.1) g₁ (Fin s) (Fin P.n → Fin s) t _ chi_in_weighted_set h_norm_bound_3 hO F z w hgen h_boundary_ne_top_4
  set J := derivative_product P.shift_deriv (t ∘ I) with left_kernel_of_one_minus_eps
  set y : Fin P.n → F := fun i => z.val (t (I i))
  have l_ne_one := (hL F).1 w
  have linear_le_tower := (hL F).2.1 w
  have bound_le_t : b ∈ z.A := hz b hbs
  have htA : ∀ j, t j ∈ z.A := fun j => hz _ (height_one_spectrum_of_maximal j)
  have comap_eq_p : J ∈ z.A := hz _ (h_approx_cond_2 I ∅).2.1
  have h_left_kernel_9 : 1 ≤ w.bound (nat_factorial (G g₁)) * w.norm (z.val b * z.val J) := by
    rw [← valuation_val_mul z bound_le_t comap_eq_p]
    exact hI
  have val_b_mul_j_ne_zero : z.val b * z.val J ≠ 0 := fun h0 => by
    rw [h0, ((l_ne_one 0 0).2.2.2.1).2 rfl, mul_zero] at h_left_kernel_9
    exact absurd h_left_kernel_9 (by norm_num)
  have hzJ : z.val J ≠ 0 := right_ne_zero_of_mul val_b_mul_j_ne_zero
  have j_squared_eq_neg_one : J ≠ 0 := fun h0 => hzJ (by rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation])
  have height_of_finite_family_nonneg : ∀ i, t (I i) ≠ 0 := fun i h0 => j_squared_eq_neg_one (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  have height_log_bound_2 : P.determinant_ratio (t ∘ I) ∈ z.A := by
    have h := (h_approx_cond_2 I ∅).2.2
    have he : shift t I ∅ = t ∘ I := funext fun i => by simp [shift]
    rw [he] at h
    exact hz _ h
  have hy0 : ∀ i, y i ≠ 0 := by
    have H_product_rule : z.val J = z.val (P.determinant_ratio (t ∘ I)) * ∏ i, y i := by
      have h_44 : (∏ i, (t ∘ I) i) ∈ z.A := z.A.prod_mem fun i _ => htA (I i)
      rw [left_kernel_of_one_minus_eps, ← pair_product_identity P (t ∘ I) height_of_finite_family_nonneg, valuation_val_mul z height_log_bound_2 h_44,
        val_preserves_finite_product z (t ∘ I) fun i => htA _]
      rfl
    have h := hzJ
    rw [H_product_rule] at h
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  obtain ⟨S, hS1, hS2⟩ := existence_shifted_curve hL w y (z.val J) (z.val b) (nat_factorial g) (nat_factorial (G g₁))
    (fun i => homogeneous_poly_eval_bound_galois_valuation_analytic_structure (I i)) hy0 h_left_kernel_9
  set u := shift t I S with hu
  have h_u_leq_abs_a : ∀ i, u i ∈ z.A := fun i => hz _ ((h_approx_cond_2 I S).1 i)
  have complex_sign_to_zmod2 : ∀ i, z.val (u i) = if i ∈ S then 1 + y i else y i := by
    intro i
    simp only [hu, shift]
    split_ifs
    · rw [val_add_height_bound_valuation_framework z z.A.one_mem (htA _), ring_hom_preserves_one_discriminant_height_main]
    · rfl
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    have h := complex_sign_to_zmod2 i
    rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation] at h
    split_ifs at h with hi
    · exact hS1 i hi h.symm
    · exact hy0 i h.symm
  have det_ratio_eq : derivative_product P.shift_deriv u = J := by
    rw [left_kernel_of_one_minus_eps, derivative_product, derivative_product]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hu, shift, Function.comp_apply]
    split_ifs <;> simp
  have v_le_bound_expr : P.determinant_ratio u * ∏ i, u i = J := (pair_product_identity P u hu0).trans det_ratio_eq
  have h_log_nonneg_18 : P.determinant_ratio u ≠ 0 := fun h0 => j_squared_eq_neg_one (by rw [← v_le_bound_expr, h0, zero_mul])
  have det_ratio_in_z : P.determinant_ratio u ∈ z.A := hz _ (h_approx_cond_2 I S).2.2
  have hzu : ∏ i, z.val (u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [complex_sign_to_zmod2 i]
    split_ifs with hi
    · exact hS1 i hi
    · exact hy0 i
  have h_det_ratio_val : z.val (P.determinant_ratio u) = z.val J / ∏ i, z.val (u i) := by
    rw [eq_div_iff hzu, ← val_preserves_finite_product z _ h_u_leq_abs_a, ← valuation_val_mul z det_ratio_in_z (z.A.prod_mem fun i _ => h_u_leq_abs_a i), v_le_bound_expr]
  have hnorm : w.norm (z.val (P.determinant_ratio u)) =
      w.norm (z.val J) / ∏ i, w.norm (if i ∈ S then 1 + y i else y i) := by
    rw [h_det_ratio_val, div_eq_mul_inv, (l_ne_one _ _).1, (l_ne_one _ 0).2.1, norm_prod_bound_function_properties hL w, ← div_eq_mul_inv]
    simp only [complex_sign_to_zmod2]
  have h_correction_bound : cone_relative_height w (z.val ∘ u) = cone_relative_height w fun i => if i ∈ S then 1 + y i else y i := by
    congr 1
    exact funext complex_sign_to_zmod2
  have hdvd : ((nat_factorial g ^ (P.n + 1) * nat_factorial (G g₁) : ℕ+) : ℕ) ∣ (nat_factorial (G' g) : ℕ) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    simp only [nat_factorial, PNat.mk_coe]
    refine (mul_dvd_mul_right (factorial_power_dvd_factorial g (P.n + 1)) _).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
    linarith
  have hB : Real.log (w.bound (nat_factorial g ^ (P.n + 1) * nat_factorial (G g₁))) ≤
      Real.log (w.bound (nat_factorial (G' g))) :=
    Real.log_le_log (zero_lt_one.trans_le (linear_le_tower _ 1).1) (bound_monotone_in_divisibility_height_bound_valuation_framework hL w hdvd)
  refine ⟨u, (h_approx_cond_2 I S).1, h_log_nonneg_18, ?_⟩
  rw [hnorm, h_correction_bound]
  linarith

end bounded_height_framework.distance_completeness
