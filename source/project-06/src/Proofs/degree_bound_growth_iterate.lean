module
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : main_estimates_and_descent g p) :
    main_estimates_and_descent g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, integrality_degree_monotone_polynomial_homogenization_lift h ha, integrality_degree_monotone_polynomial_homogenization_lift h hb, h0, he⟩

theorem pair_bound_monotone {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => property_monotone_degree_transcendence_basis_existence_3_3 h (hP.2.2.1 b),
    fun j => integrality_degree_monotone_polynomial_homogenization_lift h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem g_lower_bound_linear (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem iterate_monotone_field_jacobian_criterion_main (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le
    (fun x => (Nat.le_add_right x 2).trans (g_lower_bound_linear hG x)) c _

theorem iterate_bound_apply_g (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_bound_sum_product (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem field_val_agrees_with_phi (z : pointed_stalk_hom K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [pointed_stalk_hom.val, h]

theorem valuation_val_mul (z : pointed_stalk_hom K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [field_val_agrees_with_phi z ha, field_val_agrees_with_phi z hb, field_val_agrees_with_phi z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem valuation_val_aeval {ι : Type} (z : pointed_stalk_hom K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl,
      MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (field_val_agrees_with_phi z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, field_val_agrees_with_phi z (aeval w' p).2]
  exact h2

end Points

theorem log_height_minimality {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι]
    {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have boolean_component_weight : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi,
      mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [boolean_component_weight, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [boolean_component_weight, logHeight_smul_eq_logHeight w hc]

theorem log_discriminant_nonneg_height_bound_growth_estimates (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor
