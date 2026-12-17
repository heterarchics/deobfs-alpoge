import Proofs.hypothesis_chain_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation pigeonhole_large_coordinate eval_poly_at_point_lift_preservation_main_theorems)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

private lemma eval_poly_over_mv_poly_on_C (ξ : Fin n → K) (t : K) (a : MvPolynomial (Fin n) k) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.C a) = MvPolynomial.aeval ξ a := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

private lemma eval_zero_polynomial (ξ : Fin n → K) (t : K) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (0 : Polynomial (MvPolynomial (Fin n) k)) = 0 := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

private lemma eval_poly_additive (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (p + q) = eval_poly_at_point_lift_preservation_main_theorems ξ t p + eval_poly_at_point_lift_preservation_main_theorems ξ t q := by
  simp [eval_poly_at_point_lift_preservation_main_theorems, Polynomial.eval₂_add]

private lemma eval_poly_mul_discriminant_height_main (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (p * q) = eval_poly_at_point_lift_preservation_main_theorems ξ t p * eval_poly_at_point_lift_preservation_main_theorems ξ t q := by
  simp [eval_poly_at_point_lift_preservation_main_theorems, Polynomial.eval₂_mul]

private lemma eval_poly_mul_X (ξ : Fin n → K) (t : K) (p : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (p * Polynomial.X) = eval_poly_at_point_lift_preservation_main_theorems ξ t p * t := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

private lemma derivative_mul_X_discriminant_height_main (p : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial.derivative (p * Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
  simp [Polynomial.derivative_mul]

private lemma derivation_preserves_adjoin_discriminant_height_main (D : Derivation k K K) {S : Set K} (hS : S ⊆ R)
    (hD : ∀ s ∈ S, D s ∈ R) {s : K} (hs : s ∈ Algebra.adjoin k S) : D s ∈ R := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => simp [R.zero_mem]
  | add x y _ _ ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (Algebra.adjoin_le hS hx) ihy) (R.mul_mem (Algebra.adjoin_le hS hy) ihx)

private lemma derivation_eval_poly_sub (D : Derivation k K K) (ξ : Fin n → K) (t : K)
    (hξ : ∀ a : MvPolynomial (Fin n) k, D (MvPolynomial.aeval ξ a) ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (eval_poly_at_point_lift_preservation_main_theorems ξ t S) - eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative S) * D t ∈ R := by
  induction S using Polynomial.induction_on with
  | C a => simpa [eval_poly_over_mv_poly_on_C, eval_zero_polynomial] using hξ a
  | add p q hp hq =>
    rw [eval_poly_additive, map_add, Polynomial.derivative_add, eval_poly_additive]
    convert R.add_mem hp hq using 1
    ring
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, eval_poly_mul_X, derivative_mul_X_discriminant_height_main, eval_poly_additive, eval_poly_mul_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    convert R.mul_mem ht ih using 1
    ring

private lemma aeval_mem_laurange (ξ : Fin n → K) (a : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ a ∈ Algebra.adjoin k (range ξ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨a, rfl⟩

variable [Algebra k ℂ]

private lemma alg_hom_coeval_eq (φ : complex_points_of_subalgebra R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [complex_points_of_subalgebra.val, h]

private lemma valuation_additive_height_bound_algebraic_independence (φ : complex_points_of_subalgebra R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x + y) = φ.val x + φ.val y := by
  rw [alg_hom_coeval_eq φ hx, alg_hom_coeval_eq φ hy, alg_hom_coeval_eq φ (R.add_mem hx hy), ← map_add]
  rfl

private lemma valuation_val_mul (φ : complex_points_of_subalgebra R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  rw [alg_hom_coeval_eq φ hx, alg_hom_coeval_eq φ hy, alg_hom_coeval_eq φ (R.mul_mem hx hy), ← map_mul]
  rfl

private lemma phi_val_algebra_map (φ : complex_points_of_subalgebra R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [alg_hom_coeval_eq φ (R.algebraMap_mem c)]
  exact (show R →ₐ[k] ℂ from φ).commutes c

private lemma val_zero_valuation_derivation_defect (φ : complex_points_of_subalgebra R) : φ.val (0 : K) = 0 := by
  simpa using phi_val_algebra_map φ 0

private lemma alg_hom_val_one (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  simpa using phi_val_algebra_map φ 1

private def log_matrix_defect (D : Derivation k K K) (τ : complex_vector_main_multivariable_approximation n → complex_points_of_subalgebra R) (ζ : complex_vector_main_multivariable_approximation n) (j : Fin n) (s : K) : ℂ :=
  fderiv ℂ (complex_points_of_subalgebra.val s ∘ τ) ζ (pigeonhole_large_coordinate j) - (τ ζ).val (D s)

section sup_norm_equivalence
variable (D : Derivation k K K) (τ : complex_vector_main_multivariable_approximation n → complex_points_of_subalgebra R) (ζ : complex_vector_main_multivariable_approximation n) (j : Fin n)

private lemma defect_algebra_map_zero (c : k) : log_matrix_defect D τ ζ j (algebraMap k K c) = 0 := by
  have hf : complex_points_of_subalgebra.val (algebraMap k K c) ∘ τ = fun _ => algebraMap k ℂ c :=
    funext fun z => phi_val_algebra_map (τ z) c
  simp [log_matrix_defect, hf, val_zero_valuation_derivation_defect]

private lemma defect_zero_zero : log_matrix_defect D τ ζ j 0 = 0 := by
  simpa using defect_algebra_map_zero D τ ζ j 0

private lemma defect_one_zero : log_matrix_defect D τ ζ j 1 = 0 := by
  simpa using defect_algebra_map_zero D τ ζ j 1

variable (hdiff : ∀ s ∈ R, DifferentiableAt ℂ (complex_points_of_subalgebra.val s ∘ τ) ζ) (coproduct_pair_prop : ∀ s ∈ R, D s ∈ R)
include hdiff coproduct_pair_prop

private lemma derivation_defect_add {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    log_matrix_defect D τ ζ j (x + y) = log_matrix_defect D τ ζ j x + log_matrix_defect D τ ζ j y := by
  have hf : complex_points_of_subalgebra.val (x + y) ∘ τ = complex_points_of_subalgebra.val x ∘ τ + complex_points_of_subalgebra.val y ∘ τ :=
    funext fun z => valuation_additive_height_bound_algebraic_independence (τ z) hx hy
  simp only [log_matrix_defect]
  rw [hf, fderiv_add (hdiff x hx) (hdiff y hy), map_add, valuation_additive_height_bound_algebraic_independence _ (coproduct_pair_prop x hx) (coproduct_pair_prop y hy)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma derivation_defect_mul {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    log_matrix_defect D τ ζ j (x * y) = (τ ζ).val x * log_matrix_defect D τ ζ j y + (τ ζ).val y * log_matrix_defect D τ ζ j x := by
  have hf : complex_points_of_subalgebra.val (x * y) ∘ τ = (complex_points_of_subalgebra.val x ∘ τ) * (complex_points_of_subalgebra.val y ∘ τ) :=
    funext fun z => valuation_val_mul (τ z) hx hy
  simp only [log_matrix_defect]
  rw [hf, fderiv_mul (hdiff x hx) (hdiff y hy), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    valuation_additive_height_bound_algebraic_independence _ (R.mul_mem hx (coproduct_pair_prop y hy)) (R.mul_mem hy (coproduct_pair_prop x hx)), valuation_val_mul _ hx (coproduct_pair_prop y hy),
    valuation_val_mul _ hy (coproduct_pair_prop x hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  ring

private lemma derivation_vanishes_on_adjoin_discriminant_height_main {S : Set K} (hS : S ⊆ R) (h : ∀ s ∈ S, log_matrix_defect D τ ζ j s = 0)
    {s : K} (hs : s ∈ Algebra.adjoin k S) : log_matrix_defect D τ ζ j s = 0 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact defect_algebra_map_zero D τ ζ j r
  | add x y hx hy ihx ihy =>
    rw [derivation_defect_add D τ ζ j hdiff coproduct_pair_prop (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    rw [derivation_defect_mul D τ ζ j hdiff coproduct_pair_prop (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy]
    ring

private lemma derivation_of_evaluated_polynomial (ξ : Fin n → K) (t : K) (hξ : ∀ a : MvPolynomial (Fin n) k, log_matrix_defect D τ ζ j (MvPolynomial.aeval ξ a) = 0)
    (complex_sign_to_zmod2 : ∀ S : Polynomial (MvPolynomial (Fin n) k), eval_poly_at_point_lift_preservation_main_theorems ξ t S ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    log_matrix_defect D τ ζ j (eval_poly_at_point_lift_preservation_main_theorems ξ t S) = (τ ζ).val (eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative S)) * log_matrix_defect D τ ζ j t := by
  induction S using Polynomial.induction_on with
  | C a => simp [eval_poly_over_mv_poly_on_C, eval_zero_polynomial, hξ, val_zero_valuation_derivation_defect]
  | add p q hp hq =>
    rw [eval_poly_additive, derivation_defect_add D τ ζ j hdiff coproduct_pair_prop (complex_sign_to_zmod2 p) (complex_sign_to_zmod2 q), hp, hq, Polynomial.derivative_add,
      eval_poly_additive, valuation_additive_height_bound_algebraic_independence _ (complex_sign_to_zmod2 _) (complex_sign_to_zmod2 _)]
    ring
  | monomial m a ih =>
    have hp := complex_sign_to_zmod2 (Polynomial.C a * Polynomial.X ^ m)
    rw [pow_succ, ← mul_assoc, eval_poly_mul_X, derivation_defect_mul D τ ζ j hdiff coproduct_pair_prop hp ht, ih, derivative_mul_X_discriminant_height_main,
      eval_poly_additive, eval_poly_mul_X, valuation_additive_height_bound_algebraic_independence _ (R.mul_mem (complex_sign_to_zmod2 _) ht) hp, valuation_val_mul _ (complex_sign_to_zmod2 _) ht]
    ring

end sup_norm_equivalence

theorem main_theorem_27 : prop_derivations_transcendence_chain := by
  intro h_intro_23 h_morphism_data k K _ _ _ _ n ξ t Δ Z morphism_evaluation_at_points D hD
  obtain ⟨-, -, hδ, complex_sign_to_zmod2, -⟩ := h_intro_23 k K n ξ t Δ Z morphism_evaluation_at_points
  obtain ⟨-, -, infimum_related_value⟩ := h_morphism_data k K n ξ t Δ Z morphism_evaluation_at_points
  obtain ⟨-, ⟨P, -, ⟨a, b, hab⟩, hdvd⟩, -⟩ := morphism_evaluation_at_points
  set δ := MvPolynomial.aeval ξ Δ with h_det_eq_9
  have complex_sign_to_zmod2 : ∀ S, eval_poly_at_point_lift_preservation_main_theorems ξ t S ∈ adjoin_with_inverted_polynomial ξ t Δ := fun S => (complex_sign_to_zmod2 S).1
  have ht : t ∈ adjoin_with_inverted_polynomial ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)
  have hinv : δ⁻¹ ∈ adjoin_with_inverted_polynomial ξ t Δ := Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
  have hrange : range ξ ⊆ adjoin_with_inverted_polynomial ξ t Δ := fun _ hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hgen : insert t (insert δ⁻¹ (range ξ)) ⊆ adjoin_with_inverted_polynomial ξ t Δ := Algebra.subset_adjoin
  have hP0 : eval_poly_at_point_lift_preservation_main_theorems ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_bezout : eval_poly_at_point_lift_preservation_main_theorems ξ t b * eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative P) = δ := by
    have := congrArg (eval_poly_at_point_lift_preservation_main_theorems ξ t) hab
    rwa [eval_poly_additive, eval_poly_mul_discriminant_height_main, eval_poly_mul_discriminant_height_main, hP0, mul_zero, zero_add, eval_poly_over_mv_poly_on_C] at this
  have h_delta_inv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hunit : eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative P) * (eval_poly_at_point_lift_preservation_main_theorems ξ t b * δ⁻¹) = 1 := by
    rw [← h_delta_inv, ← h_bezout]
    ring
  have coproduct_pair_prop : ∀ j, ∀ s ∈ adjoin_with_inverted_polynomial ξ t Δ, D j s ∈ adjoin_with_inverted_polynomial ξ t Δ := by
    intro j
    have norm_sum_pos_2 : ∀ a, D j (MvPolynomial.aeval ξ a) ∈ adjoin_with_inverted_polynomial ξ t Δ := fun a =>
      derivation_preserves_adjoin_discriminant_height_main (D j) hrange
        (by rintro _ ⟨i, rfl⟩; rw [hD]; split_ifs <;> simp)
        (aeval_mem_laurange ξ a)
    have h_diff_det : D j t ∈ adjoin_with_inverted_polynomial ξ t Δ := by
      have h := derivation_eval_poly_sub (D j) ξ t norm_sum_pos_2 ht P
      rw [hP0, map_zero, zero_sub] at h
      have he : D j t = -(-(eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative P) * D j t) * (eval_poly_at_point_lift_preservation_main_theorems ξ t b * δ⁻¹)) := by
        linear_combination (-(D j t)) * hunit
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ h (Subalgebra.mul_mem _ (complex_sign_to_zmod2 b) hinv))
    have witt_vector_unit_2 : D j δ⁻¹ ∈ adjoin_with_inverted_polynomial ξ t Δ := by
      have h := congrArg (D j) h_delta_inv
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      have he : D j δ⁻¹ = -(δ⁻¹ * δ⁻¹ * D j δ) := by
        linear_combination δ⁻¹ * h - D j δ⁻¹ * h_delta_inv
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hinv hinv) (norm_sum_pos_2 Δ))
    intro s hs
    refine derivation_preserves_adjoin_discriminant_height_main (D j) hgen ?_ hs
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact h_diff_det
    · exact witt_vector_unit_2
    · simpa using norm_sum_pos_2 (MvPolynomial.X i)
  intro s hs j
  refine ⟨coproduct_pair_prop j s hs, fun O τ hτ ζ hζ => ?_⟩
  have hdiff : ∀ s ∈ adjoin_with_inverted_polynomial ξ t Δ, DifferentiableAt ℂ (complex_points_of_subalgebra.val s ∘ τ) ζ := fun s hs =>
    ((infimum_related_value s hs).1 O τ hτ).differentiableAt (hτ.1.mem_nhds hζ)
  have hξ : ∀ i, log_matrix_defect (D j) τ ζ j (ξ i) = 0 := by
    intro i
    have aeval_height_bound_height_valuation_bounds : complex_points_of_subalgebra.val (ξ i) ∘ τ =ᶠ[𝓝 ζ] fun z : complex_vector_main_multivariable_approximation n => z i := by
      filter_upwards [hτ.1.mem_nhds hζ] with z hz
      exact congrFun (hτ.2.2 z hz).2 i
    have h_vf_bound : (fun z : complex_vector_main_multivariable_approximation n => z i) = ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) :=
      rfl
    simp only [log_matrix_defect]
    rw [aeval_height_bound_height_valuation_bounds.fderiv_eq, h_vf_bound, ContinuousLinearMap.fderiv, hD]
    split_ifs with h
    · subst h; simp [pigeonhole_large_coordinate, alg_hom_val_one]
    · simp [pigeonhole_large_coordinate, h, val_zero_valuation_derivation_defect]
  have coefficients_realizable_as_mvpolynomials : ∀ a, log_matrix_defect (D j) τ ζ j (MvPolynomial.aeval ξ a) = 0 := fun a =>
    derivation_vanishes_on_adjoin_discriminant_height_main (D j) τ ζ j hdiff (coproduct_pair_prop j) hrange (by rintro _ ⟨i, rfl⟩; exact hξ i)
      (aeval_mem_laurange ξ a)
  have h_eval_eq_6 : (τ ζ).val (eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative P)) ≠ 0 := by
    intro h0
    have := congrArg (τ ζ).val hunit
    rw [valuation_val_mul _ (complex_sign_to_zmod2 _) (Subalgebra.mul_mem _ (complex_sign_to_zmod2 b) hinv), h0, zero_mul, alg_hom_val_one] at this
    exact zero_ne_one this
  have hdt : log_matrix_defect (D j) τ ζ j t = 0 := by
    have h := derivation_of_evaluated_polynomial (D j) τ ζ j hdiff (coproduct_pair_prop j) ξ t coefficients_realizable_as_mvpolynomials complex_sign_to_zmod2 ht P
    rw [hP0, defect_zero_zero (D j) τ ζ j] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h_eval_eq_6
  have inv_differentiable : log_matrix_defect (D j) τ ζ j δ⁻¹ = 0 := by
    have h_iterated_derivations : δ ∈ adjoin_with_inverted_polynomial ξ t Δ := Algebra.adjoin_le hrange (aeval_mem_laurange ξ Δ)
    have h := derivation_defect_mul (D j) τ ζ j hdiff (coproduct_pair_prop j) h_iterated_derivations hinv
    rw [h_delta_inv, defect_one_zero (D j) τ ζ j, coefficients_realizable_as_mvpolynomials Δ, mul_zero, add_zero] at h
    have h_ne_zero_10 : (τ ζ).val δ ≠ 0 := by
      intro h0
      have := congrArg (τ ζ).val h_delta_inv
      rw [valuation_val_mul _ h_iterated_derivations hinv, h0, zero_mul, alg_hom_val_one] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 h.symm).resolve_left h_ne_zero_10
  have cubic_diophantine_bound_for_helper_fn := derivation_vanishes_on_adjoin_discriminant_height_main (D j) τ ζ j hdiff (coproduct_pair_prop j) hgen
    (by rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [hdt, inv_differentiable, hξ i]) hs
  exact sub_eq_zero.1 cubic_diophantine_bound_for_helper_fn

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
