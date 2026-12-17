module
public import Proofs.height_bound_conjecture
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

namespace valuation_derivation_height_inequality

theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem g_lower_bound_plus_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem g_lower_bound_double {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem product_four_le_g {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (growth_function_lower_bound_b hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem iterate_g_sum_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (g_lower_bound_double hG (G^[i] b))

theorem iterate_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (iterate_monotone_teichmuller_lift_construction_3 hL.1 hi le_rfl).trans (hL.2 b)

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : has_small_degree_annihilator e t) :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx


theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem rename_height {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem pderiv_height {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (i : σ) :
    main_estimates_and_descent (2 * g) (pderiv i P) := by
  refine ⟨(bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.pderiv_total_degree_le_polynomial_l1_norm_height P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_pderiv_le P i
  change bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs P ≤ 2 ^ g := hP.2
  calc bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (pderiv i P) ≤ P.totalDegree * bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F)

theorem val_agrees_with_phi_valuation_filtration_derivatives {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2.val
  simp [h]

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (one_mem z.A)]
  exact map_one z.φ

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (zero_mem z.A)]
  exact map_zero z.φ

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (mul_mem hx hy), val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hm]
  simp_rw [val_agrees_with_phi_valuation_filtration_derivatives z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem val_aeval_on_A {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let h_spec_map_eq : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval h_spec_map_eq P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval h_spec_map_eq P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, val_agrees_with_phi_valuation_filtration_derivatives z (hw i)]

theorem val_map_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let canonical_measure_existence_and_properties : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((canonical_measure_existence_and_properties.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hm]
  have : (⟨M.det, hm⟩ : z.A) = canonical_measure_existence_and_properties.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [canonical_measure_existence_and_properties, val_agrees_with_phi_valuation_filtration_derivatives z (hM i j)]

theorem rel_inv_eq_inv_val {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hy hy', mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem derivation_polynomial_evaluation_formula {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem logHeight1_le_logHeight {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem logHeight1_eq_finrank_mul_ht {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem one_le_one_plus_log_abs_discr_valuation_derivation_height_inequality (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def option_elim_to_sum {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem sum_inl_inl_embedding_injective {n : ℕ} {ν : Type} (p : ν) : Function.Injective (option_elim_to_sum (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [option_elim_to_sum]

theorem pderiv_rename_option_elim_zero {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (option_elim_to_sum p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [option_elim_to_sum]

theorem implicit_function_theorem_val {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (shift_deriv : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (h_matrix_identity_2 : ∀ s t, shift_deriv s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F) (hξ : ∀ l, ξ l ∈ z.A) (homogeneous_poly_deriv_at_zero : ∀ s l, shift_deriv s (ξ l) ∈ z.A)
    (det_ratio_eq : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    trivial_square_zero_spec ρ (fun l => z.val (ξ l)) fun s l => z.val (shift_deriv s (ξ l)) := by
  refine ⟨fun i => ?_, det_ratio_eq, fun s t => ?_, fun s i => ?_⟩
  · rw [← (val_aeval_on_A z ξ hξ (ρ i)).2, hρ i, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  · show z.val (shift_deriv s (ξ (Sum.inl t))) = _
    rw [h_matrix_identity_2 s t]
    by_cases h : s = t
    · subst h; simp [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
    · simp [Ne.symm h, h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (val_aeval_on_A z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * shift_deriv s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (homogeneous_poly_deriv_at_zero s l)
    have key := val_sum_on_A z Finset.univ _ hm
    rw [← derivation_polynomial_evaluation_formula, hρ i, map_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hp l) (homogeneous_poly_deriv_at_zero s l), (val_aeval_on_A z ξ hξ _).2, mul_comm]

theorem jacobian_determinant_nonzero_valuation_derivation_height_inequality {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (option_elim_to_sum i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (option_elim_to_sum i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = option_elim_to_sum i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (sum_inl_inl_embedding_injective i), aeval_rename,
        (val_aeval_on_A z (ξ ∘ option_elim_to_sum i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, pderiv_rename_option_elim_zero (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem product_bound_by_growth_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem derivation_wronskian_valuation_membership {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (homogeneous_poly_deriv_at_zero : ∀ s t, shift_deriv s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => shift_deriv j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      cauchy_determinant (fun l => z.val (ξ l)) (fun s l => z.val (shift_deriv s (ξ l))) I =
        z.val (Matrix.of fun i j => shift_deriv j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => shift_deriv j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (homogeneous_poly_deriv_at_zero j i) (hinv i)
  refine ⟨(val_map_det z _ hM).1, ?_⟩
  rw [(val_map_det z _ hM).2, cauchy_determinant, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (homogeneous_poly_deriv_at_zero t s) (hinv s), (rel_inv_eq_inv_val z (hA s) (hinv s) (h0 s)).2]

theorem height_inequality_number_field {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (h_log_height_nonneg_2 : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (logHeight1_le_logHeight X h_log_height_nonneg_2 m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [logHeight1_eq_finrank_mul_ht]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end valuation_derivation_height_inequality

open valuation_derivation_height_inequality in
theorem main_result_v_bound : lift_valuation_bound := by
  intro G G' h_iso hL hR hF g P T B _ u theta_in_nonunits h_dual_derivations hB hu left_kernel_of_one_minus_eps
  classical
  obtain ⟨ht_component, ht_component_2, -, -, -, -, h_invariant, derivation_bound, -⟩ := hL
  have hG : good_function_structure_probabilistic_independence_bounds G := h_iso.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have hx : ∀ b, bounded_dependence_with_constant g E.y (P.x b) := theta_in_nonunits.2.2.1
  have hT : Function.Injective T := theta_in_nonunits.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := theta_in_nonunits.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := theta_in_nonunits.1; omega
  have hg2 : g + 2 ≤ G g := g_lower_bound_plus_two hG g
  have h_g4_le_a : G g + 2 ≤ G (G g) := g_lower_bound_plus_two hG (G g)
  have h_exponent_ge_six : G (G g) + 2 ≤ G (G (G g)) := g_lower_bound_plus_two hG (G (G g))
  have iterate_lower_bound : G (G (G g)) + 2 ≤ G (G (G (G g))) := g_lower_bound_plus_two hG (G (G (G g)))
  have h_subset_3 : ∀ β i, bounded_dependence_with_constant (G g) E.y (u β i) := fun β i =>
    (ht_component_2 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    left_kernel_of_one_minus_eps β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_log_height_nonneg h_q_plus_one_bound using fun p : B × Fin P.n => h_invariant E (G g) (u p.1 p.2) (h_subset_3 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have xi_comp_inl_eq : ∀ p, ξ ∘ option_elim_to_sum p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (option_elim_to_sum p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, xi_comp_inl_eq]
    exact h_log_height_nonneg p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := product_bound_by_growth_function hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_xi_in_s : ∀ l, bounded_dependence_with_constant (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact approximation_monotone_in_degree_approximation_ring_operations (growth_function_lower_bound_b hG g) (hx (T t))
    · exact h_subset_3 p.1 p.2
  obtain ⟨h_r_exists_2, h_r_bound_2, h_approx_bound_10⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => approximation_monotone_in_degree_approximation_ring_operations (growth_function_lower_bound_b hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_xi_in_s l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.adjoin_eq_top_2]
      exact IntermediateField.mem_top)

  have pade_approx_main : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → bounded_dependence_with_constant (G^[k] g) E.y f → bounded_dependence_with_constant (G' g) E.y f :=
    fun hk hf => approximation_monotone_in_degree_approximation_ring_operations (iterate_le_lift h_iso hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, bounded_dependence_with_constant k E.y f → bounded_dependence_with_constant (G k) E.y f⁻¹ :=
    fun hf => (ht_component E _ _ _ hf hf).2.2.2.1
  have h_theta_transform : ∀ s (p : B × Fin P.n), bounded_dependence_with_constant (G (G (G g))) E.y (P.shift_deriv s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → bounded_dependence_with_constant (G (G g)) E.y (m : P.K) := fun m hm =>
      (ht_component E _ _ _ (h_subset_3 p.1 p.2) (h_subset_3 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine derivation_bound E (G (G g)) (P.shift_deriv s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (approximation_monotone_in_degree_approximation_ring_operations (growth_function_lower_bound_b hG _) (h_subset_3 p.1 p.2))
    show bounded_dependence_with_constant (G (G g)) E.y (P.shift_deriv s (P.x (T l)))
    rw [h_dual_derivations l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_extra_36 : ∀ β, bounded_dependence_with_constant (G^[6] g) E.y (P.determinant_ratio (u β))⁻¹ := by
    intro β
    have h_p_divides : ∀ i j, bounded_dependence_with_constant (G (G (G (G g)))) E.y (P.shift_deriv j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (ht_component E _ _ _ (h_theta_transform j (β, i))
        (approximation_monotone_in_degree_approximation_ring_operations (growth_function_lower_bound_b hG _) (hInv (h_subset_3 β i)))).2.1
    have det_bound_divisibility := (ht_component_2 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.shift_deriv j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_p_divides
    exact hInv det_bound_divisibility
  have h_q_lt_two_pow : ∀ p : B × Fin P.n, bounded_dependence_with_constant (G^[5] g) E.y (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((ht_component_2 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ option_elim_to_sum p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, integrality_degree_monotone_polynomial_homogenization_lift (g_lower_bound_double hG _) (pderiv_height (hQb p) none),
        pred_holds_for_one _, by simp, by simp⟩)
    rw [xi_comp_inl_eq]
    cases o with
    | none => exact approximation_monotone_in_degree_approximation_ring_operations ((growth_function_lower_bound_b hG _).trans (growth_function_lower_bound_b hG _)) (h_subset_3 p.1 p.2)
    | some t => exact approximation_monotone_in_degree_approximation_ring_operations (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let lie_adjugation_intertwining := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let weight_decomposition_proximity := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.shift_deriv q.1 (u q.2.1 q.2.2)
  let valuation_integrality_spectral := Finset.univ.image fun β => (P.determinant_ratio (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p)))⁻¹
  refine ⟨h_r_exists_2 ∪ Finset.univ.image ξ ∪ lie_adjugation_intertwining ∪ weight_decomposition_proximity ∪ valuation_integrality_spectral ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_r_bound_2.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have matrix_divisibility_implies_subspace_preservation : lie_adjugation_intertwining.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have four_element_fin_vector : weight_decomposition_proximity.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact product_bound_by_growth_function hG (by omega) (by omega))
    have shifted_cl_index : valuation_integrality_spectral.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have main_result_65 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_r_exists_2 ∪ Finset.univ.image ξ ∪ lie_adjugation_intertwining ∪ weight_decomposition_proximity ∪ valuation_integrality_spectral ∪ E6).card ≤
        h_r_exists_2.card + (Finset.univ.image ξ).card + lie_adjugation_intertwining.card + weight_decomposition_proximity.card + valuation_integrality_spectral.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have reduction_coordinate_height_dichotomy : 6 * G (G g) ≤ G (G (G g)) := product_bound_by_growth_function hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := iterate_le_lift h_iso (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, lie_adjugation_intertwining, weight_decomposition_proximity, valuation_integrality_spectral, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact pade_approx_main (k := 2) (by norm_num) (h_r_bound_2.2 f hf)
    · exact pade_approx_main (k := 1) (by norm_num) (h_xi_in_s l)
    · exact pade_approx_main (k := 2) (by norm_num) (hInv (h_subset_3 p.1 p.2))
    · exact pade_approx_main (k := 3) (by norm_num) (h_theta_transform q.1 q.2)
    · exact pade_approx_main (by norm_num) (h_extra_36 β)
    · exact pade_approx_main (by norm_num) (h_q_lt_two_pow p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_r_exists_2 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ lie_adjugation_intertwining ∨ f ∈ weight_decomposition_proximity ∨ f ∈ valuation_integrality_spectral ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_in_or_inv : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_inv_f_in_a : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_shift_deriv_mem : ∀ s l, P.shift_deriv s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.shift_deriv s (P.x (T t)) ∈ z.A
      rw [h_dual_derivations t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_is_integral_3 : ∀ β, (P.determinant_ratio (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have bounded_section_degree : ∀ p, (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_q_exists_4 : ∀ p, z.val (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (rel_inv_eq_inv_val z (val_aeval_on_A z (ξ ∘ option_elim_to_sum p) (fun o => h_in_or_inv _) _).1 (bounded_section_degree p) (by rw [xi_comp_inl_eq]; exact h_q_plus_one_bound p)).1
  have htan := implicit_function_theorem_val (fun s => P.shift_deriv s) ξ ρ hρ (fun s t => h_dual_derivations t s) z h_in_or_inv h_shift_deriv_mem
    (jacobian_determinant_nonzero_valuation_derivation_height_inequality ξ Q z h_in_or_inv h_q_exists_4)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ p, main_estimates_and_descent (G (G (G g))) (ρ p) := fun p =>
    rename_height (sum_inl_inl_embedding_injective p) (integrality_degree_monotone_polynomial_homogenization_lift (growth_function_lower_bound_b hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) homogeneous_poly_eval_bound_galois_valuation_analytic_structure F _ _ htan with hex | hineq
  · exact Or.inl (eval_vanishes_monotone (iterate_le_lift h_iso (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.determinant_ratio (u β)) ∈ z.A ∧ cauchy_determinant (fun l => z.val (ξ l))
      (fun s l => z.val (P.shift_deriv s (ξ l))) (I β) = z.val (P.determinant_ratio (u β)) := fun β =>
    derivation_wronskian_valuation_membership (fun s => P.shift_deriv s) ξ z (I β) (fun t => hu0 β t) (fun t => h_in_or_inv _) (fun t => h_inv_f_in_a (β, t))
      (fun s t => h_shift_deriv_mem s _)
  have kernel_nonzero : ∀ β, cauchy_determinant (fun l => z.val (ξ l)) (fun s l => z.val (P.shift_deriv s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (rel_inv_eq_inv_val z (hfr β).1 (h_is_integral_3 β) (left_kernel_of_one_minus_eps β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => kernel_nonzero (a w)) (fun w => kernel_nonzero (b w))
  have heq : height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b =
      height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (fun l => z.val (ξ l)) (fun s l => z.val (P.shift_deriv s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.determinant_ratio (u β))) =
        fun β => cauchy_determinant (fun l => z.val (ξ l)) (fun s l => z.val (P.shift_deriv s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (product_four_le_g hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := height_inequality_number_field (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]) (G (G g)) g (G (G (G g)))
    (fun l => h_approx_bound_10 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have h_abc_inequality : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (iterate_g_sum_bound hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (iterate_g_sum_bound hG h4 h3).trans (iterate_le_lift h_iso (by norm_num) _)
  have h_rank_bound_5 : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast h_abc_inequality
  have complexification_tensor_lift := one_le_one_plus_log_abs_discr_valuation_derivation_height_inequality F
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [shifted_bound_function_algebraic_independence_bounding]
  nlinarith

end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
