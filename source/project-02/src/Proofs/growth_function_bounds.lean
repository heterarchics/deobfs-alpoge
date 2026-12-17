module
public import Proofs.height_bound_conjecture_4
import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

namespace valuation_derivation_height_inequality

theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem lift_growth_lower_bound_height_bound_implication_chain {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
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
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (monotone_growth_bound hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem iterate_growth_bound_growing_function_iteration_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (g_lower_bound_double hG (G^[i] b))

theorem iterate_le_lift_bound {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (iterate_monotone_teichmuller_lift_construction_3 hL.1 hi le_rfl).trans (hL.2 b)

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : bounded_algebraic_dependence e t) :
    bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx


theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem cone_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (i : σ) :
    bounded_height_number_field_structure (2 * g) (pderiv i P) := by
  refine ⟨(bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.pderiv_total_degree_le_sub_one P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_pderiv_le P i
  change bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ 2 ^ g := hP.2
  calc bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height (pderiv i P) ≤ P.totalDegree * bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold bounded_height_framework.V.pointed_stalk_hom.val
  simp [h]

theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem z.A)]
  exact map_one z.φ

theorem valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem z.A)]
  exact map_zero z.φ

theorem valuation_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hm]
  simp_rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let h_spec_map_eq : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval h_spec_map_eq P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval h_spec_map_eq P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, val_agrees_with_phi_height_bound_roth_theorem_2 z (hw i)]

theorem val_map_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let canonical_measure_existence_and_properties : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((canonical_measure_existence_and_properties.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hm]
  have : (⟨M.det, hm⟩ : z.A) = canonical_measure_existence_and_properties.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [canonical_measure_existence_and_properties, val_agrees_with_phi_height_bound_roth_theorem_2 z (hM i j)]

theorem val_inverse {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← valuation_val_mul z hy hy', mul_inv_cancel₀ h0, ring_hom_preserves_one_discriminant_height_main]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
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

theorem injective_option_elim_map {n : ℕ} {ν : Type} (p : ν) : Function.Injective (option_elim_to_sum (n := n) p) := by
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
    (z : bounded_height_framework.V.pointed_stalk_hom K F) (hξ : ∀ l, ξ l ∈ z.A) (homogeneous_poly_deriv_at_zero : ∀ s l, shift_deriv s (ξ l) ∈ z.A)
    (det_ratio_eq : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    trivial_square_zero_spec ρ (fun l => z.val (ξ l)) fun s l => z.val (shift_deriv s (ξ l)) := by
  refine ⟨fun i => ?_, det_ratio_eq, fun s t => ?_, fun s i => ?_⟩
  · rw [← (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z ξ hξ (ρ i)).2, hρ i, valuation_zero_at_zero_valuation_residue_field_approximation]
  · show z.val (shift_deriv s (ξ (Sum.inl t))) = _
    rw [h_matrix_identity_2 s t]
    by_cases h : s = t
    · subst h; simp [ring_hom_preserves_one_discriminant_height_main]
    · simp [Ne.symm h, h, valuation_zero_at_zero_valuation_residue_field_approximation]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * shift_deriv s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (homogeneous_poly_deriv_at_zero s l)
    have key := val_sum_on_A z Finset.univ _ hm
    rw [← derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, hρ i, map_zero, valuation_zero_at_zero_valuation_residue_field_approximation] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [valuation_val_mul z (hp l) (homogeneous_poly_deriv_at_zero s l), (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z ξ hξ _).2, mul_comm]

theorem jacobian_determinant_nonzero_valuation_derivation_height_inequality {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : bounded_height_framework.V.pointed_stalk_hom K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (option_elim_to_sum i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (option_elim_to_sum i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ option_elim_to_sum p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = option_elim_to_sum i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (injective_option_elim_map i), aeval_rename,
        (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z (ξ ∘ option_elim_to_sum i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, pderiv_rename_option_elim_zero (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem product_le_growth_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem derivation_wronskian_valuation_membership {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : bounded_height_framework.V.pointed_stalk_hom K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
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
  rw [valuation_val_mul z (homogeneous_poly_deriv_at_zero t s) (hinv s), (val_inverse z (hA s) (hinv s) (h0 s)).2]

theorem logheight_sum_bound {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (h_log_height_nonneg_4 : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (logHeight1_le_logHeight X h_log_height_nonneg_4 m) hd.le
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

end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
