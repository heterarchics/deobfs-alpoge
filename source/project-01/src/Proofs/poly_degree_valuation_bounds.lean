import Proofs.height_bound_conjectures
import Proofs.poly_coefficient_norms

noncomputable section
namespace bounded_height_framework_2.additive_point_functor.pair_system_height_bound
open diophantine_approximation_height_bounds NumberField Height MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain
open bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
open Fintype (card)

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma one_has_property {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma coeff_bound_variable_coefficient_bound_shift {σ : Type} (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private lemma height_rename_height_degree_bounds_2 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private lemma degree_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g g P 0).2.2.2.2.2.2.2.2.1 hP i

private lemma approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : bounded_rational_expression e w x) : bounded_rational_expression e' w x := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hx
  exact ⟨p, q, poly_degree_monotone_algebraic_independence_bounding h hp, poly_degree_monotone_algebraic_independence_bounding h hq, h0, he⟩

private lemma valuation_bound_inverse {τ K : Type} [Field K] {w : τ → K} {x : K} {e : ℕ}
    (hx : bounded_rational_expression e w x) (h0 : x ≠ 0) : bounded_rational_expression e w x⁻¹ := by
  obtain ⟨p, q, hp, hq, zero_character_bounded_denominator, he⟩ := hx
  refine ⟨q, p, hq, hp, ?_, ?_⟩
  · rw [← he]
    exact mul_ne_zero zero_character_bounded_denominator h0
  · rw [← he, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private lemma valuation_bound_aeval_inverse {τ K : Type} [Field K] (w : τ → K) {e : ℕ}
    {c : MvPolynomial τ ℤ} (hc : bounded_height_number_field_conditions e c) (h0 : aeval w c ≠ 0) :
    bounded_rational_expression e w (aeval w c)⁻¹ :=
  ⟨1, c, one_has_property e, hc, h0, by rw [mul_inv_cancel₀ h0, map_one]⟩

private lemma pair_element_satisfies_bound (P : Pair) (b : Fin (P.M + 1)) : bounded_rational_expression 1 P.x (P.x b) :=
  ⟨X b, 1, coeff_bound_variable_coefficient_bound_shift b, one_has_property 1, by simp, by simp⟩

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

private lemma val_phi_one {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem z.A)]
  exact map_one z.φ

private lemma val_zero_eq_zero_cost_monotonicity_and_valuation_properties {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma valuation_val_mul {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_map_sub {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (sub_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy]
  exact map_sub z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_inverse {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := valuation_val_mul z hy hi
  rw [mul_inv_cancel₀ h0, val_phi_one] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma val_phi_finset_sum {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : pointed_stalk_hom K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (val_agrees_with_phi_height_bound_roth_theorem_2 z (hf i)).symm

private lemma val_phi_aeval {ι K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_spec_map_eq : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_spec_map_eq P : K) = aeval w P := comp_aeval_apply h_spec_map_eq z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_spec_map_eq P) = aeval (fun l ↦ z.φ (h_spec_map_eq l)) P :=
    comp_aeval_apply h_spec_map_eq z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval h_spec_map_eq P).2, ?_⟩
  rw [← h1, val_agrees_with_phi_height_bound_roth_theorem_2 z (aeval h_spec_map_eq P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (val_agrees_with_phi_height_bound_roth_theorem_2 z (hw l)).symm))

private lemma val_determinant {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : pointed_stalk_hom K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set canonical_measure_existence_and_properties : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (canonical_measure_existence_and_properties.det : K) = M.det :=
    (RingHom.map_det z.A.subtype canonical_measure_existence_and_properties).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, val_agrees_with_phi_height_bound_roth_theorem_2 z canonical_measure_existence_and_properties.det.2]
  refine (RingHom.map_det z.φ canonical_measure_existence_and_properties).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (val_agrees_with_phi_height_bound_roth_theorem_2 z (hM i j)).symm)

private lemma nonzero_val_eventually {P : Pair} {e : ℕ} {F : Type} [Field F] {z : pointed_stalk_hom P.K F}
    (hz : all_polys_in_set e P z) {y : P.K} (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hi : bounded_rational_expression e P.x y⁻¹) : z.val y ≠ 0 :=
  (val_inverse z hy (hz _ hi) h0).1

private lemma derivation_commutes_with_aeval {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma derivation_quotient_correction {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p q : MvPolynomial ι ℤ) (u : K)
    (h : aeval Y q * u = aeval Y p) :
    aeval Y q * D u = ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) := by
  have e := congrArg D h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_commutes_with_aeval, derivation_commutes_with_aeval] at e
  have hR : ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) =
      ∑ l, aeval Y (pderiv l p) * D (Y l) - u * ∑ l, aeval Y (pderiv l q) * D (Y l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linear_combination e - hR

private lemma log_height_solution_bound {P : Pair} {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom P.K F)
    (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
  have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, val_phi_one]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private lemma h_and_kappa_bounds {a : ℕ} {G G' : ℕ → ℕ} (h : matrix_reduction_relation a G G') (b : ℕ) :
    (b + 2) ^ 4 ≤ G b ∧ G b ≤ G' b := by
  obtain ⟨⟨-, hf⟩, h_sub_ne_zero⟩ := h
  have hfb : ∀ c, (c + 2) ^ 4 ≤ G c := fun c ↦ by
    refine le_trans ?_ (hf c)
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    have h4 : 4 ≤ (a + 10) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (c + 2) ^ 4 ≤ (a + c + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
  have fiber_product_construction : id ≤ G := fun c ↦ by
    have h1 : c + 2 ≤ (c + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2 := hfb c
    change c ≤ G c
    omega
  refine ⟨hfb b, le_trans ?_ (h_sub_ne_zero b)⟩
  exact Function.monotone_iterate_of_id_le fiber_product_construction (show 1 ≤ 9 by norm_num) b

end bounded_height_framework_2.additive_point_functor.pair_system_height_bound

namespace bounded_height_framework_2.additive_point_functor
open diophantine_approximation_height_bounds NumberField Height MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain
open bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
open bounded_height_framework_2.additive_point_functor.pair_system_height_bound
open Fintype (card)

theorem conjecture_D_height_bound : conjecture_D := by
  classical
  intro E a G G' hS hC hQ g P T B _ u hP hD hB hu left_kernel_of_one_minus_eps F _ _ z hz
  obtain ⟨hR, h_nondeg_jacobian_lift⟩ := hC g P T hP
  obtain ⟨fderiv_of_smooth_map_differentiable, det_ratio_eq⟩ := h_nondeg_jacobian_lift hD
  have h_thousand_le := h_and_kappa_bounds hS g
  have h2g : 2 * (g + 1) ^ 2 ≤ G' g := by
    have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (g + 1) ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    nlinarith [h_thousand_le.1, h_thousand_le.2]
  have h_g_dominates : g ≤ G' g := by nlinarith
  have h_one_minus_nonzero : 1 ≤ G' g := by nlinarith
  have h_iso : G g ≤ G' g := h_thousand_le.2
  have hM : P.M ≤ g := by have := hP.1; omega
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_ih_result_6 : ∀ {f : P.K} {e : ℕ}, e ≤ G' g → bounded_rational_expression e P.x f → f ∈ z.A :=
    fun he hf ↦ hz _ (approx_monotone_in_bound_v2 he hf)
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ h_ih_result_6 h_one_minus_nonzero (pair_element_satisfies_bound P b)
  have hxg : ∀ l, bounded_rational_expression g P.x (P.x l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have hl : l = 0 := Fin.ext (by rw [Fin.val_zero]; have := l.2; omega)
      subst hl
      rw [P.x_zero]
      exact ⟨1, 1, one_has_property g, one_has_property g, by simp, by simp⟩
    · exact approx_monotone_in_bound_v2 h0 (pair_element_satisfies_bound P l)
  have h_deriv_in_z : ∀ s l, P.shift_deriv s (P.x l) ∈ z.A := fun s l ↦ h_ih_result_6 h_iso (fderiv_of_smooth_map_differentiable (P.x l) s (hxg l))
  have h_u_leq_abs_a : ∀ β i, u β i ∈ z.A := fun β i ↦ h_ih_result_6 h_g_dominates (hu β i)
  have shift_deriv_in_z : ∀ s β i, P.shift_deriv s (u β i) ∈ z.A := fun s β i ↦ h_ih_result_6 h_iso (fderiv_of_smooth_map_differentiable _ s (hu β i))
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ left_kernel_of_one_minus_eps β (by
    rw [Pair.determinant_ratio]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h])
  have inv_in_za : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i ↦ h_ih_result_6 h_g_dominates (valuation_bound_inverse (hu β i) (hu0 β i))
  have h_index_set_def : ∀ β, z.val (P.determinant_ratio (u β)) ≠ 0 := fun β ↦
    nonzero_val_eventually hz (h_ih_result_6 h_iso (det_ratio_eq (u β) (hu β))) (left_kernel_of_one_minus_eps β)
      (approx_monotone_in_bound_v2 h_iso (valuation_bound_inverse (det_ratio_eq (u β) (hu β)) (left_kernel_of_one_minus_eps β)))
  have shift_span_pair_third : ∀ F : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x F ∈ z.A := fun F ↦
    (val_phi_aeval z P.x hxA F).1
  let Y : Fin P.n ⊕ Fin (P.M + 1) → P.K := Sum.elim (P.x ∘ T) P.x
  have y_in_z_set : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr b => exact hxA _
  have shift_deriv_mem : ∀ s l, P.shift_deriv s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t => exact h_deriv_in_z _ _
    | inr b => exact h_deriv_in_z _ _
  have forall_mv_poly_int : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ,
      aeval (fun l ↦ z.val (Y l)) F = z.val (aeval Y F) := fun F ↦
    (val_phi_aeval z Y y_in_z_set F).2.symm
  have h_pair_in_s : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ, aeval Y F ∈ z.A := fun F ↦
    (val_phi_aeval z Y y_in_z_set F).1
  let ψ : Fin (P.M + 1) → Option (Fin P.n) → Fin P.n ⊕ Fin (P.M + 1) := fun b o ↦
    o.elim (.inr b) .inl
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b o o' h
    cases o <;> cases o' <;> simp_all [ψ]
  have h_comp_eq_2 : ∀ b, Y ∘ ψ b = fun o ↦ o.elim (P.x b) (P.x ∘ T) := fun b ↦
    funext fun o ↦ by cases o <;> rfl
  choose R hRb r_nonneg h_has_fderiv_3 using hR
  let ρ : Fin (P.M + 1) → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun b ↦ rename (ψ b) (R b)
  have h_delta_bound_7 : ∀ b, aeval Y (ρ b) = 0 := fun b ↦ by
    change aeval Y (rename (ψ b) (R b)) = 0
    rw [aeval_rename, h_comp_eq_2]
    exact r_nonneg b
  have hdR : ∀ b, z.val (aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T))
      (pderiv none (R b))) ≠ 0 := by
    intro b
    have hw : (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) =
        P.x ∘ fun o ↦ o.elim b T := funext fun o ↦ by cases o <;> rfl
    have aeval_homogeneous_scaling_independence_valuation : aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) (pderiv none (R b)) =
        aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) := by
      rw [aeval_rename, hw]
    have kernel_nonzero : aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) ≠ 0 :=
      by rw [← aeval_homogeneous_scaling_independence_valuation]; exact h_has_fderiv_3 b
    rw [aeval_homogeneous_scaling_independence_valuation]
    refine nonzero_val_eventually hz (shift_span_pair_third _) kernel_nonzero (approx_monotone_in_bound_v2 h2g (valuation_bound_aeval_inverse P.x ?_ kernel_nonzero))
    exact height_rename_height_degree_bounds_2 _ (degree_pderiv none (hRb b))
  choose num den hnum hden h_denom_witness hnd using fun β i ↦ hu β i
  let p : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (num k.1 k.2)
  let q : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (den k.1 k.2)
  have y_le_p : ∀ k, aeval Y (p k) = aeval P.x (num k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have frobenius_power_eq : ∀ k, aeval Y (q k) = aeval P.x (den k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hcard : card (Fin P.n ⊕ Fin (P.M + 1)) + card (B × Fin P.n) ≤ 2 * (g + 1) ^ 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : card B * P.n ≤ g ^ 3 * (g + 1) := Nat.mul_le_mul hB (by omega)
    have h2 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (g + 1) ^ 4 = (g + 1) ^ 3 * (g + 1) := by ring
    have h4 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgg : g ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 4 (g + 1) (by omega)]
  have num_den_bound : ∀ b, bounded_height_number_field_conditions (2 ^ 2 ^ (2 * (g + 1) ^ 4)) (ρ b) := fun b ↦ by
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_rename_height_degree_bounds_2 _ (hRb b))
    have h1 : (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 2 (g + 1) (by omega)]
    have h2 : 2 * (g + 1) ^ 4 ≤ 2 ^ 2 * (g + 1) ^ 4 := by nlinarith
    have h3 : 2 * (g + 1) ^ 4 < 2 ^ (2 * (g + 1) ^ 4) := Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * (g + 1) ^ 4) < 2 ^ 2 ^ (2 * (g + 1) ^ 4) :=
      Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    omega
  have hpq : ∀ k, bounded_height_number_field_conditions (2 * (g + 1) ^ 4) (p k) ∧ bounded_height_number_field_conditions (2 * (g + 1) ^ 4) (q k) := fun k ↦
    ⟨poly_degree_monotone_algebraic_independence_bounding hgg (height_rename_height_degree_bounds_2 _ (hnum k.1 k.2)),
      poly_degree_monotone_algebraic_independence_bounding hgg (height_rename_height_degree_bounds_2 _ (hden k.1 k.2))⟩
  have zero_character_bounded_denominator : ∀ k : B × Fin P.n, z.val (aeval P.x (den k.1 k.2)) ≠ 0 := fun k ↦
    nonzero_val_eventually hz (shift_span_pair_third _) (h_denom_witness k.1 k.2)
      (approx_monotone_in_bound_v2 h_g_dominates (valuation_bound_aeval_inverse P.x (hden k.1 k.2) (h_denom_witness k.1 k.2)))
  have htan : trivial_square_zero_spec ρ (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.shift_deriv s (Y l))) := by
    refine ⟨fun i ↦ ?_, ?_, fun s t ↦ ?_, fun s i ↦ ?_⟩
    · rw [forall_mv_poly_int, h_delta_bound_7, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
    · have hdiag : (Matrix.of fun i j ↦ aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (ρ i))) =
          Matrix.diagonal fun i ↦ z.val (aeval (fun o : Option (Fin P.n) ↦
            o.elim (P.x i) (P.x ∘ T)) (pderiv none (R i))) := by
        ext i j
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval (fun l ↦ z.val (Y l)) (pderiv (ψ i none) (rename (ψ i) (R i))) = _
          rw [pderiv_rename (hψ i), forall_mv_poly_int, aeval_rename, h_comp_eq_2]
        · have h' : Sum.inr j ∉ (rename (ψ i) (R i)).vars := fun ratio_le_sum_cross ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ ratio_le_sum_cross)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (rename (ψ i) (R i))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdR i
    · change z.val (P.shift_deriv s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [val_phi_one]
      · simp [h, Ne.symm h, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
    · have hch := derivation_commutes_with_aeval (P.shift_deriv s) Y (ρ i)
      rw [h_delta_bound_7, map_zero] at hch
      rw [← val_zero_eq_zero_cost_monotonicity_and_valuation_properties z, hch, val_phi_finset_sum z _ fun l ↦ mul_mem (h_pair_in_s _) (shift_deriv_mem s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [valuation_val_mul z (h_pair_in_s _) (shift_deriv_mem s l), forall_mv_poly_int]
      exact mul_comm _ _
  have hquot : ∀ k, aeval (fun l ↦ z.val (Y l)) (q k) ≠ 0 ∧
      aeval (fun l ↦ z.val (Y l)) (q k) * z.val (u k.1 k.2) =
        aeval (fun l ↦ z.val (Y l)) (p k) := fun k ↦ by
    rw [forall_mv_poly_int, forall_mv_poly_int, frobenius_power_eq, y_le_p]
    refine ⟨zero_character_bounded_denominator k, ?_⟩
    rw [← valuation_val_mul z (shift_span_pair_third _) (h_u_leq_abs_a _ _), hnd]
  have h_aeval_eq_12 : ∀ s k, aeval (fun l ↦ z.val (Y l)) (q k) * z.val (P.shift_deriv s (u k.1 k.2)) =
      ∑ l, z.val (P.shift_deriv s (Y l)) * (aeval (fun l ↦ z.val (Y l)) (pderiv l (p k)) -
        aeval (fun l ↦ z.val (Y l)) (pderiv l (q k)) * z.val (u k.1 k.2)) := fun s k ↦ by
    have key := derivation_quotient_correction (P.shift_deriv s) Y (p k) (q k) (u k.1 k.2)
      (by rw [frobenius_power_eq, y_le_p]; exact hnd k.1 k.2)
    simp only [forall_mv_poly_int]
    rw [← valuation_val_mul z (h_pair_in_s _) (shift_deriv_in_z _ _ _), key,
      val_phi_finset_sum z _ fun l ↦ mul_mem (shift_deriv_mem s l) (sub_mem (h_pair_in_s _) (mul_mem (h_pair_in_s _) (h_u_leq_abs_a _ _)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [valuation_val_mul z (shift_deriv_mem s l) (sub_mem (h_pair_in_s _) (mul_mem (h_pair_in_s _) (h_u_leq_abs_a _ _))),
      val_map_sub z (h_pair_in_s _) (mul_mem (h_pair_in_s _) (h_u_leq_abs_a _ _)), valuation_val_mul z (h_pair_in_s _) (h_u_leq_abs_a _ _)]
  have h_cauchy_det : ∀ β, cauchy_determinant (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
      (fun s k ↦ z.val (P.shift_deriv s (u k.1 k.2))) (fun s ↦ (β, s)) = z.val (P.determinant_ratio (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.shift_deriv s (u β t)) / z.val (u β t)).det = _
    rw [Pair.determinant_ratio, val_determinant z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, valuation_val_mul z (shift_deriv_in_z s β t) (inv_in_za β t),
        (val_inverse z (h_u_leq_abs_a β t) (inv_in_za β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (shift_deriv_in_z j β i) (inv_in_za β i)
  rcases hQ (2 * (g + 1) ^ 4) (Fin P.n) (Fin (P.M + 1)) (B × Fin P.n) ρ p q hcard num_den_bound hpq F
    (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.shift_deriv s (Y l)))
    (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
    (fun s (k : B × Fin P.n) ↦ z.val (P.shift_deriv s (u k.1 k.2))) htan hquot h_aeval_eq_12 with hex | opaque_X_property_from_group_data
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := opaque_X_property_from_group_data (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) (fun w ↦ by rw [h_cauchy_det]; exact h_index_set_def _)
      (fun w ↦ by rw [h_cauchy_det]; exact h_index_set_def _)
    have bilinear_form_sub_left : height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
        (fun s k ↦ z.val (P.shift_deriv s (u k.1 k.2)))) (fun I s ↦ z.val (u (I s).1 (I s).2))
        (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) =
        height_sum_diophantine_approximation_framework_2_2 (fun β ↦ z.val (P.determinant_ratio (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [height_sum_diophantine_approximation_framework_2_2, h_cauchy_det]
    rw [← bilinear_form_sub_left]
    refine h.trans (add_le_add ?_ le_rfl)
    set H := logHeight fun i ↦ z.val (P.x i) with h_height_def
    have h_alg_indep_apply : 0 ≤ H := logHeight_nonneg _
    have h_log_height_4 : ∀ l, logHeight₁ (z.val (Y l)) ≤ H := fun l ↦ by
      cases l with
      | inl t => exact log_height_solution_bound z _
      | inr b => exact log_height_solution_bound z _
    have hsum : ∑ l, logHeight₁ (z.val (Y l)) ≤ ((P.n + (P.M + 1) : ℕ) : ℝ) * H := by
      calc ∑ l, logHeight₁ (z.val (Y l)) ≤ ∑ _l : Fin P.n ⊕ Fin (P.M + 1), H :=
            Finset.sum_le_sum fun l _ ↦ h_log_height_4 l
        _ = _ := by simp [Fintype.card_sum]
    have logHeight_nat_bound : (P.n + (P.M + 1)) * (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 + 1 := by
      have h1 : P.n + (P.M + 1) ≤ 2 * (g + 1) := by omega
      have h2 : (g + 1) ≤ (g + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (g + 1) ^ 4 = (g + 1) ^ 2 * (g + 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_right ((g + 1) ^ 2) h1]
    have finrank_eq_3 : ((P.n + (P.M + 1) : ℕ) : ℝ) * ((g : ℝ) + 1) ^ 2 ≤
        ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by exact_mod_cast logHeight_nat_bound
    have hg : (0 : ℝ) < ((g : ℝ) + 1) ^ 2 := by positivity
    have hgs : (0 : ℝ) < ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by positivity
    calc (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * ∑ l, logHeight₁ (z.val (Y l))
        ≤ (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * (((P.n + (P.M + 1) : ℕ) : ℝ) * H) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / ((g : ℝ) + 1) ^ 2) * H := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
          nlinarith [mul_le_mul_of_nonneg_left finrank_eq_3 h_alg_indep_apply]

end bounded_height_framework_2.additive_point_functor
