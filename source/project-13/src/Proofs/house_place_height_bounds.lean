import Proofs.minkowski_height_bounds
import Proofs.house_bound_embeddings
import Proofs.log_height_subadditive

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open scoped nonZeroDivisors

namespace house_and_place_bounds
variable {F : Type} [Field F] [NumberField F]

theorem house_bound_from_places (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem place_subproduct_inequality (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem height_bound_log_inequality_house_and_place_bounds (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : log_house x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem house_ratio_log_bound (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    log_house x ≤ Real.log B + log_house y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc log_house x ≤ Real.log (B * max 1 (house (y : F))) :=
        height_bound_log_inequality_house_and_place_bounds x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + log_house y := Real.log_mul (by linarith) (by linarith)

theorem fractional_ideal_norm_bound_house_and_place_bounds (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < approximation_constant F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * minkowski_log_constant F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * approximation_constant F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * minkowski_log_constant F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * approximation_constant F) ^ finrank ℚ F := by
            rw [minkowski_log_constant, ← Real.log_pow, Real.exp_log (by positivity)]

end house_and_place_bounds

open house_and_place_bounds in
theorem main_result_diophantine_approximation_minkowski_2 (hB : number_field_ideal_element_bound) (hR : division_approximation_property_algebraic_number_theory_minkowski) (hC : basic_bounds_conjunction) :
    house_and_place_bounds := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ approximation_constant F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := fractional_ideal_norm_bound_house_and_place_bounds x y hx (by linarith) hN
  obtain ⟨u, h_u, hu⟩ := hB F _ (fun _ => 3 * approximation_constant F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_u
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := approximation_constant F with h_mu_def
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : minkowski_log_constant F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h_sub_ne_zero : house (M : F) ≤ (3 * μ) ^ 2 :=
      house_bound_from_places _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc log_house M ≤ Real.log ((3 * μ) ^ 2) := height_bound_log_inequality_house_and_place_bounds M (one_le_pow₀ (by linarith)) h_sub_ne_zero
      _ = 2 * minkowski_log_constant F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      house_bound_from_places _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (infinitePlace_le_house w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := house_ratio_log_bound (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (place_subproduct_inequality w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have hx1_applied := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hx1_applied h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine house_bound_from_places _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (infinitePlace_le_house w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := house_ratio_log_bound (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

variable {F : Type} [Field F] [NumberField F]

private theorem eval_homogeneous_scaling_diophantine_approximation_minkowski {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra kernel_nonzero
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero kernel_nonzero)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem eval_nonzero_proportional_diophantine_approximation_minkowski_3 {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (boolean_component_weight : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have discrete_gaussian_lattice : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [discrete_gaussian_lattice]
  rw [eval_homogeneous_scaling_diophantine_approximation_minkowski hG, eval_homogeneous_scaling_diophantine_approximation_minkowski hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) boolean_component_weight h1.symm

private theorem house_bound_from_placewise {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    log_house x ≤ Real.log B := by
  unfold log_house
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem house_exp_bound_diophantine_approximation_minkowski {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    log_house x ≤ H := by
  unfold log_house
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem main_result_diophantine_approximation_minkowski_3 (hB : ideal_span_norm_properties) (hC : basic_bounds_conjunction) (hSC : bounded_height_framework.height_bound_framework.infinite_place_poly_bounds)
    (hSA : bounded_height_framework.height_bound_framework.shear_polynomial_properties) (hSK : bounded_height_framework.height_bound_framework.dehomogenized_coefficient_bound)
    (hV : bounded_height_framework.height_bound_framework.bivariate_house_mahler_bounds)
    (hR : bounded_height_framework.height_bound_framework.ideal_norm_height_bound) (hTS : bounded_height_framework.height_bound_framework.projective_invariance)
    (mult_eval_graded_ideal : bounded_height_framework.height_bound_framework.dehomogenization_invariance) : auxiliary_polynomial_evaluation_existence := by
  intro F _ _ q G H a b hG hH hcoeff hb boolean_component_weight hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, pos_log_bound, hnorm⟩ := hB F a b hb
  set h := diophantine_approximation_height_bounds.ht ((a : F) / b)
  set μ := approximation_constant F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have h_min_spec : G ≠ 0 := by rintro rfl; simp at boolean_component_weight
  have mu_pos : 0 < μ := by linarith
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_disc_identity : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have l_pos : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have log_b_nonneg : Real.log (3 * μ * Real.exp h) = minkowski_log_constant F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp height_bound_with_discriminant_height_and_lattice_definitions]
  have h_log_max_bound : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul mu_pos.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (pos_log_bound w).1
  obtain ⟨j, hj, h_eval_split_2, hwx⟩ := hSC F q G h_min_spec hG a₁ b₁ _ h_log_max_bound
  obtain ⟨-, h_sa_property, h_sa_result, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have complex_sign_to_zmod2 : eval ![a₁ + j * b₁, b₁] (substitute_polynomial j G) = eval ![a₁, b₁] G := h_sa_property a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_nonzero_proportional_diophantine_approximation_minkowski_3 hG hb₁ hab boolean_component_weight
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have h_deformation : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_j_lt_bound : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have finrank_pos_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have house_log_bound : ∀ i, log_house (G.coeff i) ≤ H := fun i => house_exp_bound_diophantine_approximation_minkowski hH (hcoeff i)
  have h_j_bound_2 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → log_house c ≤
      h + minkowski_log_constant F :=
    fun c hc => (house_bound_from_placewise hB1 hc).trans log_b_nonneg.le |>.trans (by linarith)
  have ha₁ : log_house a₁ ≤ h + minkowski_log_constant F := h_j_bound_2 a₁ fun w => (le_max_left _ _).trans (pos_log_bound w).2
  have h_log_house_bound_5 : log_house b₁ ≤ h + minkowski_log_constant F := h_j_bound_2 b₁ fun w => (le_max_right _ _).trans (pos_log_bound w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_log_house_bound_5, ?_,
      ?_, ?_, ?_⟩
  · show bounded_height_framework.height_bound_framework.eval_two_var_poly (bounded_height_framework.height_bound_framework.shear_map (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_sa_result]
    exact h_eval_split_2
  · rw [complex_sign_to_zmod2]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (pos_log_bound w).2
      have h_extra_bound_2 := (le_max_right _ _).trans (pos_log_bound w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (house_bound_from_placewise (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), log_b_nonneg]
    linarith [Real.log_le_log (by positivity) h_j_lt_bound]
  · rw [h_deformation]; exact hnorm
  · rw [complex_sign_to_zmod2]
    refine (hV F q G H a₁ b₁ hG hH house_log_bound).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_log_house_bound_5]
  · have delta_bound_hypothesis := hR F q (bounded_height_framework.height_bound_framework.shear_map (j : 𝓞 F) G) _ _ hb₁
      (show bounded_height_framework.height_bound_framework.eval_two_var_poly _ _ _ ≠ 0 by rw [h_sa_property]; exact hv₁)
    rw [mult_eval_graded_ideal, hTS F q G a b a₁ b₁ hG hb hb₁ hab, h_deformation] at delta_bound_hypothesis
    rw [div_le_iff₀ finrank_pos_3]
    have : valuation_sum_height q G a b = bounded_height_framework.height_bound_framework.height_sum_def q G a b := rfl
    rw [this]
    exact delta_bound_hypothesis.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH house_log_bound i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left h_j_lt_bound (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

private theorem eval_rename_two_vars {R : Type} [CommRing R] {r : ℕ} (z : index_type_algebraic_number_theory_minkowski r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : index_type_algebraic_number_theory_minkowski r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : index_type_algebraic_number_theory_minkowski r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem val_at_infinite_place_product_bound {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem log_lower_bound_via_height (hL : height_log_norm_formula) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        normalized_norm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have nonvanishing_log_representation : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [nonvanishing_log_representation] at key
  nlinarith

theorem main_composite_theorem_solution_existence : ∀ (_ : basic_bounds_conjunction) (_ : height_log_norm_formula) (_ : auxiliary_polynomial_evaluation_existence) (_ : unit_decomposition_existence)
    (_ : infinite_place_height_bounds) (_ : infinite_place_house_bounds) (_ : house_and_place_bounds), solution_existence := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_deg hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, rank_subset_le, hensel_lift_result, hnorm, h_extra_bound, delta_bound_hypothesis, h_last_destructured⟩ :=
    hP F q G H a b hG hH h_deg hb hab hh
  set Y := eval ![x, y] (substitute_polynomial j G) with h_y_def_4
  obtain ⟨β, ζ, s₀, h_obtain_result, hs₀, h_beta_zeta_exists, h_bound_10, h_beta_zeta⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hu_bound_2, h_obtained_cond2, hlu, factorization_bound, cl_plus_aj_bound, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have psi_zero_eq : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have phi_bound : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) psi_zero_eq
  have h_w_def_2 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    val_at_infinite_place_product_bound x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, split_bound, split_exists⟩ := hS F β ζ s₀ (x ^ K * ψ) h_obtain_result phi_bound h_w_def_2
  obtain ⟨s', t', M, h_bezout, omega1_relation, w_bound, hlt', h_bound_5⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_height_bound_15 : diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normalized_norm x :=
    log_lower_bound_via_height hL x hx0 _ fun w => (hw w).2
  have hlφ : normalized_norm (x ^ K * ψ) = K * normalized_norm x + normalized_norm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) psi_zero_eq).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have log_house_subadditive : log_house (x ^ K * ψ) ≤ K * log_house x + log_house ψ := by
    linarith [(bounded_height_framework.F.height_axioms_prop_algebraic_height_and_house_bound_2 F (x ^ K) ψ).1, bounded_height_framework.F.log_height_power_subadditive bounded_height_framework.F.height_axioms_prop_algebraic_height_and_house_bound_2 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      nonzero_iff_nonvanishing := hY
      ne := ⟨hs₀, hn₀, omega1_relation, hx0, phi_bound⟩
      coeff := h_last_destructured
      const := ⟨h_beta_zeta_exists, hu_bound_2, w_bound⟩
      value := h_extra_bound
      point := ⟨rank_subset_le, hensel_lift_result, h_height_bound_15⟩
      unit := ⟨h_bound_10, h_beta_zeta⟩
      power_param := ?_
      house_bound := ?_
      sizes := ⟨split_bound, (by linarith : log_house ρ' ≤ log_house β + 3 * minkowski_log_constant F), h_obtained_cond2, h_bound_5, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [constraint_system_algebraic_number_theory_minkowski, eval_rename_two_vars, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_y_def_4]
    · rw [← h_obtain_result]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_bezout
  · show K * normalized_norm x + ((1 - 2 / (r : ℝ)) * normalized_norm Y - valuation_sum_height q G a b - minkowski_log_constant F) ≤
      normalized_norm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show log_house (x ^ K * ψ) ≤ K * log_house x + normalized_norm Y + r ^ 4 * minkowski_log_constant F
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end
