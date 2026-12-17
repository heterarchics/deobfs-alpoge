module
public import Proofs.modified_derivative_jacobian
public import Proofs.poly_eval_vanishing
public import Proofs.labeled_polynomial_conjectures
public import Proofs.polynomial_split_coefficients

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open Fintype (card)
open polynomial_eval_vanishing_transfer main_conjecture_statements
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (polynomial_coefficient_bounds_2.ht_nonneg_height_degree_bounds_3)

namespace growth_bounds_and_derivative_estimates

theorem growth_lower_bound_growth_bounds_and_derivative_estimates {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem iterated_growth_comparison {a : ℕ} {G G' : ℕ → ℕ} (h : matrix_reduction_step a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := growth_lower_bound_growth_bounds_and_derivative_estimates h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have h_sub_ne_zero := h.2 g
  have choice_I2_lower_bound : G g ≤ G (G g) := hle _
  have choice_alpha_exponential_bound : G (G g) ≤ G (G (G g)) := hle _
  have choice_K_times_bound_choice_cardinality_bounds_2 : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have choice_lower_bound : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans choice_lower_bound (h4.trans h_sub_ne_zero), le_trans (choice_K_times_bound_choice_cardinality_bounds_2.trans (le_trans ?_ choice_lower_bound)) (h4.trans h_sub_ne_zero),
    le_trans choice_I2_lower_bound (le_trans choice_alpha_exponential_bound (le_trans ?_ choice_lower_bound) |>.trans (h4.trans h_sub_ne_zero))⟩
  · nlinarith
  · nlinarith

theorem poly_height_le_mono {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : bounded_univariate_poly_of_mv n P) (hn : n ≤ n') :
    bounded_univariate_poly_of_mv n' P :=
  ⟨h.1.trans hn, fun k => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hn (h.2 k)⟩

theorem poly_height_derivative {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : bounded_univariate_poly_of_mv n P) :
    bounded_univariate_poly_of_mv (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : bounded_height_number_field_structure n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      polynomial_l1_norm_height.height_constant_number_field_approximation_and_witt_vectors (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := polynomial_l1_norm_height.valuation_mul_ball_containment_transcendence (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact polynomial_l1_norm_height.zero_polynomial_satisfies_property _

theorem nonvanishing_derivative_under_seminormative_condition {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_nat_degree_bound_3 : W.Monic) (h_w_nonneg : poly_eval_via_split_hom c T ϑ W = 0)
    (exists_orthogonal_nilpotent_element : bounded_height_framework.V.integral_over_ideal.separable_polynomial_condition c T ϑ W) : poly_eval_via_split_hom c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have implies_sum_bounds : W = 1 := h_nat_degree_bound_3.natDegree_eq_zero.1 (by omega)
    subst implies_sum_bounds
    simp [poly_eval_via_split_hom] at h_w_nonneg
  have := exists_orthogonal_nilpotent_element _ (Polynomial.degree_derivative_lt h_nat_degree_bound_3.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, h_nat_degree_bound_3.coeff_natDegree, one_mul] at this
  simp only [ring_hom_from_pq, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem injective_rename_preserves_bound_growth_bounds_and_derivative_estimates {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : bounded_height_number_field_structure g (rename f Q)) : bounded_height_number_field_structure g Q :=
  polynomial_l1_norm_height.gheight_injective_reindex (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem unit_evaluation_substitution {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (poly_eval_via_split_hom c t θ B)) :
    poly_eval_via_split_hom c t θ (polynomial_of_mvar_eval B A f) = poly_eval_via_split_hom c t θ B ^ f.totalDegree *
      aeval (fun l => poly_eval_via_split_hom c t θ (A l) * Ring.inverse (poly_eval_via_split_hom c t θ B)) f := by
  set b := poly_eval_via_split_hom c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [polynomial_of_mvar_eval, poly_eval_via_split_hom, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [ring_hom_from_pq, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have total_coeff_degree : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [total_coeff_degree]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem universal_implication_chain_from_conjectures (left_kernel_of_one_minus_eps : main_conjecture_statement_main_conjecture_statements) (hS : extended_main_conjecture) (hP : height_bound_conjecture_main_conjecture_statements) : schanuel_height_main := by
  intro hr_applied a G G' reduce_polynomial_identity_to_S h_height_bound_16 h_conjugation symplectic_faithful hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize h_extra_46 t
  let z₀ : bounded_height_framework.V.pointed_stalk_hom ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have complex_sign_to_zmod2 : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [bounded_height_framework.V.pointed_stalk_hom.val, z₀]
  have het := left_kernel_of_one_minus_eps σ r 𝓛 x V A h_extra_46
  obtain ⟨K', _, _, x', z', -, hF, hx', house_zero_eq_zero_house_function_and_theta_polynomials, hind, -⟩ := hr_applied ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (image_of_e_as_finset 𝓛)) (build_covering_data 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [complex_sign_to_zmod2]; exact het)
  set T := Finset.univ.map (image_of_e_as_finset 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [bounded_height_framework.V.pointed_stalk_hom.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [bounded_height_framework.V.pointed_stalk_hom.val, z₀] using this
  let bounding_function_computation_height_and_lattice_definitions : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have h_coeff_bounded : ∀ q, z'.φ (bounding_function_computation_height_and_lattice_definitions q) = q := fun q => by rw [hφ]; exact (hq q).2
  have jacobian_bound : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst 𝓛.c (build_covering_data 𝓛 i)) x' := by
    refine solution_transfer_across_rings z'.A z'.φ 𝓛.c (bounding_function_computation_height_and_lattice_definitions ∘ 𝓛.c) (fun k => rfl) (fun k => h_coeff_bounded _) T (build_covering_data 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← eval_subst_eq_aeval]
    exact house_zero_eq_zero_house_function_and_theta_polynomials i hi
  have h_alg_indep_11 : AlgebraicIndependent ℚ (x' ∘ image_of_e_as_finset 𝓛) :=
    hind.comp (fun j => ⟨image_of_e_as_finset 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (image_of_e_as_finset 𝓛).injective (congrArg Subtype.val h))
  have h_aeval_eq_zero : ∀ i, bounded_height_number_field_structure g (build_covering_data 𝓛 i) := by
    rintro (i | i)
    · exact polynomial_l1_norm_height.height_rename_injective_number_field_approximation_and_witt_vectors (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', h_bound_122, hθ, h_bound_99, h_extra_bound_4, prod_in_weight_submodule, h_nat_degree_bound_3, hgen⟩ := symplectic_faithful g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (image_of_e_as_finset 𝓛) (build_covering_data 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_aeval_eq_zero jacobian_bound h_alg_indep_11
  obtain ⟨h_w_nonneg, exists_orthogonal_nilpotent_element, hB0, hAx⟩ := hgen
  set threshold_val := ring_hom_from_pq (algebraMap ℚ K' ∘ c') x' θ with h_eval_split_def
  set ϑ : ℚ := ring_hom_from_pq c' x θ with h_threshold_pos
  let combined_param : γ' → z'.A := fun k => bounding_function_computation_height_and_lattice_definitions (c' k)
  let eval_split_result : z'.A := ring_hom_from_pq combined_param xA θ
  have hsub : ∀ P, ((poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P : z'.A) : K') =
      poly_eval_via_split_hom (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) threshold_val P := fun P => by
    have h1 := map_aeval_poly_commutes z'.A.subtype combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P
    have h2 := aeval_map_eval z'.A.subtype combined_param xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have hermitian_matrix_eq : z'.φ ∘ combined_param = c' := funext fun k => h_coeff_bounded _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P) = poly_eval_via_split_hom c' t ϑ P := fun P => by
    rw [map_aeval_poly_commutes, aeval_map_eval, hermitian_matrix_eq, ← Function.comp_assoc, hxφ]; rfl
  have h_eval_zero_3 : ∀ P, poly_eval_via_split_hom (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) threshold_val P = 0 → poly_eval_via_split_hom c' t ϑ P = 0 := by
    intro P h
    have : poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hb_ne_zero : ∀ l, poly_eval_via_split_hom c' t ϑ B * x l = poly_eval_via_split_hom c' t ϑ (A' l) := fun l => by
    have : poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result B * xA l = poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_poly_eval_zero : poly_eval_via_split_hom c' t ϑ W = 0 := h_eval_zero_3 W h_w_nonneg
  have eval_split_vars_eq : ∀ q, ((ring_hom_from_pq combined_param (xA ∘ image_of_e_as_finset 𝓛) q : z'.A) : K') = ring_hom_from_pq (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, aeval_map_eval]; rfl
  have eval_split_vars_eq_2 : ∀ q, z'.φ (ring_hom_from_pq combined_param (xA ∘ image_of_e_as_finset 𝓛) q) = ring_hom_from_pq c' t q := fun q => by
    rw [aeval_map_eval, hermitian_matrix_eq, ← Function.comp_assoc, hxφ]; rfl
  have h_log_height_sum : 1 ≤ 𝓛.log_height_with_one := by
    unfold number_field_data_structure_derivations_and_power_series_independence.log_height_with_one
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => polynomial_coefficient_bounds_2.ht_nonneg_height_degree_bounds_3 (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.log_height_with_one := h_bound_122.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.log_height_with_one := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.log_height_with_one) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast h_bound_122.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.log_height_with_one := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := iterated_growth_comparison reduce_polynomial_identity_to_S g
  have hmono := reduce_polynomial_identity_to_S.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → bounded_univariate_poly_of_mv n b →
      poly_eval_via_split_hom (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) threshold_val b ≠ 0 →
      poly_eval_via_split_hom c' t ϑ b = 0 → height_bound_exists_diophantine_approximation_framework_2 (G' g) (G' g * 𝓛.log_height_with_one) t := by
    intro n b hn1 hn2 hb' kernel_nonzero hz
    obtain ⟨q, b'', hqb, -, zero_character_bounded_denominator, h_approx_4⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ threshold_val W b h_nat_degree_bound_3 (poly_height_le_mono h_bound_99 hn1) hb'
      h_w_nonneg exists_orthogonal_nilpotent_element kernel_nonzero
    have hqt : ring_hom_from_pq c' t q = 0 := by
      have e1 : ring_hom_from_pq combined_param (xA ∘ image_of_e_as_finset 𝓛) q = poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result b'' * poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result b :=
        Subtype.ext (by push_cast; rw [eval_split_vars_eq, hsub, hsub]; exact h_approx_4)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, eval_split_vars_eq_2] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := height_bound_from_vanishing_polynomial_eval_vanishing_transfer h_height_bound_16 c' hqb zero_character_bounded_denominator hqt
    have h_gap_strict : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.log_height_with_one) :=
          mul_le_mul (by exact_mod_cast h_gap_strict) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => polynomial_coefficient_bounds_2.ht_nonneg_height_degree_bounds_3 (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.log_height_with_one := by push_cast; ring
      _ ≤ G' g * 𝓛.log_height_with_one := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have growth_lower_bound_2 := growth_lower_bound_growth_bounds_and_derivative_estimates reduce_polynomial_identity_to_S.1 (G g)
  have h_g_dominates : g ≤ G g := by nlinarith [growth_lower_bound_growth_bounds_and_derivative_estimates reduce_polynomial_identity_to_S.1 g]
  by_cases h_fiber_eq : poly_eval_via_split_hom c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) h_extra_bound_4 hB0 h_fiber_eq)
  by_cases h_final_8 : poly_eval_via_split_hom c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (poly_height_derivative h_bound_99)
      (nonvanishing_derivative_under_seminormative_condition _ _ _ h_nat_degree_bound_3 h_w_nonneg exists_orthogonal_nilpotent_element) h_final_8)
  right
  have hypothesis_name : structure_submodule_embedding_data.mv_polynomial_var_image ⟨W, B, A', h_nat_degree_bound_3⟩ c' t ϑ = x :=
    funext fun l => by rw [structure_submodule_embedding_data.mv_polynomial_var_image, ← hb_ne_zero l, mul_div_cancel_left₀ _ h_fiber_eq]
  have num_den_bound : ∀ i, bounded_height_number_field_structure g (ρ i) := fun i => injective_rename_preserves_bound_growth_bounds_and_derivative_estimates Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : structure_submodule_embedding_data.analytic_extension_into_cone ⟨W, B, A', h_nat_degree_bound_3⟩ c' t ϑ := ⟨h_poly_eval_zero, h_final_8, fun l => by rw [hypothesis_name]; exact h_extra_46.ne_zero l⟩
  have h_aeval_zero_26 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := house_zero_eq_zero_house_function_and_theta_polynomials (.inr i) (by simp [hT, image_of_e_as_finset])
    simpa [build_covering_data, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', h_nat_degree_bound_3⟩, c', ϑ, ⟨h_bound_122.2.1.trans hb.2.2, poly_height_le_mono h_bound_99 hb.2.2,
    poly_height_le_mono h_extra_bound_4 hb.2.2, fun l => poly_height_le_mono (prod_in_weight_submodule l) hb.2.2,
    fun i => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (le_trans h_g_dominates hb.2.2) (num_den_bound i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    main_vanishing_result_polynomial_eval_vanishing_transfer _ ρ c' 𝓛.e x' threshold_val h_alg_indep_11 exists_orthogonal_nilpotent_element h_w_nonneg hB0 hAx h_aeval_zero_26, hreg, hypothesis_name,
    ⟨θ, 1, polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, ring_hom_from_pq, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', h_nat_degree_bound_3⟩ c' j ϑ h_bound_122.1 h_extra_46 hreg hypothesis_name ?_
    intro S _ _ t' θ h_extra_20 h_bounded_6
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have h_poly_eval_bound_2 : (fun l => poly_eval_via_split_hom (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) threshold_val (A₂ l) /
        poly_eval_via_split_hom (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) threshold_val B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [ring_hom_from_pq]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have h_poly_eval_split_2 : (fun l => poly_eval_via_split_hom (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (poly_eval_via_split_hom (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => poly_eval_via_split_hom (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (poly_eval_via_split_hom (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have frame_derivative_formula := Ring.mul_inverse_cancel _ h_bounded_6
        simp only [A₂, Sum.elim_inl, poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C] at frame_derivative_formula ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, frame_derivative_formula, mul_one]; simp [ring_hom_from_pq]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (image_of_e_as_finset 𝓛)
      · exact Or.inr hi
      left
      have h_mem_subring : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have rational_in_zmultiples_implies_zero : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (build_covering_data 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← h_bound_122.1]
          · rfl
        rw [heq]; exact house_zero_eq_zero_house_function_and_theta_polynomials i h_mem_subring
      have hgen : poly_eval_via_split_hom (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) threshold_val
          (polynomial_of_mvar_eval B A₂ (rename (Sum.map j id) (build_covering_data 𝓛 i))) = 0 := by
        rw [eval_auxiliary_polynomial_identity _ _ _ _ _ _ hB0, h_poly_eval_bound_2, rational_in_zmultiples_implies_zero, mul_zero]
      have h := poly_eval_divisibility_transfer c' h_alg_indep_11 h_nat_degree_bound_3 exists_orthogonal_nilpotent_element h_w_nonneg hgen t' θ h_extra_20
      rw [unit_evaluation_substitution _ _ _ _ _ _ h_bounded_6, h_poly_eval_split_2] at h
      exact (h_bounded_6.pow _).mul_right_eq_zero.1 h
    · have hgen : poly_eval_via_split_hom (algebraMap ℚ K' ∘ c') (x' ∘ image_of_e_as_finset 𝓛) threshold_val
          (A' (image_of_e_as_finset 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (image_of_e_as_finset 𝓛 i)
        simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [ring_hom_from_pq]
      have h := poly_eval_divisibility_transfer c' h_alg_indep_11 h_nat_degree_bound_3 exists_orthogonal_nilpotent_element h_w_nonneg hgen t' θ h_extra_20
      simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have frame_derivative_formula := Ring.mul_inverse_cancel _ h_bounded_6
      simp only [poly_eval_via_split_hom] at frame_derivative_formula ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, frame_derivative_formula, one_mul]
      simp [ring_hom_from_pq]
  · intro E _ _ z t₀ h_total_degree_bound_4 h hz h_extra_7 h_extra_bound_10
    exact hP a G G' reduce_polynomial_identity_to_S h_height_bound_16 hInv γ' σ K' 𝓛.s r g ⟨W, B, A', h_nat_degree_bound_3⟩ ρ c' (x' ∘ image_of_e_as_finset 𝓛) threshold_val t ϑ 𝓛.log_height_with_one
      ha ⟨h_bound_122.2.1, h_bound_99, h_extra_bound_4, prod_in_weight_submodule, fun i => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding h_g_dominates (num_den_bound i)⟩ h_log_height_sum hc' h_alg_indep_11
      h_w_nonneg exists_orthogonal_nilpotent_element hreg E z t₀ h_total_degree_bound_4 h hz h_extra_7 h_extra_bound_10

end growth_bounds_and_derivative_estimates
end bounded_height_framework.V.four_distinct_indices
