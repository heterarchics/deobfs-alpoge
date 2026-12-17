import Proofs.schanuel_height_growth
import Proofs.mvar_eval_subst_commute
import Proofs.growth_derivative_bounds

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework_2.V.four_distinct_indices.polynomial_eval_vanishing_transfer bounded_height_framework_2.V.four_distinct_indices.growth_bounds_and_derivative_estimates
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data conductor_sum)
open Fintype (card)

namespace gl_final_implication

theorem eval_rename_sum_inl {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c t (rename (Sum.map Sum.inl id) q) = ring_hom_from_pq (c ∘ Sum.inl) t q := by
  simp only [ring_hom_from_pq, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem eval_poly_rename_sum_inl {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = poly_eval_via_split_hom (c ∘ Sum.inl) t θ P := by
  have h : (ring_hom_from_pq c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      ring_hom_from_pq (c ∘ Sum.inl) t :=
    RingHom.ext fun q => eval_rename_sum_inl c t q
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_map, h]

theorem degree_bound_preserved_under_rename_polynomial {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : bounded_univariate_poly_of_mv n P) : bounded_univariate_poly_of_mv n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact polynomial_l1_norm_height.height_rename_height_degree_bounds_2 (h.2 k) f⟩

theorem height_bound_exists_jacobian_nonzero_bounds {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') (hr : r ≤ r') : height_bound_exists_diophantine_approximation_framework_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem size_monotone_inductive_step_arithmetic {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.size_bound_class ρ n) (hn : n ≤ n') : 𝒮.size_bound_class ρ n' :=
  ⟨h.1.trans hn, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h.2.1 hn, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h.2.2.1 hn, fun l => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (h.2.2.2.1 l) hn,
    fun i => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hn (h.2.2.2.2 i)⟩

theorem iterate_growth_lower_bound_rename_evaluation_and_iterate_growth {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact growth_lower_bound_growth_bounds_and_derivative_estimates hG _

theorem iterate_grows_monotone {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [iterate_growth_lower_bound_rename_evaluation_and_iterate_growth hG g n]) h

theorem iterate_G_mul_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := iterate_grows_monotone hG g hi
  have h2 := iterate_grows_monotone hG g hj
  have h3 := iterate_growth_lower_bound_rename_evaluation_and_iterate_growth hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem real_inequality_pqh_le_uhk {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end gl_final_implication

open gl_final_implication

theorem main_result_schanuel_height_main : main_theorem_hypotheses_schanuel_height_main := by
  intro g_not_in_ideal h_intro_110 h_s_eq_2 hV left_kernel_of_one_minus_eps hS h_main_16 h_intro_param h_intro_116 hr_applied a G G' reduce_polynomial_identity_to_S h_height_bound_16 _ symplectic_faithful hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize h_extra_37 t
  have hG := reduce_polynomial_identity_to_S.1
  let z₀ : bounded_height_framework_2.V.pointed_stalk_hom F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have complex_sign_to_zmod2 : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [bounded_height_framework_2.V.pointed_stalk_hom.val, z₀]
  have het := left_kernel_of_one_minus_eps F σ r 𝓛 c₀ x V A h_extra_37
  obtain ⟨K', _, _, x', z', -, hF, hx', house_zero_eq_zero_house_function_and_theta_polynomials, hind, -⟩ := hr_applied F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (image_of_e_as_finset 𝓛)) (rho_def 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [complex_sign_to_zmod2]; exact het)
  set T := Finset.univ.map (image_of_e_as_finset 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [bounded_height_framework_2.V.pointed_stalk_hom.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [bounded_height_framework_2.V.pointed_stalk_hom.val, z₀] using this
  let bounding_function_computation_height_and_lattice_definitions : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have h_coeff_bounded : ∀ q, z'.φ (bounding_function_computation_height_and_lattice_definitions q) = q := fun q => by rw [hφ]; exact (hq q).2
  have jacobian_bound : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst c₀ (rho_def 𝓛 i)) x' := by
    refine h_intro_110 F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (bounding_function_computation_height_and_lattice_definitions ∘ c₀) (fun k => rfl) (fun k => h_coeff_bounded _) T (rho_def 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← specialization_transfer_def.eval_mvar_subst_commute_algebraMap]
    exact house_zero_eq_zero_house_function_and_theta_polynomials i hi
  have h_alg_indep_8 : AlgebraicIndependent F (x' ∘ image_of_e_as_finset 𝓛) :=
    hind.comp (fun j => ⟨image_of_e_as_finset 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (image_of_e_as_finset 𝓛).injective (congrArg Subtype.val h))
  have h_aeval_eq_zero : ∀ i, bounded_height_number_field_conditions g (rho_def 𝓛 i) := by
    rintro (i | i)
    · exact polynomial_l1_norm_height.height_rename_height_degree_bounds_2 (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', h_bound_126, hθ, h_bound_108, h_extra_bound_3, prod_in_weight_submodule, h_nat_degree_bound_3, hgen⟩ := symplectic_faithful g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (image_of_e_as_finset 𝓛) (rho_def 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_aeval_eq_zero jacobian_bound h_alg_indep_8
  obtain ⟨h_w_nonneg, exists_orthogonal_nilpotent_element, hB0, hAx⟩ := hgen
  set threshold_val := ring_hom_from_pq (algebraMap F K' ∘ c') x' θ with h_eval_split_def
  have h_log_height_sum : 1 ≤ conductor_sum c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => height_bound_framework_2.recursive_height_bound_chain.polynomial_coefficient_bounds_2.ht_nonneg_height_degree_bounds_3 (c₀ k)
    simp only [conductor_sum]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * conductor_sum c₀ := h_bound_126.2.2
  have h_g_dominates : g ≤ G g := by nlinarith [growth_lower_bound_growth_bounds_and_derivative_estimates hG g]
  have h_one_minus_nonzero : 1 ≤ G g := by nlinarith [growth_lower_bound_growth_bounds_and_derivative_estimates hG g]
  have hH : 1 ≤ (G g : ℝ) * conductor_sum c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast h_one_minus_nonzero
    nlinarith
  obtain ⟨δ, _, d, W₁, witness_component, hδ, h_delta_bound_4, hd, h_bound_135, obtain_component_5, over_field⟩ := h_main_16 a G hG h_height_bound_16 hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ image_of_e_as_finset 𝓛) threshold_val W (G g * conductor_sum c₀) hsa h_bound_126.2.1 h_nat_degree_bound_3 h_bound_108 hH hc' h_alg_indep_8 h_w_nonneg exists_orthogonal_nilpotent_element
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with h_constant_bound
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have h_eval_split_eq : ring_hom_from_pq (algebraMap F K' ∘ c'') x' θ₁ = threshold_val := by
    rw [hθ₁, eval_rename_sum_inl]; rfl
  have poly_eval_nonzero : poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val B₁ ≠ 0 := by
    rw [hB₁, eval_poly_rename_sum_inl]; exact hB0
  have h_poly_eval_eq : ∀ l, poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val B₁ * x' l =
      poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val (A₁ l) := fun l => by
    rw [hB₁, hA₁, eval_poly_rename_sum_inl, eval_poly_rename_sum_inl]; exact hAx l
  set ϑ : F := ring_hom_from_pq c'' x θ₁ with h_threshold_pos
  let combined_param : γ' ⊕ δ → z'.A := fun k => bounding_function_computation_height_and_lattice_definitions (c'' k)
  let eval_split_result : z'.A := ring_hom_from_pq combined_param xA θ₁
  have hsub : ∀ P, ((poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P : z'.A) : K') =
      poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val P := fun P => by
    have h1 := map_aeval_poly_commutes z'.A.subtype combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P
    have h2 := aeval_map_eval z'.A.subtype combined_param xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← h_eval_split_eq]; rfl
  have hermitian_matrix_eq : z'.φ ∘ combined_param = c'' := funext fun k => h_coeff_bounded _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P) = poly_eval_via_split_hom c'' t ϑ P := fun P => by
    rw [map_aeval_poly_commutes, aeval_map_eval, hermitian_matrix_eq, ← Function.comp_assoc, hxφ]; rfl
  have h_eval_zero_6 : ∀ P, poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val P = 0 → poly_eval_via_split_hom c'' t ϑ P = 0 := by
    intro P h
    have : poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hb_ne_zero : ∀ l, poly_eval_via_split_hom c'' t ϑ B₁ * x l = poly_eval_via_split_hom c'' t ϑ (A₁ l) := fun l => by
    have : poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result B₁ * xA l = poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact h_poly_eval_eq l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_poly_eval_zero : poly_eval_via_split_hom c'' t ϑ W₁ = 0 := h_eval_zero_6 W₁ h_bound_135
  have eval_split_vars_eq : ∀ q, ((ring_hom_from_pq combined_param (xA ∘ image_of_e_as_finset 𝓛) q : z'.A) : K') = ring_hom_from_pq (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, aeval_map_eval]; rfl
  have eval_split_vars_eq_2 : ∀ q, z'.φ (ring_hom_from_pq combined_param (xA ∘ image_of_e_as_finset 𝓛) q) = ring_hom_from_pq c'' t q := fun q => by
    rw [aeval_map_eval, hermitian_matrix_eq, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := iterate_grows_monotone hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := iterate_growth_lower_bound_rename_evaluation_and_iterate_growth hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have card_bound_x : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := h_bound_126.2.1
    nlinarith
  have h_card_mul_le : ∀ k, ht (c'' k) ≤ G^[5] g * conductor_sum c₀ := by
    have h_pow_le_3 : G g ≤ G^[5] g := iterate_grows_monotone hG g (i := 1) (j := 5) (by norm_num)
    have h_iterate_product_bound : G^[3] (G g) * G g ≤ G^[5] g := iterate_G_mul_bound hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * conductor_sum c₀ := hc' k
        _ ≤ G^[5] g * conductor_sum c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_pow_le_3) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * conductor_sum c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * conductor_sum c₀ := by push_cast; ring
        _ ≤ G^[5] g * conductor_sum c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_iterate_product_bound) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * conductor_sum c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * conductor_sum c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => h_card_mul_le k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast card_bound_x
    have h0 : (0 : ℝ) ≤ G^[5] g * conductor_sum c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have h_sub_ne_zero : G^[9] g ≤ G' g := reduce_polynomial_identity_to_S.2 g
  have iterate_monotone_x : G^[7] g ≤ G^[9] g := iterate_grows_monotone hG g (by norm_num)
  have hrel : ∀ b, bounded_univariate_poly_of_mv (2 * G (G g)) b → poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val b ≠ 0 →
      poly_eval_via_split_hom c'' t ϑ b = 0 → height_bound_exists_diophantine_approximation_framework_2 (G' g) (G' g * conductor_sum c₀) t := by
    intro b hb' kernel_nonzero hz
    obtain ⟨q, b'', hqb, -, zero_character_bounded_denominator, h_approx_3⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ threshold_val W₁ b witness_component
      (poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h_delta_bound_4 (by omega)) hb' h_bound_135 obtain_component_5 kernel_nonzero
    have hqt : ring_hom_from_pq c'' t q = 0 := by
      have e1 : ring_hom_from_pq combined_param (xA ∘ image_of_e_as_finset 𝓛) q = poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result b'' * poly_eval_via_split_hom combined_param (xA ∘ image_of_e_as_finset 𝓛) eval_split_result b :=
        Subtype.ext (by push_cast; rw [eval_split_vars_eq, hsub, hsub]; exact h_approx_3)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, eval_split_vars_eq_2] at e2
    have hR := h_s_eq_2 G h_height_bound_16 F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ image_of_e_as_finset 𝓛) q t hqb zero_character_bounded_denominator hqt
    have h_n_ge_four : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have filtration_weight : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 h_n_ge_four
    have h_iterate_product_bound_2 : G^[3] g * G^[5] g ≤ G^[6] g := iterate_G_mul_bound hG g (by norm_num) (by norm_num)
    have h_pow_le_pow_2 : G^[5] g ≤ G^[6] g := iterate_grows_monotone hG g (by norm_num)
    have h_iterate_growth : (G^[6] g + 2) ^ 2 ≤ G^[7] g := iterate_growth_lower_bound_rename_evaluation_and_iterate_growth hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine height_bound_exists_jacobian_nonzero_bounds hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := iterate_grows_monotone hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * conductor_sum c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * conductor_sum c₀ := by push_cast; ring
        _ ≤ G' g * conductor_sum c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have h_degree_bound_31 : bounded_univariate_poly_of_mv (G g) B₁ := degree_bound_preserved_under_rename_polynomial _ h_extra_bound_3
  have degree_bounds : ∀ l, bounded_univariate_poly_of_mv (G g) (A₁ l) := fun l => degree_bound_preserved_under_rename_polynomial _ (prod_in_weight_submodule l)
  by_cases h_fiber_eq : poly_eval_via_split_hom c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h_degree_bound_31 (by omega)) poly_eval_nonzero h_fiber_eq)
  by_cases h_final_6 : poly_eval_via_split_hom c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (derivative_doubles_bound h_delta_bound_4) (nonvanishing_derivative_under_seminormative_condition _ _ _ witness_component h_bound_135 obtain_component_5) h_final_6)
  right
  have hypothesis_name : structure_submodule_embedding_data.coeff_in_W_of_sum_mem ⟨W₁, B₁, A₁, witness_component⟩ c'' t ϑ = x :=
    funext fun l => by rw [structure_submodule_embedding_data.coeff_in_W_of_sum_mem, ← hb_ne_zero l, mul_div_cancel_left₀ _ h_fiber_eq]
  have num_den_bound : ∀ i, bounded_height_number_field_conditions g (ρ i) := fun i => injective_rename_preserves_bound_growth_bounds_and_derivative_estimates Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : structure_submodule_embedding_data.analytic_extension_into_cone ⟨W₁, B₁, A₁, witness_component⟩ c'' t ϑ := ⟨h_poly_eval_zero, h_final_6, fun l => by rw [hypothesis_name]; exact h_extra_37.ne_zero l⟩
  have h_aeval_zero_17 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := house_zero_eq_zero_house_function_and_theta_polynomials (.inr i) (by simp [hT, image_of_e_as_finset])
    simpa [rho_def, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := iterate_grows_monotone hG g (i := 1) (j := 3) (by norm_num)
  have h_size_param_2 : structure_submodule_embedding_data.size_bound_class ⟨W₁, B₁, A₁, witness_component⟩ ρ (G^[3] g) :=
    ⟨card_bound_x, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h_delta_bound_4 (by omega), poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h_degree_bound_31 h1, fun l => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (degree_bounds l) h1,
      fun i => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (by omega) (num_den_bound i)⟩
  have h3 : G^[3] g ≤ G' g := (iterate_grows_monotone hG g (by norm_num)).trans h_sub_ne_zero
  have h5 : G^[5] g ≤ G' g := (iterate_grows_monotone hG g (by norm_num)).trans h_sub_ne_zero
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, witness_component⟩, c'', ϑ, size_monotone_inductive_step_arithmetic h_size_param_2 h3, fun k => (h_card_mul_le k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, witness_component⟩ ρ c'' 𝓛.e x' threshold_val h_alg_indep_8 obtain_component_5 h_bound_135 poly_eval_nonzero h_poly_eval_eq h_aeval_zero_17, hreg, hypothesis_name,
    ⟨θ₁, 1, polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (h1.trans h3) (polynomial_l1_norm_height.height_rename_height_degree_bounds_2 hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, ring_hom_from_pq, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, witness_component⟩ c'' (Sum.inl ∘ j) ϑ h_bound_126.1 h_extra_37 hreg hypothesis_name ?_
    intro S _ _ t' θ' h_extra_17 h_bounded_6
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have h_poly_eval_bound_3 : (fun l => poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val (A₂ l) /
        poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C] at poly_eval_nonzero ⊢
        rw [mul_div_cancel_left₀ _ poly_eval_nonzero]; simp [ring_hom_from_pq]
      · simp only [A₂, Sum.elim_inr]; rw [← h_poly_eval_eq l, mul_div_cancel_left₀ _ poly_eval_nonzero]
    have h_poly_eval_split_2 : (fun l => poly_eval_via_split_hom (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (poly_eval_via_split_hom (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => poly_eval_via_split_hom (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (poly_eval_via_split_hom (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have ratio_le_sum_cross := Ring.mul_inverse_cancel _ h_bounded_6
        simp only [A₂, Sum.elim_inl, poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C] at ratio_le_sum_cross ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, ratio_le_sum_cross, mul_one]; simp [ring_hom_from_pq]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (image_of_e_as_finset 𝓛)
      · exact Or.inr hi
      left
      have h_mem_subring : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have rational_in_zmultiples_implies_zero : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (rho_def 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← h_bound_126.1]
          · rfl
        rw [heq]; exact house_zero_eq_zero_house_function_and_theta_polynomials i h_mem_subring
      have hgen : poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val
          (polynomial_of_mvar_eval B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (rho_def 𝓛 i))) = 0 := by
        rw [eval_auxiliary_polynomial_identity _ _ _ _ _ _ poly_eval_nonzero, h_poly_eval_bound_3, rational_in_zmultiples_implies_zero, mul_zero]
      have h := g_not_in_ideal F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ image_of_e_as_finset 𝓛) threshold_val W₁ _ h_alg_indep_8 witness_component obtain_component_5 h_bound_135 hgen t' θ' h_extra_17
      rw [unit_evaluation_substitution _ _ _ _ _ _ h_bounded_6, h_poly_eval_split_2] at h
      exact (h_bounded_6.pow _).mul_right_eq_zero.1 h
    · have hgen : poly_eval_via_split_hom (algebraMap F K' ∘ c'') (x' ∘ image_of_e_as_finset 𝓛) threshold_val
          (A₁ (image_of_e_as_finset 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := h_poly_eval_eq (image_of_e_as_finset 𝓛 i)
        simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [ring_hom_from_pq]
      have h := g_not_in_ideal F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ image_of_e_as_finset 𝓛) threshold_val W₁ _ h_alg_indep_8 witness_component obtain_component_5 h_bound_135 hgen t' θ' h_extra_17
      simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have ratio_le_sum_cross := Ring.mul_inverse_cancel _ h_bounded_6
      simp only [poly_eval_via_split_hom] at ratio_le_sum_cross ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, ratio_le_sum_cross, one_mul]
      simp [ring_hom_from_pq]
  ·
    intro E _ _ z t₀ h_total_degree_bound_6 h hz h_extra_8 h_extra_bound_8
    have h_height_lower_bound_2 : 1 ≤ (G^[5] g : ℝ) * conductor_sum c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_one_minus_nonzero.trans (iterate_grows_monotone hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases h_intro_116 g_not_in_ideal a G hG (h_intro_param g_not_in_ideal a G hG hInv h_height_bound_16) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, witness_component⟩ ρ c'' t ϑ
        (G^[5] g * conductor_sum c₀) K' (x' ∘ image_of_e_as_finset 𝓛) threshold_val ha h_size_param_2 h_height_lower_bound_2 h_card_mul_le hreg h_alg_indep_8 h_bound_135 over_field E z t₀ h_total_degree_bound_6 h hz h_extra_8
        h_extra_bound_8 with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have iterate_product_le : G^[7] g * G^[5] g ≤ G^[8] g := iterate_G_mul_bound hG g (by norm_num) (by norm_num)
      have h_iterate_mono : G^[8] g ≤ G^[9] g := iterate_grows_monotone hG g (by norm_num)
      refine height_bound_exists_jacobian_nonzero_bounds hR (by rw [h7]; omega) ?_
      rw [h7]
      have h_snd_bound : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_one_minus_nonzero.trans (iterate_grows_monotone hG g (i := 1) (j := 5) (by norm_num))
      have h_iterate_bound_20 : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast iterate_product_le.trans (h_iterate_mono.trans h_sub_ne_zero)
      exact real_inequality_pqh_le_uhk (Nat.cast_nonneg _) h_snd_bound h_iterate_bound_20 h_log_height_sum (abs_nonneg h)
    · exact Or.inr hR

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
