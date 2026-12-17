import Proofs.homogeneous_decomposition_height
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition
open Fintype (card)

open homogeneous_decomposition_height in
theorem main_result_10 : schanuel_consequence_from_transfer := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_int_structure hind hx0
    hnd eval_nonzero exists_orthogonal_nilpotent_element h_orthogonal hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x θ with h_threshold_pos
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, transition_matrix_existence, abs_k_bound, transfer_prop_a⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := derivative_nonzero_at_root c' t ϑ h_int_structure eval_nonzero exists_orthogonal_nilpotent_element
  let N₁ := 10 * (g + 1) ^ 2
  let bounded_height_ratio : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, main_estimates_and_descent N₁ b₁ ∧
    main_estimates_and_descent N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have house_one_le_one_house_function_and_theta_polynomials : ∀ N, main_estimates_and_descent N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, main_estimates_and_descent N₁ p → bounded_height_ratio (ev p) := fun p hp => ⟨p, 1, hp, house_one_le_one_house_function_and_theta_polynomials N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = polynomial_eval_via_hom c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_option_equiv_left_eq_eval c' t ϑ B)
  have h_bounded_height_3 : main_estimates_and_descent N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound (option_equiv_left_preserves_height hB) g)
  have coefficients_realizable_as_mvpolynomials : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent g Q → ∃ b, main_estimates_and_descent N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := auxiliary_map_height_and_evaluation c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have beta_ne_zero : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_orthogonal
  have fraction_ring_emb : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent g Q → bounded_height_ratio (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := coefficients_realizable_as_mvpolynomials Q hQ
    exact ⟨b, _, hb, h_bounded_height_3, beta_ne_zero, hbe.symm⟩
  have hinv : ∀ y, bounded_height_ratio y → y ≠ 0 → bounded_height_ratio y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let saturation_connectedness_transfer : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_matrix_eq_3 : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x saturation_connectedness_transfer = ∏ i, t i := by simp [saturation_connectedness_transfer, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (num f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (den f)) ∪ Finset.univ.image
        fun f =>
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), polynomial_eval_via_hom c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ bounded_height_ratio y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (option_equiv_left_preserves_height (hA l)),
        height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (option_equiv_left_preserves_height hB), ?_, ?_⟩
      · exact (aeval_option_equiv_left_eq_eval c' t ϑ B).trans_ne h_orthogonal
      · exact (congrArg (· * x l) (aeval_option_equiv_left_eq_eval c' t ϑ B)).trans
          ((hBA l).trans (aeval_option_equiv_left_eq_eval c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, quadratic_form_real_part_nonnegativity, moller_character_formula⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := coefficients_realizable_as_mvpolynomials _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := coefficients_realizable_as_mvpolynomials _ hd
      refine ⟨div_ne_zero quadratic_form_real_part_nonnegativity moller_character_formula, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero beta_ne_zero moller_character_formula, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, fraction_ring_emb _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_matrix_eq_3]
      exact fraction_ring_emb saturation_connectedness_transfer (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by simp; omega)
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.prod_polynomial_norm_height_bounds Finset.univ _
              fun i _ => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _))
    · refine ⟨abs_k_bound, ?_⟩
      have := hconst (X none + C k) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable none)
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (by simpa using transfer_prop_a))))
      simpa [ev] using this
    · refine ⟨transition_matrix_existence, ?_⟩
      have := hconst (C k) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (g := 1) (by simpa using transfer_prop_a)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (option_equiv_left_preserves_height (derivative_height_bound_homogeneous_decomposition_height hW)))
      rwa [aeval_option_equiv_left_eq_eval] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ bounded_height_ratio y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have mem_union_left_2 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_card_bound_14 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_size_component : bounded_univariate_poly_of_mv N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), main_estimates_and_descent N₂ D ∧ main_estimates_and_descent N₂ P ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t D
          ≠ 0 ∧
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_divisor⟩ := homogeneous_decomposition_height.denominator_clearing_main_lemma inverse c' t ϑ h_int_structure h_size_component
        eval_nonzero exists_orthogonal_nilpotent_element h₁
        h₂ h0 hy
    exact ⟨D, P, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega) hD, hP, hD0, h_divisor⟩
  choose D P hD hP hD0 h_divisor using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_is_unit : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl, (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl)⁻¹}
  have h_finset_cover : ∀ y ∈ F, y ∈ F₀ ∨ y = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl ∨ y = (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have f_contains_f0 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_finset_cover y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_is_unit
    · exact inv_ne_zero h_is_unit
  have h_cont_inv : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_finset_cover y hy with h | rfl | rfl
    · exact f_contains_f0 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl) (b := (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have slope_eq_lambda : ∀ f : {y // y ∈ F}, ∃ p, main_estimates_and_descent N₃ p ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl * f.1 = ev p := by
    intro f
    rcases h_finset_cover f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ?_
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (hP _)
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves
                (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.prod_polynomial_norm_height_bounds _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_divisor, aeval_rename_some_eq_eval_g_lower_bound_identity_group, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ?_
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.prod_polynomial_norm_height_bounds Finset.univ _ fun f' _ => hD f')
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.prod_polynomial_norm_height_bounds Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_rename_some_eq_eval_g_lower_bound_identity_group, h, map_mul]
    · refine ⟨1, house_one_le_one_house_function_and_theta_polynomials N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_is_unit, map_one]
  choose h_choose_3 term_obqhma slope_eq_lambda using slope_eq_lambda
  have isderm_implies_vanishing : ∀ y ∈ F₁, y ∈ F := fun y hy => f_contains_f0 _ (mem_union_left_2 _ hy)
  have h_inv_in_f : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_cont_inv _ (isderm_implies_vanishing _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, isderm_implies_vanishing _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (num f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (den f), isderm_implies_vanishing _ (by simp [F₁])⟩
  let has_deriv_at_inverse : Ψ → Φ := fun f => ⟨(mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (den f))⁻¹, h_inv_in_f (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, isderm_implies_vanishing _ (by simp [F₁])⟩
  let property_B_monotone_in_R : Φ := ⟨ϑ + k, isderm_implies_vanishing _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, isderm_implies_vanishing _ (by simp [F₁])⟩
  let eval_sum_poly : Φ := ⟨(mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t dl)⁻¹, by simp [F]⟩
  let pointwise_eq_of_set_family : Φ := ⟨(polynomial_eval_via_hom c' t ϑ (Polynomial.derivative W))⁻¹, h_inv_in_f (by simp [F₁])⟩
  let 𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_choose_3 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_cont_inv f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      lattice_elem_from_scalars := fun _ => pt
      monic := ⟨h_int_structure, fun _ => Polynomial.monic_one⟩
      relfinrank_le_poly_degree := fun _ => Nat.zero_le _
      adjoin_single_finite_dim_le_degree := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' t 𝓜.dl * f.1 = polynomial_eval_via_hom c' t ϑ (𝓜.el f) := fun f =>
    (slope_eq_lambda f).trans (option_eval_eq_aeval_homogeneous_decomposition_height c' t ϑ (h_choose_3 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      ideal_vanishes_at_point_multivariate_polynomial_homogeneous (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) c'' → IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' T 𝓜.dl) →
          polynomial_eval_via_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' T 𝓜.dl * v' f = polynomial_eval_via_hom c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector c' t ϑ
          Subtype.val) H = 0 →
        aeval (multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_int_structure exists_orthogonal_nilpotent_element eval_nonzero hgen
      (fun f hf => evaluation_transfer_via_algebraic_independence c t hind c'' T hc hf) hu hΘ boolean_component_weight H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let boolean_formula : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hypothesis_name : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      ideal_vanishes_at_point_multivariate_polynomial_homogeneous (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) c'' → IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' T 𝓜.dl) →
          polynomial_eval_via_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' T 𝓜.dl * v' f = polynomial_eval_via_hom c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight i
    have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, co, t])
    simpa [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      ideal_vanishes_at_point_multivariate_polynomial_homogeneous (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) c'' → IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' T 𝓜.dl) →
          polynomial_eval_via_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' T 𝓜.dl * v' f = polynomial_eval_via_hom c'' T Θ (𝓜.el f)) →
      v' pointwise_eq_of_set_family * polynomial_eval_via_hom c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight
    have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some pointwise_eq_of_set_family)) * boolean_formula - 1) (by
      rw [map_sub, map_mul, map_one, aeval_polynomial_eval2_eq_eval, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, aeval_polynomial_eval2_eq_eval, aeval_X, sub_eq_zero] at h
  have abc_inequality_proved : root_system_properties_multivariate_polynomial_homogeneous 𝓜 (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ boolean_component_weight), fun f => ?_,
      hypothesis_name S c'' T Θ v' hc hu hΘ boolean_component_weight, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, pt])
      simpa [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, sub_eq_zero] using h
  have complete : existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) := by
    refine ⟨property_B_monotone_in_R, sa', eval_sum_poly, pointwise_eq_of_set_family, fun S _ c'' T Θ v' hc hu hΘ boolean_component_weight =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ boolean_component_weight⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
          (X (Sum.inr (some property_B_monotone_in_R)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, property_B_monotone_in_R, sa'])
      simpa [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some eval_sum_poly)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, aeval_rename_inl_eq_eval_homogeneous_decomposition_height, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_is_unit))
      rwa [map_sub, map_mul, map_one, aeval_rename_inl_eq_eval_homogeneous_decomposition_height, aeval_X, sub_eq_zero] at h
  have analyticity_hyp := parameter_lower_bound hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := analyticity_hyp b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (analyticity_hyp g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have im_lower_bound_relaxation : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have h_linear_map_2 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (linear_le_quadratic_bound g) ((analyticity_hyp g).trans (h12.trans (h23.trans im_lower_bound_relaxation)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := quadratic_product_le_quadratic_bound _
    exact e1.trans (e2.trans ((analyticity_hyp _).trans im_lower_bound_relaxation))
  have bounded : height_bound_main.height_bounded_system (G^[4] g) 𝓜 := by
    refine ⟨?_, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ((?_ : _ ≤ N₃).trans hN₃)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.prod_polynomial_norm_height_bounds Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega) (hW.2 j)⟩,
      fun f => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hN₃ (term_obqhma f)), fun _ =>
              height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨abc_inequality_proved, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_is_unit, eval_nonzero, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, boolean_component_weight⟩
  refine ⟨funext (hypothesis_name S c'' T Θ v' hc hu hΘ boolean_component_weight), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some (has_deriv_at_inverse f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_rename_via_coercion_eq_eval, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_rename_via_coercion_eq_eval, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_rename_via_coercion_eq_eval, aeval_rename_via_coercion_eq_eval, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_rename_via_coercion_eq_eval, aeval_rename_via_coercion_eq_eval, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (rename ρ h)
        (by rw [aeval_rename_via_coercion_eq_eval]; exact hh)
    rwa [aeval_rename_via_coercion_eq_eval] at h'

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
