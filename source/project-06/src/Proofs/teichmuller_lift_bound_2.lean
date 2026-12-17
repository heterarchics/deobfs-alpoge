module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.fast_growing_iterate_bounds
public import Proofs.witt_vector_ghost_component

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.reduction_step_mod_p

private theorem iterated_exponential_bound_on_growth_function {G G' : ℕ → ℕ} (hL : Lift G G') {n k g : ℕ} (hn : n ≤ g) (hk : k ≤ g) :
    n * k + 2 + g ≤ G' g := by
  have hG := hL.1
  have h_norm_lower : n ≤ G^[0] g := hn
  have k_le_iterate : k ≤ G^[0] g := hk
  have h1 : n * k ≤ G^[1] g := hG.entropy_subadditive h_norm_lower k_le_iterate
  have h2 : 2 ≤ G^[1] g := by
    have := hG.g_lower_bound_linear g
    simp only [Function.iterate_one]
    omega
  have h3 : g ≤ G^[1] g := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g
  exact hL.le (hG.c_plus_8_le_C (hG.c_plus_8_le_C h1 h2) (hG.up h3 (by norm_num))) (by norm_num)

open Classical in
theorem conditional_lift_preserves_witt_specialization : conditional_lift_preserves_property_k_teichmuller_lift_construction_2 := by
  intro iterated_exp_properties_hold G G' hL bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_product_bound _ p _ c' c hc m Q A R h
    h0 he scaled_eval_bound_2 h_coeff_bounded_2 τ s s' hs hτ k'' hk''
  have hg := (bound (Option γ) (independent_pair_structure (σ ⊕ ν) φ) cof g h_product_bound).1
  replace hk'' : n * k + 2 + g ≤ k'' := (iterated_exponential_bound_on_growth_function hL (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, pullback_pos_def_instance, h_eval_lift_zero⟩ := iterated_exp_properties_hold p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' hR' using fun i f => h_eval_lift_zero k (R i f) hn ((h_coeff_bounded_2 i).2 f).1
  choose A' hA' using fun i => h_eval_lift_zero k (A i) hn (h_coeff_bounded_2 i).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_pull_in_set : ∀ i f b, pull p _ n (option_sum_injection (ι := σ ⊕ ν) b f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (pullback_pos_def_instance _ (option_sum_injection_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hR' i f).1)
  have h_sum_bound_15 : ∀ i j b, witt_poly_sum_with_pull p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_pull_in_set i f b)
  have h_pull : ∀ i f, pull p _ n (option_sum_injection (ι := σ ⊕ ν) true f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (pullback_pos_def_instance _ (option_sum_injection_injective true f)).1 τ _ _ (ball_weight_bound (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
      (x : tree_truncation_data p (independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ) S),
      (witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_special_term p _ n (R' i) -
        witt_vector_coefficient_power p _ n (.inl (.inr (.inr 0))) * witt_poly_combined_term p _ n (R' i)) = 0) ∧
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p _ n (β := germ_implicit_function ζ φ) (specialize c' den) *
          map_stab p _ _ (rename (fun s => Sum.inl (independent_pair_structure.embed_option_sigma s)) (homogenize_witt_vector_ghost_component_ball_bounds e h)) -
        ∑ i, pull p _ n Sum.inl (witt_poly_coefficient_pullback p _ n c' cof (A' i)) * witt_poly_special_term p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    simp only [specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g) with imag_lower_bound
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) with hcc
    have hden : IsUnit (ring_hom_from_pq cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨left_inv_2, h_norm_inv_eq_one⟩ := hN.exists_left_inv
    have h_unit_eq_one : left_inv_2 * x (.inl (.inl none)) = 1 := h_norm_inv_eq_one
    set t : σ ⊕ ν → WittVector p S := fun l => left_inv_2 * x (.inl (.inl (some l))) with h_t_def_2
    have h_sum_bound_13 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_unit_eq_one
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -ring_hom_from_pq cc t (𝒜.W.coeff 0) with witt_vector_def
    have hΘ : poly_eval_via_split_hom cc t Θ 𝒜.W = 0 := by
      rw [poly_eval_via_split_hom, 𝒜.monic.eq_X_add_C hW]
      simp [witt_vector_def]
    obtain ⟨hunit, fiber_product_construction, h_aeval_eq_zero⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_sum_bound_13 ht hΘ
    obtain ⟨-, -, hD, hB, norm_sq_eq_2, -, -⟩ := hunit.1 hden
    obtain ⟨hz, fourier_parity⟩ := (h_aeval_eq_zero hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz fourier_parity fiber_product_construction norm_sq_eq_2
    obtain ⟨h_derivation, witt_vector_unit_2⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) =
        witt_frobenius_coeff_map p n S (h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((h_coeff_bounded_2 i).2 f).2 S t Θ _ _ (witt_vector_unit_zeroth_coeff_nonzero hD) hΘ
        (fun j => mul_assoc_of_left_inverse witt_vector_unit_2 _) (mul_assoc_of_left_inverse witt_vector_unit_2 _)
    have aeval_eq_2 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (independent_pair_structure.mk_n_pair f b)) * (h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination h_derivation * hz f b j - x (.inr (some (f, b, j))) * witt_vector_unit_2
    have mul_inv_cancel_3 : ∀ i f b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) =
        witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(pullback_pos_def_instance _ (option_sum_injection_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ option_sum_injection b f) _ (witt_vector_unit_zeroth_coeff_nonzero (norm_sq_eq_2 f b)) (fun j => aeval_eq_2 f b j)
    have hd : witt_frobenius_coeff_map p n S h_derivation * witt_frobenius_coeff_map p n S (ring_hom_from_pq cc t 𝒜.D) = 1 := by
      rw [← map_mul, witt_vector_unit_2, map_one]
    have weighted_summable_submodule : ∀ i f b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) *
        witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) = witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cc t 𝒜.D) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [mul_inv_cancel_3, hQ i f, map_mul]
      linear_combination -(witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
        witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f))) *
          ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
        witt_frobenius_coeff_map p n S (weighted_sum_expression_number_field_p_adic_transfer (n * k) (x ∘ Sum.inl) (ring_hom_from_pq cc t 𝒜.D) (fun f => poly_eval_via_split_hom cc t Θ (𝒜.β f)) j b) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [weighted_sum_expression_number_field_p_adic_transfer, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f'))) * weighted_summable_submodule i f b
    have H_product_rule : ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (witt_frobenius_coeff_map p n S)).ne_zero
    have hj_bound := congrArg (witt_frobenius_coeff_map p n S) fourier_parity
    have fiber_product_exists := congrArg (witt_frobenius_coeff_map p n S) fiber_product_construction
    simp only [map_mul, map_add, map_pow, map_prod] at hj_bound fiber_product_exists
    have h_forall_alg : ∀ i (j : Fin 4) b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_sum_with_pull p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) := fun i j b => by
      simp only [witt_poly_sum_with_pull, map_sum, map_mul, ev_ghost_component hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, witt_poly_special_term, witt_poly_combined_term, map_mul, map_add, map_mul, h_forall_alg, h_forall_alg, ev_ghost_component hn,
        ev_ghost_component hn, ev_ghost_component hn]
      refine (mul_left_inj' H_product_rule).1 ?_
      rw [zero_mul]
      linear_combination witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * witt_frobenius_coeff_map p n S (x (.inr none)) * hL i 2 true +
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) * hj_bound
    ·
      have ev_witt_denom_eq : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p _ n (β := germ_implicit_function ζ φ) (specialize c' den)) =
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) den) := by
        rw [witt_denominator_power, map_pow, eval_commutes_with_reindex hn Sum.inl, specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds]
        rfl
      have b_is_homogeneous := eval_witt_poly_eq_aeval (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn (fun l => t (.inl l)) h
      have eval_independent_pair : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ => n) x
          (map_stab p _ _ (rename (fun s => Sum.inl (independent_pair_structure.embed_option_sigma s)) (homogenize_witt_vector_ghost_component_ball_bounds e h))) =
          witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [eval_witt_poly_eq_aeval hn, aeval_rename, aeval_homogenize_witt_vector_ghost_component_ball_bounds he _ (fun l => witt_frobenius_coeff_map p n S (t (.inl l))) (fun l => by
          show witt_frobenius_coeff_map p n S (x (.inl (.inl (some (.inl l))))) =
            witt_frobenius_coeff_map p n S (x (.inl (.inl none))) * witt_frobenius_coeff_map p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← b_is_homogeneous, scaled_eval_bound_2, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n Sum.inl (witt_poly_coefficient_pullback p _ n c' cof (A' i))) =
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * (witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(pullback_pos_def_instance _ Sum.inl_injective).2.2.1, witt_poly_coefficient_pullback, map_mul, map_pow,
          eval_commutes_with_reindex hn (fun a => a), (pullback_pos_def_instance _ injective_witt_vector_ghost_component_ball_bounds).2.2.1, specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ independent_pair_structure.embed_option_sigma) (fun l => t (.inl l)) (witt_vector_unit_zeroth_coeff_nonzero hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, ev_witt_denom_eq, eval_independent_pair, map_sum]
      simp only [map_mul, hAv, witt_poly_special_term, ev_ghost_component hn, h_forall_alg]
      refine (mul_left_inj' H_product_rule).1 ?_
      rw [zero_mul]
      have hs : (∑ i, witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * (witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) * (witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection true f) (R' i f)))) *
            ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * witt_frobenius_coeff_map p n S (weighted_sum_expression_number_field_p_adic_transfer (n * k) (x ∘ Sum.inl)
              (ring_hom_from_pq cc t 𝒜.D) (fun f => poly_eval_via_split_hom cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i)) * fiber_product_exists - hs
  refine ⟨m, fun i => witt_poly_special_term p _ n (R' i), fun i => witt_poly_combined_term p _ n (R' i),
    fun i => witt_poly_coefficient_pullback p _ n c' cof (A' i), homogenize_witt_vector_ghost_component_ball_bounds e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_nonzero_witt_vector_ghost_component_ball_bounds he h0, homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds he,
    rational_function_vanishes fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_weighted_ball hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ball_radius_monotone (ghost_component_in_weighted_ball hn τ _) (hτ f).2.1) (h_pull i f))) (le_of_eq ?_)
    ring
  · exact ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_sum_bound_15 i 2 true)) (by linarith)
  · exact add_mem (ball_radius_monotone (h_sum_bound_15 i 3 false) (by linarith))
      (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_sum_bound_15 i 2 true)) (by linarith))
  · refine ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_coeff_power_in_ball hn _)
      ((pullback_pos_def_instance _ injective_witt_vector_ghost_component_ball_bounds).1 1 _ _ (by rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hA' i).1))) ?_
    have := hg (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by exact_mod_cast this
    linarith
  · exact rational_function_vanishes fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
