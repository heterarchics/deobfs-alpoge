module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.witt_vector_ghost_component

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.V.number_field_p_adic_transfer.reduction_step_mod_p
open probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime]

open Classical in
private theorem witt_vector_evaluation_identity_teichmuller_lift_construction {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ independent_pair_structure (σ ⊕ ν) φ) ℤ}
    {num : non_indep_bounded_is_small ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : unit_criterion_property 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {Q A : Fin m → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n σ} {R : Fin m → φ → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ}
    {h : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (he : h.totalDegree ≤ e) (scaled_eval_bound : map_stab p _ _ h = ∑ i, A i * Q i)
    (height_with_unity_prepended : ∀ i f, 𝒜.witt_vector_height_bounds p n c f (Q i) (R i f)) (pullback_pos_def_instance : pullback_properties p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
    {R' : Fin m → φ → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Option ζ)} {A' : Fin m → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (Option ζ) S) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (Option σ) S) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ) S)
    (h0 : (witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_special_term p _ n (R' i) -
      witt_vector_coefficient_power p _ n (.inl (.inr (.inr 0))) * witt_poly_combined_term p _ n (R' i)) = 0) ∧
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p _ n (β := non_indep_bounded_is_small ζ φ) (specialize c' den) *
        map_stab p _ _ (rename (fun s => Sum.inl (independent_pair_structure.embed_option_sigma s)) (weighted_homogenize e h)) -
      ∑ i, pull p _ n Sum.inl (witt_poly_coefficient_pullback p _ n c' cof (A' i)) * witt_poly_special_term p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  simp only [specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g)
    with imag_lower_bound
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) with hcc
  have hden : IsUnit (ring_hom_from_pq cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨left_inv_2, h_norm_inv_eq_one⟩ := hN.exists_left_inv
  have h_unit_eq_one : left_inv_2 * x (.inl (.inl none)) = 1 := h_norm_inv_eq_one
  set t : σ ⊕ ν → WittVector p S := fun l => left_inv_2 * x (.inl (.inl (some l))) with h_t_def
  have h_sum_bound_7 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_unit_eq_one
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -ring_hom_from_pq cc t (𝒜.W.coeff 0) with witt_vector_def
  have hΘ : poly_eval_via_split_hom cc t Θ 𝒜.W = 0 := by
    rw [poly_eval_via_split_hom, 𝒜.monic.eq_X_add_C hW]
    simp [witt_vector_def]
  obtain ⟨hunit, fiber_product_construction, h_aeval_eq_zero⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_sum_bound_7 ht hΘ
  obtain ⟨-, -, hD, hB, norm_sq_eq_x, -, -⟩ := hunit.1 hden
  obtain ⟨hz, fourier_parity⟩ := (h_aeval_eq_zero hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz fourier_parity fiber_product_construction norm_sq_eq_x
  obtain ⟨h_derivation, witt_vector_unit_2⟩ := hD.exists_left_inv
  have hQ : ∀ i f, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) =
      witt_frobenius_coeff_map p n S (h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
    height_with_unity_prepended i f S t Θ _ _ (witt_vector_unit_zeroth_coeff_nonzero hD) hΘ
      (fun j => mul_assoc_of_left_inverse witt_vector_unit_2 _) (mul_assoc_of_left_inverse witt_vector_unit_2 _)
  have aeval_eq_3 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (independent_pair_structure.mk_n_pair f b)) * (h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination h_derivation * hz f b j - x (.inr (some (f, b, j))) * witt_vector_unit_2
  have mul_inv_cancel_3 : ∀ i f b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) =
      witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(pullback_pos_def_instance _ (option_sum_injection_injective b f)).2.2.1 S x]
    exact hR' i f S (x ∘ option_sum_injection b f) _ (witt_vector_unit_zeroth_coeff_nonzero (norm_sq_eq_x f b)) (fun j => aeval_eq_3 f b j)
  have hd : witt_frobenius_coeff_map p n S h_derivation * witt_frobenius_coeff_map p n S (ring_hom_from_pq cc t 𝒜.D) = 1 := by
    rw [← map_mul, witt_vector_unit_2, map_one]
  have weighted_summable_submodule : ∀ i f b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) *
      witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
        witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cc t 𝒜.D) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
    rw [mul_inv_cancel_3, hQ i f, map_mul]
    linear_combination -(witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
      witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f))) *
        ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
      witt_frobenius_coeff_map p n S (weighted_sum_expression_number_field_p_adic_transfer (n * k) (x ∘ Sum.inl) (ring_hom_from_pq cc t 𝒜.D)
          (fun f => poly_eval_via_split_hom cc t Θ (𝒜.β f)) j b) *
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
    simp only [weighted_sum_expression_number_field_p_adic_transfer, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f'))) * weighted_summable_submodule i f b
  have H_product_rule : ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (witt_frobenius_coeff_map p n S)).ne_zero
  have hj_bound := congrArg (witt_frobenius_coeff_map p n S) fourier_parity
  have fiber_product_exists := congrArg (witt_frobenius_coeff_map p n S) fiber_product_construction
  simp only [map_mul, map_add, map_pow, map_prod] at hj_bound fiber_product_exists
  have h_forall_alg : ∀ i (j : Fin 4) b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_sum_with_pull p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) := fun i j b => by
    simp only [witt_poly_sum_with_pull, map_sum, map_mul, ev_ghost_component hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, witt_poly_special_term, witt_poly_combined_term, map_mul, map_add, map_mul, h_forall_alg, h_forall_alg,
      ev_ghost_component hn, ev_ghost_component hn, ev_ghost_component hn]
    refine (mul_left_inj' H_product_rule).1 ?_
    rw [zero_mul]
    linear_combination witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * witt_frobenius_coeff_map p n S (x (.inr none)) * hL i 2 true +
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) * hj_bound
  ·
    have ev_witt_denom_eq : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p _ n (β := non_indep_bounded_is_small ζ φ) (specialize c' den)) =
        witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) den) := by
      rw [witt_denominator_power, map_pow, eval_commutes_with_reindex hn Sum.inl, specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds]
      rfl
    have b_is_homogeneous := ev_coeff_zero_pow (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn (fun l => t (.inl l)) h
    have eval_independent_pair : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ => n) x
        (map_stab p _ _ (rename (fun s => Sum.inl (independent_pair_structure.embed_option_sigma s)) (weighted_homogenize e h))) =
        witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
      rw [ev_coeff_zero_pow hn, aeval_rename,
        aeval_homogenize_preserved he _ (fun l => witt_frobenius_coeff_map p n S (t (.inl l))) (fun l => by
        change witt_frobenius_coeff_map p n S (x (.inl (.inl (some (.inl l))))) =
          witt_frobenius_coeff_map p n S (x (.inl (.inl none))) * witt_frobenius_coeff_map p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← b_is_homogeneous, scaled_eval_bound, map_sum]
      simp only [map_mul]
      rfl
    have hAv : ∀ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n Sum.inl (witt_poly_coefficient_pullback p _ n c' cof (A' i))) =
        witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) *
          (witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(pullback_pos_def_instance _ Sum.inl_injective).2.2.1, witt_poly_coefficient_pullback, map_mul, map_pow,
        eval_commutes_with_reindex hn (fun a => a), (pullback_pos_def_instance _ injective_witt_vector_ghost_component_ball_bounds).2.2.1,
        specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds,
        hA' i S ((x ∘ Sum.inl) ∘ independent_pair_structure.embed_option_sigma) (fun l => t (.inl l)) (witt_vector_unit_zeroth_coeff_nonzero hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, ev_witt_denom_eq, eval_independent_pair, map_sum]
    simp only [map_mul, hAv, witt_poly_special_term, ev_ghost_component hn, h_forall_alg]
    refine (mul_left_inj' H_product_rule).1 ?_
    rw [zero_mul]
    have hs : (∑ i, witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) *
          (witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) * (witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection true f) (R' i f)))) *
          ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
        witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
          witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * witt_frobenius_coeff_map p n S (weighted_sum_expression_number_field_p_adic_transfer (n * k) (x ∘ Sum.inl)
            (ring_hom_from_pq cc t 𝒜.D) (fun f => poly_eval_via_split_hom cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) *
        witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
        witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i)) * fiber_product_exists - hs

private theorem lift_growth_bound_teichmuller_lift_construction_5 {G G' : ℕ → ℕ} (hG : Lift G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b => calc
    b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    _ ≤ (b + 2) ^ (b + 2) := (Nat.pow_le_pow_left (by omega) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G b := hG.1.2 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
theorem conditional_lift_preserves_property_k_teichmuller_lift_construction_3 : conditional_lift_preserves_property_k_teichmuller_lift_construction_2 := by
  intro iterated_exp_properties_hold G G' hG bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_product_bound _
    p _ c' c hc m Q A R h h0 he scaled_eval_bound h_coeff_bounded τ s s' hs hτ k'' hk''
  have h_exists_6 := (bound (Option γ) (independent_pair_structure (σ ⊕ ν) φ) cof g h_product_bound).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (lift_growth_bound_teichmuller_lift_construction_5 hG (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, pullback_pos_def_instance, h_eval_lift_zero⟩ := iterated_exp_properties_hold p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' hR' using fun i f => h_eval_lift_zero k (R i f) hn ((h_coeff_bounded i).2 f).1
  choose A' hA' using fun i => h_eval_lift_zero k (A i) hn (h_coeff_bounded i).1
  have key := witt_vector_evaluation_identity_teichmuller_lift_construction hn hW hP hc he scaled_eval_bound (fun i f => ((h_coeff_bounded i).2 f).2) pullback_pos_def_instance
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_pull_in_set : ∀ i f b, pull p _ n (option_sum_injection (ι := σ ⊕ ν) b f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (pullback_pos_def_instance _ (option_sum_injection_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hR' i f).1)
  have h_sum_bound_9 : ∀ i j b, witt_poly_sum_with_pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_pull_in_set i f b)
  have h_pull : ∀ i f, pull p _ n (option_sum_injection (ι := σ ⊕ ν) true f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (pullback_pos_def_instance _ (option_sum_injection_injective true f)).1 τ _ _ (ball_weight_bound (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => witt_poly_special_term p _ n (R' i), fun i => witt_poly_combined_term p _ n (R' i),
    fun i => witt_poly_coefficient_pullback p _ n c' cof (A' i), weighted_homogenize e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_nonzero_witt_vector_ghost_component_ball_bounds he h0, homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds he,
    rational_function_vanishes fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_weighted_ball hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_monotone_in_upper_bound (ghost_component_in_weighted_ball hn τ _) (hτ f).2.1) (h_pull i f))) (le_of_eq ?_)
    ring
  · exact membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_sum_bound_9 i 2 true)) (by linarith)
  · exact add_mem (membership_monotone_in_upper_bound (h_sum_bound_9 i 3 false) (by linarith))
      (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_sum_bound_9 i 2 true)) (by linarith))
  · refine membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_coeff_ghost_bound hn _)
      ((pullback_pos_def_instance _ injective_witt_vector_ghost_component_ball_bounds).1 1 _ _ (by
        rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast h_exists_6 (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c'
    linarith
  · exact rational_function_vanishes fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
