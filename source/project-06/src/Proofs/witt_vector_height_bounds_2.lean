import Proofs.witt_vector_height_bounds_3
import Proofs.witt_vector_approximation_6
import Proofs.witt_vector_ghost_component_2
import Proofs.number_field_height_bounds
import Proofs.canonical_height_bounds
import Proofs.number_field_height_lemmas
import Proofs.graded_ideal_membership
import Proofs.witt_vector_filtration_properties
import Proofs.polynomial_divisibility_lift
import Proofs.basis_existence_property

noncomputable section
namespace bounded_height_framework.independent_pair_structure.bounded_model_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds Height
open V V.number_field_p_adic_transfer
open V.number_field_p_adic_transfer.reduction_step_mod_p V.number_field_p_adic_transfer.finsupp_weight_filtration
open V.algebraic_independence_bounding V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)


def witt_vector_divisibility_condition {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
    (R : Fin m → φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) (h : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → tree_truncation_data p ζ S),
    let c' := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    (ring_hom_from_pq c' x 𝒜.D).coeff 0 ≠ 0 → poly_eval_via_split_hom c' x Θ 𝒜.W = 0 →
    (∀ f i, ring_hom_from_pq c' x 𝒜.D * Z f i = poly_eval_via_split_hom c' x Θ (𝒜.z f i)) →
    (∀ f, ring_hom_from_pq c' x 𝒜.D * β f = poly_eval_via_split_hom c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = witt_vector_coefficient_evaluation (β f) (R i f) (Z f)) ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (map_stab p (fun _ : σ => n) _ h) =
        ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) * q i

section Input

open Classical in
theorem witt_vector_height_bound_height_bounds_and_ax_schwarz_zilber (iterated_exp_properties_hold : combined_conclusion_height_bound_roth_theorem) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ number_field_p_adic_transfer.independent_pair_structure (σ ⊕ ν) φ) ℤ)
    (num : germ_implicit_function ζ φ → MvPolynomial (Option γ ⊕ number_field_p_adic_transfer.independent_pair_structure (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : unit_criterion_property 𝒜 (n * k) e den cof num) (n_degree_param : ℕ)
    (h_exists_9 : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ n_degree_param) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
      (R : Fin m → φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) (h : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) → witt_vector_divisibility_condition 𝒜 c A R h →
      ∀ (τ : number_field_p_adic_transfer.independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (number_field_p_adic_transfer.independent_pair_structure.mk_n_pair f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + n_degree_param, decomposition_data_divisor_weight_renamings p _ n (specialize c' den) (fun l => specialize c' (num l))
        number_field_p_adic_transfer.independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he h_coeff_bounded_2 complex_sign_to_zmod2 τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, pullback_pos_def_instance, h_eval_lift_zero⟩ := iterated_exp_properties_hold p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' hR' using fun i f => h_eval_lift_zero k (R i f) hn ((h_coeff_bounded_2 i).2 f)
  choose A' hA' using fun i => h_eval_lift_zero k (A i) hn (h_coeff_bounded_2 i).1
  have hk : ((n * k + 2 + n_degree_param : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ n_degree_param := Nat.cast_nonneg _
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
    obtain ⟨q, hqv, h_choose_q⟩ := complex_sign_to_zmod2 S t Θ (fun f => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.β f))
      (fun f j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (witt_vector_unit_zeroth_coeff_nonzero hD) hΘ
      (fun f j => mul_assoc_of_left_inverse witt_vector_unit_2 _) (fun f => mul_assoc_of_left_inverse witt_vector_unit_2 _)
    have hQ : ∀ i f, q i = witt_frobenius_coeff_map p n S (h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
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
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cc t 𝒜.D) * q i := fun i f b => by
      rw [mul_inv_cancel_3, hQ i f, map_mul]
      linear_combination -(witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
        witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f))) *
          ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
        witt_frobenius_coeff_map p n S (weighted_sum_expression_number_field_p_adic_transfer (n * k) (x ∘ Sum.inl) (ring_hom_from_pq cc t 𝒜.D) (fun f => poly_eval_via_split_hom cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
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
        q i * hj_bound
    ·
      have ev_witt_denom_eq : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p _ n (β := germ_implicit_function ζ φ) (specialize c' den)) =
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) den) := by
        rw [witt_denominator_power, map_pow, eval_commutes_with_reindex hn Sum.inl, specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds]
        rfl
      have b_is_homogeneous := eval_witt_poly_eq_aeval (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn (fun l => t (.inl l)) h
      have eval_independent_pair : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ => n) x
          (map_stab p _ _ (rename (fun s => Sum.inl (independent_pair_structure.embed_option_sigma s)) (homogenize_witt_vector_ghost_component_ball_bounds e h))) =
          witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [eval_witt_poly_eq_aeval hn, aeval_rename, aeval_homogenize_witt_vector_ghost_component_ball_bounds he _ (fun l => witt_frobenius_coeff_map p n S (t (.inl l))) (fun l => by
          change witt_frobenius_coeff_map p n S (x (.inl (.inl (some (.inl l))))) =
            witt_frobenius_coeff_map p n S (x (.inl (.inl none))) * witt_frobenius_coeff_map p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← b_is_homogeneous, h_choose_q]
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
            ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
        q i) * fiber_product_exists - hs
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
    have := h_exists_9 (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ n_degree_param := by exact_mod_cast this
    linarith
  · exact rational_function_vanishes fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Input

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem height_nonneg_field_jacobian_criterion_main_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_of_power_bound_height_bounds_evaluation (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [ht_one_valuation_height_bounds_5]
  | succ m ih =>
    rw [pow_succ]
    have := height_subadditive_multiplication (x ^ m) x
    push_cast
    linarith

private theorem height_sum_bound_height_bounds_4 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_of_zero_is_zero_height_bound_transcendence]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := height_subadditive_addition (y a) (∑ i ∈ s, y i)
    linarith

private theorem height_mv_poly_eval_bound (hQ : height_bound_from_witness G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent g P) (c : γ → F) (x : ι → F) :
    ht (ring_hom_from_pq c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : main_estimates_and_descent g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (ring_hom_from_pq c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem height_univariate_poly_eval_bound (hQ : height_bound_from_witness G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : bounded_univariate_poly_of_mv g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (poly_eval_via_split_hom c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold poly_eval_via_split_hom
  rw [Polynomial.eval₂_eq_sum_range]
  refine (height_sum_bound_height_bounds_4 _ _).trans ?_
  have h_threshold_pos := height_nonneg_field_jacobian_criterion_main_2 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => height_nonneg_field_jacobian_criterion_main_2 _) (Finset.sum_nonneg fun l _ => height_nonneg_field_jacobian_criterion_main_2 _)
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (ring_hom_from_pq c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := height_subadditive_multiplication (ring_hom_from_pq c x (P.coeff i)) (ϑ ^ i)
        have h2 := height_mv_poly_eval_bound hQ (hP.2 i) c x
        have h3 := height_of_power_bound_height_bounds_evaluation ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' h_threshold_pos
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end measure_minkowski_constructions

def height_ratio_coefficient (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem height_ratio_bound_height_bounds_and_ax_schwarz_zilber {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : height_bound_from_witness G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : main_estimates_and_descent g D) (hP : bounded_univariate_poly_of_mv g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (h_threshold_pos : ht ϑ ≤ g * J) :
    ht (poly_eval_via_split_hom c x ϑ P / ring_hom_from_pq c x D) ≤ height_ratio_coefficient G g * J := by
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' j_squared_eq_neg_one
  have filtered_set_2 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have h_min_spec : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_ga_le_as := mul_le_mul_of_nonneg_left hA h_min_spec
  have hD' := height_mv_poly_eval_bound hQ hD c x
  have hR := height_univariate_poly_eval_bound hQ hP c x ϑ
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_mul_le : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left h_threshold_pos hg0
  have opaque_X_property_from_group_data : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (poly_eval_via_split_hom c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by positivity))
  calc ht (poly_eval_via_split_hom c x ϑ P / ring_hom_from_pq c x D) ≤ ht (poly_eval_via_split_hom c x ϑ P) + ht (ring_hom_from_pq c x D) :=
        ht_div_le _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans h_ga_le_as)
    _ = height_ratio_coefficient G g * J := by unfold height_ratio_coefficient; push_cast; ring

end bounded_height_framework.independent_pair_structure.bounded_model_framework
