import Proofs.witt_vector_approximation
import Proofs.ghost_component_poly

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial auxiliary_polynomial_data_multivariate_polynomial_homogeneous bounded_height_framework.V.algebraic_independence_bounding
open probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime]

private lemma specialize_mul_X_pow_witt_vector_approximation_2_3 {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    approximation_teichmuller.number_field_p_adic_transfer.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * approximation_teichmuller.number_field_p_adic_transfer.specialize c f := by
  simp [approximation_teichmuller.number_field_p_adic_transfer.specialize]

private lemma specialize_monomial_totalDegree_le {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (approximation_teichmuller.number_field_p_adic_transfer.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', approximation_teichmuller.number_field_p_adic_transfer.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_mul_X_pow_witt_vector_approximation_2_3, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma specialize_totalDegree_le {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (approximation_teichmuller.number_field_p_adic_transfer.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, approximation_teichmuller.number_field_p_adic_transfer.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (specialize_monomial_totalDegree_le c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma growth_bound_nk_plus_g_leq_Gprime {a : ℕ} {G G' : ℕ → ℕ} (hG : field_lifting_and_implicit_function a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have h_growth_axioms : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = tower_growth_function_number_field_approximation_and_witt_vectors a b := rfl
    _ ≤ G b := hG.1.2 b
  have fiber_product_construction : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := h_growth_axioms b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := h_growth_axioms g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le fiber_product_construction 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem main_transfer_theorem_witt_vector_approximation_2 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ) ℤ}
    {num : approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : approximation_teichmuller.number_field_p_adic_transfer.unit_equivalence_and_divisibility_condition 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n} {R : Fin m → φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n}
    {h : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (he : h.totalDegree ≤ e)
    (complex_sign_to_zmod2 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → witt_vector_family p ζ S),
      let c' := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D).coeff 0 ≠ 0 → polynomial_eval_via_hom c' x Θ 𝒜.W = 0 →
      (∀ f i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * Z f i = polynomial_eval_via_hom c' x Θ (𝒜.z f i)) →
      (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * β f = polynomial_eval_via_hom c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = scaled_left_sum (β f) (R i f) (Z f)) ∧
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (map_stab p (fun _ : σ => n) _ h) =
          ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) * q i)
    (pullback_pos_def_instance : number_field_height_closure.variable_inclusion_compat p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
    {R' : Fin m → φ → number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Option ζ)} {A' : Fin m →
        number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (Option ζ) S) (y : witt_vector_family p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (Option σ) S) (y : witt_vector_family p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (x : witt_vector_family p (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ ⊕ approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ) S)
    (h0 : (number_field_height_closure.witt_eval_hom_number_field_height_closure p _ (x ∘ Sum.inl) (approximation_teichmuller.number_field_p_adic_transfer.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, number_field_height_closure.witt_eval_hom_number_field_height_closure p _ (x ∘ Sum.inl) (approximation_teichmuller.number_field_p_adic_transfer.specialize c' den) * x (.inr
        l) =
      number_field_height_closure.witt_eval_hom_number_field_height_closure p _ (x ∘ Sum.inl) (approximation_teichmuller.number_field_p_adic_transfer.specialize c' (num l))) :
    (∀ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (approximation_teichmuller.number_field_p_adic_transfer.scaled_weighted_sum_j2 p _ n (R' i) -
      approximation_teichmuller.number_field_p_adic_transfer.coeff_zero_pow_frobenius p _ n (.inl (.inr (.inr 0))) * approximation_teichmuller.number_field_p_adic_transfer.combined_weighted_sum p _ n (R'
          i)) = 0) ∧
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_invertibility_element p _ n (β := approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ)
        (approximation_teichmuller.number_field_p_adic_transfer.specialize c' den) *
        map_stab p _ _ (rename
                 (fun s => Sum.inl (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.witt_index_singleton s))
                     (approximation_teichmuller.number_field_p_adic_transfer.homogenize_from_univariate e h)) -
      ∑ i, number_field_height_closure.witt_poly_algebra_map p _ n Sum.inl (approximation_teichmuller.number_field_p_adic_transfer.coeff_power_times_vmap p _ n c' cof (A' i)) *
          approximation_teichmuller.number_field_p_adic_transfer.scaled_weighted_sum_j2 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  simp only [approximation_teichmuller.number_field_p_adic_transfer.specialize_commutes_with_map_height_function_properties] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g)
    with imag_lower_bound
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) with hcc
  have hden : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨left_inv_2, h_norm_inv_eq_one⟩ := hN.exists_left_inv
  have h_unit_eq_one : left_inv_2 * x (.inl (.inl none)) = 1 := h_norm_inv_eq_one
  set t : σ ⊕ ν → WittVector p S := fun l => left_inv_2 * x (.inl (.inl (some l))) with h_t_def
  have h_sum_bound_9 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_unit_eq_one
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t (𝒜.W.coeff 0) with witt_vector_def
  have hΘ : polynomial_eval_via_hom cc t Θ 𝒜.W = 0 := by
    rw [polynomial_eval_via_hom, 𝒜.monic.eq_X_add_C hW]
    simp [witt_vector_def]
  obtain ⟨hunit, fiber_product_construction, h_aeval_eq_zero⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_sum_bound_9 ht hΘ
  obtain ⟨-, -, hD, hB, norm_sq_eq_x, -, -⟩ := hunit.1 hden
  obtain ⟨hz, fourier_parity⟩ := (h_aeval_eq_zero hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz fourier_parity fiber_product_construction norm_sq_eq_x
  obtain ⟨h_derivation, witt_vector_unit_2⟩ := hD.exists_left_inv
  obtain ⟨q, hq, h_q_property⟩ := complex_sign_to_zmod2 S t Θ (fun f => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.β f))
    (fun f j => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j))
        (approximation_teichmuller.number_field_p_adic_transfer.unit_witt_vector_zero_coeff_nonzero_height_function_properties hD) hΘ
    (fun f j => approximation_teichmuller.number_field_p_adic_transfer.left_inverse_mul_cancel witt_vector_unit_2 _)
        (fun f => approximation_teichmuller.number_field_p_adic_transfer.left_inverse_mul_cancel witt_vector_unit_2 _)
  have hQ : ∀ i f, q i = approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.β f)) *
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, scaled_left_sum, approximation_teichmuller.number_field_p_adic_transfer.witt_frobenius_coeff_eq_pow]
  have aeval_eq_2 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f b)) * (h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination h_derivation * hz f b j - x (.inr (some (f, b, j))) * witt_vector_unit_2
  have mul_inv_cancel_2 : ∀ i f b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_algebra_map p _ n (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval b f) (R' i
      f)) =
      approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f b))) ^ (n * k) *
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(pullback_pos_def_instance _ (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval_injective b f)).2.2.1 S x]
    exact hR' i f S (x ∘ approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval b f) _ (approximation_teichmuller.number_field_p_adic_transfer.unit_witt_vector_zero_coeff_nonzero_height_function_properties (norm_sq_eq_x f
        b)) (fun j => aeval_eq_2 f b j)
  have hd : approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S h_derivation * approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, witt_vector_unit_2, map_one]
  have weighted_summable_submodule : ∀ i f b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_algebra_map p _ n (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval b f) (R' i
      f)) *
      approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) =
        approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f b))) ^ (n * k) *
          approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [mul_inv_cancel_2, hQ i f, map_mul]
    linear_combination -(approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f
        b))) ^ (n * k) *
      approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) *
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_algebra_map p _ n (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval b f) (R' i f))) *
        ∏ f, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) =
      approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_expression_height_function_properties (n * k) (x ∘ Sum.inl) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
          cc t 𝒜.D)
          (fun f => polynomial_eval_via_hom cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_expression_height_function_properties, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f')))
          * weighted_summable_submodule i f b
  have H_product_rule : ∏ f, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S)).ne_zero
  have hj_bound := congrArg (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S) fourier_parity
  have fiber_product_exists := congrArg (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S) fiber_product_construction
  simp only [map_mul, map_add, map_pow, map_prod] at hj_bound fiber_product_exists
  have h_forall_alg : ∀ i (j : Fin 4) b, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_with_index p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_algebra_map p _ n (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval b f) (R' i f)) :=
            fun i j b => by
    simp only [approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_with_index, map_sum, map_mul, approximation_teichmuller.number_field_p_adic_transfer.ev_ghost_component_poly hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, approximation_teichmuller.number_field_p_adic_transfer.scaled_weighted_sum_j2, approximation_teichmuller.number_field_p_adic_transfer.combined_weighted_sum, map_mul, map_add,
      map_mul, h_forall_alg, h_forall_alg,
      approximation_teichmuller.number_field_p_adic_transfer.ev_ghost_component_poly hn, approximation_teichmuller.number_field_p_adic_transfer.ev_ghost_component_poly hn, approximation_teichmuller.number_field_p_adic_transfer.ev_ghost_component_poly hn]
    refine (mul_left_inj' H_product_rule).1 ?_
    rw [zero_mul]
    linear_combination approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inr
          none)) * hL i 2 true +
      q i * hj_bound
  ·
    have ev_witt_denom_eq : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_invertibility_element p _ n (β := approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ
        φ) (approximation_teichmuller.number_field_p_adic_transfer.specialize c' den)) =
        approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) den) := by
      rw [number_field_height_closure.witt_poly_invertibility_element, map_pow, approximation_teichmuller.number_field_p_adic_transfer.ev_map_coeff_zero_commutes hn Sum.inl,
          approximation_teichmuller.number_field_p_adic_transfer.specialize_commutes_with_map_height_function_properties]
      rfl
    have b_is_homogeneous := approximation_teichmuller.number_field_p_adic_transfer.ev_coeff_zero_pow_p_m (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn (fun l => t (.inl l)) h
    have eval_independent_pair : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (fun _ : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ ⊕ approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ => n) x
        (map_stab p _ _ (rename
            (fun s => Sum.inl (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.witt_index_singleton s))
                (approximation_teichmuller.number_field_p_adic_transfer.homogenize_from_univariate e h))) =
        approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [approximation_teichmuller.number_field_p_adic_transfer.ev_coeff_zero_pow_p_m hn, aeval_rename,
        approximation_teichmuller.number_field_p_adic_transfer.aeval_weighted_eval_identity he _
            (fun l => approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (t (.inl l))) (fun l => by
        change approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inl (some (.inl l))))) =
          approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) * approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← b_is_homogeneous, h_q_property]
      rfl
    have hAv : ∀ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_algebra_map p _ n Sum.inl (approximation_teichmuller.number_field_p_adic_transfer.coeff_power_times_vmap
        p _ n c' cof (A' i))) =
        approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) *
          (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(pullback_pos_def_instance _ Sum.inl_injective).2.2.1, approximation_teichmuller.number_field_p_adic_transfer.coeff_power_times_vmap, map_mul, map_pow,
        approximation_teichmuller.number_field_p_adic_transfer.ev_map_coeff_zero_commutes hn
            (fun a => a), (pullback_pos_def_instance _ approximation_teichmuller.number_field_p_adic_transfer.some_map_injective).2.2.1,
        approximation_teichmuller.number_field_p_adic_transfer.specialize_commutes_with_map_height_function_properties,
        hA' i S ((x ∘ Sum.inl) ∘ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.witt_index_singleton)
            (fun l => t (.inl l)) (approximation_teichmuller.number_field_p_adic_transfer.unit_witt_vector_zero_coeff_nonzero_height_function_properties hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, ev_witt_denom_eq, eval_independent_pair, map_sum]
    simp only [map_mul, hAv, approximation_teichmuller.number_field_p_adic_transfer.scaled_weighted_sum_j2, approximation_teichmuller.number_field_p_adic_transfer.ev_ghost_component_poly hn, h_forall_alg]
    refine (mul_left_inj' H_product_rule).1 ?_
    rw [zero_mul]
    have hs : (∑ i, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) *
          (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
              (fun l => t (.inl l)) (A i)) *
                  (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (number_field_height_closure.witt_poly_algebra_map p _ n (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval true f) (R' i f))))
                *
          ∏ f, approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) =
        approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) * approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p
            n S (x (.inl (.inl none))) ^ (n * k) *
          approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S
              (approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_expression_height_function_properties (n * k) (x ∘ Sum.inl)
            (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t 𝒜.D) (fun f => polynomial_eval_via_hom cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) *
        approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
            (fun l => t (.inl l)) (A i) *
        approximation_teichmuller.number_field_p_adic_transfer.witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * q i) * fiber_product_exists - hs

theorem algorithm_requirements_bundle.induction_scheme_linear_witt_system : induction_scheme_wrapper_number_field_approximation_and_witt_vectors linear_witt_system_def := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_product_bound _
    p _ c' c hc h_decompose_m_a_r τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, h_coeff_bounded_2, complex_sign_to_zmod2⟩ := h_decompose_m_a_r
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (growth_bound_nk_plus_g_leq_Gprime hG (by omega) (by omega)).trans hk''
  have pullback_pos_def_instance : number_field_height_closure.variable_inclusion_compat p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n := witt_vector_filtered_ring.wick_power_surjective p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  have h_eval_lift_zero : number_field_height_closure.option_variable_extension p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n := witt_vector_filtered_ring.clear p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' hR' using fun i f => h_eval_lift_zero (ζ := ζ) k (R i f) hn ((h_coeff_bounded_2 i).2 f)
  choose A' hA' using fun i => h_eval_lift_zero (ζ := σ) k (A i) hn (h_coeff_bounded_2 i).1
  have key := main_transfer_theorem_witt_vector_approximation_2 hn hW hP hc he complex_sign_to_zmod2 pullback_pos_def_instance
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_pull_in_set : ∀ i f b, number_field_height_closure.witt_poly_algebra_map p _ n (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (pullback_pos_def_instance _ (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hR' i f).1)
  have h_sum_bound_11 : ∀ i j b, approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_with_index p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (approximation_teichmuller.number_field_p_adic_transfer.ghost_component_in_filter hn _) (h_pull_in_set i f b)
  have h_pull : ∀ i f, number_field_height_closure.witt_poly_algebra_map p _ n (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (pullback_pos_def_instance _ (approximation_teichmuller.number_field_p_adic_transfer.option_sum_coeval_injective true f)).1 τ _ _
        (approximation_teichmuller.number_field_p_adic_transfer.filter_bound_with_weight (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => approximation_teichmuller.number_field_p_adic_transfer.scaled_weighted_sum_j2 p _ n (R' i), fun i =>
          approximation_teichmuller.number_field_p_adic_transfer.combined_weighted_sum p _ n (R' i),
    fun i => approximation_teichmuller.number_field_p_adic_transfer.coeff_power_times_vmap p _ n c' cof (A' i), approximation_teichmuller.number_field_p_adic_transfer.homogenize_from_univariate e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    approximation_teichmuller.number_field_p_adic_transfer.homogenization_nonzero he h0, approximation_teichmuller.number_field_p_adic_transfer.homogenization_is_homogeneous_height_function_properties he,
    approximation_teichmuller.number_field_p_adic_transfer.division_criterion_for_filtration fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine approximation_teichmuller.number_field_p_adic_transfer.ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (approximation_teichmuller.number_field_p_adic_transfer.ghost_component_in_weighted_ball hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (approximation_teichmuller.number_field_p_adic_transfer.ball_monotonicity (approximation_teichmuller.number_field_p_adic_transfer.ghost_component_in_weighted_ball hn τ _) (hτ f).2.1)
          (h_pull i f))) (le_of_eq ?_)
    ring
  · exact approximation_teichmuller.number_field_p_adic_transfer.ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (approximation_teichmuller.number_field_p_adic_transfer.ghost_component_in_filter hn _) (h_sum_bound_11 i 2
      true)) (by linarith)
  · exact add_mem (approximation_teichmuller.number_field_p_adic_transfer.ball_monotonicity (h_sum_bound_11 i 3 false) (by linarith))
      (approximation_teichmuller.number_field_p_adic_transfer.ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (approximation_teichmuller.number_field_p_adic_transfer.ghost_component_in_filter hn _) (h_sum_bound_11 i 2
          true)) (by linarith))
  · refine approximation_teichmuller.number_field_p_adic_transfer.ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (approximation_teichmuller.number_field_p_adic_transfer.coeff_zero_pow_in_ideal hn _)
      ((pullback_pos_def_instance _ approximation_teichmuller.number_field_p_adic_transfer.some_map_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hA' i).1))) ?_
    have : ((approximation_teichmuller.number_field_p_adic_transfer.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (specialize_totalDegree_le c' cof).trans h_product_bound.1
    linarith
  · exact approximation_teichmuller.number_field_p_adic_transfer.division_criterion_for_filtration fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
