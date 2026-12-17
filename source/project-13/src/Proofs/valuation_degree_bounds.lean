import Proofs.poly_variable_generators
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices polynomial_variable_generators

namespace valuation_product_bounds

variable {s r : ℕ} {φ : Type}

theorem product_power_identity [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : simplified_variable_index_type s r φ → R) (i₀ : simplified_variable_index_type s r φ) (n : ℕ) :
    ∏ i, F i ^ polynomial_variable_generators.mk_val_x i₀ n i = F i₀ ^ n := by
  simp [polynomial_variable_generators.mk_val_x, pow_ite]

theorem le_cubic_bound {ι : Type} [Fintype ι] (κ : monomial_kind ι) (D W : ℕ) :
    κ.monomial_kind_degree D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold monomial_kind.monomial_kind_degree
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_nat_abs_le_g_sq {κ : monomial_kind (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.bounded_error_term W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem multiplicity_bounded_by_g [Fintype φ] [DecidableEq φ] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {D W T θ g : ℕ}
    (hP : P.parameter_constraints_structure_lattice_approximation_construction W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : simplified_variable_index_type s r φ) : valuation_with_D_W P D W j f i ≤ place_valuation_count g := by
  obtain ⟨-, -, -, h_witness_3, hG, -⟩ := hP
  have h1 := le_cubic_bound (P.shape f) D W
  have h2 := sum_nat_abs_le_g_sq (h_witness_3 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : simplified_variable_index_type s r φ) n, polynomial_variable_generators.mk_val_x i₀ n i ≤ n := fun i₀ n => by
    unfold polynomial_variable_generators.mk_val_x
    split_ifs <;> omega
  have hk : valuation_with_D_W P D W j f i ≤ (P.shape f).monomial_kind_degree D W + P.G j := by
    have h5 := hs (bool_to_index (P.shape f).real) ((P.shape f).monomial_kind_degree D W)
    have reduction_coordinate_height_dichotomy := hs tag_special_inr_inr_inl (P.G j)
    simp only [valuation_with_D_W, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold place_valuation_count
  nlinarith

theorem product_factorization_identity_valuation_product_bounds [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ valuation_with_D_W P D W j f i =
      eval_split_vars_hom c x (bool_generator (P.shape f).real) ^ (P.shape f).monomial_kind_degree D W *
        eval_split_vars_hom c x (size (P.shape f).real) ^ P.G j := by
  simp only [valuation_with_D_W, Pi.add_apply, pow_add, Finset.prod_mul_distrib, product_power_identity]
  cases (P.shape f).real
  · simp [indexed_polynomial_family, bool_to_index, size]
  · simp only [↓reduceIte, product_power_identity]
    simp [indexed_polynomial_family, bool_to_index, tag_special_inr_inr_inl, size]

end valuation_product_bounds

open valuation_product_bounds in
theorem module_instance_witt_vector_valuation_filtration_3_2 : valuation_product_bounds := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_set_eq_singleton
  have hden : E * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ place_valuation_count g = 1 := by
    rw [mul_comm, ← hE]
    simp [pair_with_bool, map_prod, map_pow]
  have key := hFE R (simplified_variable_index_type s r φ) (fun i => eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) (place_valuation_count g)
    (valuation_with_D_W P D W j f) E (eval_split_vars_hom c x (diagonal_product_polynomial P 𝓛 D T j f))
    (fun i => multiplicity_bounded_by_g hP (by omega) j f i) hden
  rw [product_factorization_identity_valuation_product_bounds] at key
  calc z.β (some j) f * u ^ κ.monomial_kind_degree D W * v ^ P.G j
      = E * (eval_split_vars_hom c x (diagonal_product_polynomial P 𝓛 D T j f) * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^
          (place_valuation_count g - valuation_with_D_W P D W j f i)) * (eval_split_vars_hom c x (bool_generator (P.shape f).real) ^
          (P.shape f).monomial_kind_degree D W * eval_split_vars_hom c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, evaluation_structure_polynomial_variable_generators, option_elim_polynomial, adjusted_powered_product, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = eval_split_vars_hom c x (diagonal_product_polynomial P 𝓛 D T j f) := key
    _ = _ := by simp [z, evaluation_structure_polynomial_variable_generators, diagonal_product_polynomial, map_prod, map_pow]

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace polynomial_degree_bound_evaluation

variable {s r : ℕ} {φ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r)

private theorem height_le_mono {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : main_estimates_and_descent a p) : main_estimates_and_descent b p :=
  (bounded_poly_closure_properties_holds σ σ a b p 0).1 h hp

private theorem height_variable_polynomial_height_bounds_3 {σ : Type} (v : σ) : main_estimates_and_descent 1 (X v : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 v

private theorem degree_one_is_any {σ : Type} : main_estimates_and_descent 1 (1 : MvPolynomial σ ℤ) := by
  have h := (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem of_zero_x {σ : Type} : main_estimates_and_descent 1 (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.1

private theorem coefficient_poly_degree_one (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    main_estimates_and_descent 1 (P.param_matrix (variable_bundle (γ := 𝓛.γ)) j l k) := by
  unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
  split_ifs
  · exact height_variable_polynomial_height_bounds_3 _
  · exact degree_one_is_any
  · exact of_zero_x

private theorem iterated_poly_degree_bound (j : ℕ) :
    main_estimates_and_descent ((s + r) * (1 + (s + r))) (determinant_polynomial_polynomial_variable_generators (γ := 𝓛.γ) P j) := by
  have h := (bounded_poly_closure_properties_holds (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.param_matrix (variable_bundle (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => coefficient_poly_degree_one P 𝓛 j _ _)
  simpa [determinant_polynomial_polynomial_variable_generators, Fintype.card_fin] using h

private theorem at_linear_expression {g : ℕ} (size_param : 𝓛.size_parameter_class g) :
    main_estimates_and_descent (r * (2 * g + r)) (labeled_matrix_polynomial (φ := φ) 𝓛) := by
  have hρ : ∀ i, main_estimates_and_descent g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (bounded_poly_closure_properties_holds (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (size_param.2.2 i) _
  have hd : ∀ i (k : Fin r), main_estimates_and_descent (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (bounded_poly_closure_properties_holds ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have det_bound_divisibility := (bounded_poly_closure_properties_holds ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at det_bound_divisibility
  exact (bounded_poly_closure_properties_holds ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 det_bound_divisibility _

private theorem at_fourth_power [Fintype φ] {D W T θ e t g : ℕ}
    (h_set_eq_singleton : bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛)
    (i : simplified_variable_index_type s r φ) : main_estimates_and_descent ((g + 2) ^ 4) (indexed_polynomial_family P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := h_set_eq_singleton.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact height_le_mono h1 (height_variable_polynomial_height_bounds_3 _)
  · exact height_le_mono h1 (height_variable_polynomial_height_bounds_3 _)
  · exact height_le_mono h1 (height_variable_polynomial_height_bounds_3 _)
  · refine height_le_mono ?_ (iterated_poly_degree_bound P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show main_estimates_and_descent _ (pair_generator j f (k, k))
    simp only [pair_generator, le_refl, ↓reduceIte]
    exact height_le_mono h1 (height_variable_polynomial_height_bounds_3 _)
  · refine height_le_mono ?_ (at_linear_expression 𝓛 h_set_eq_singleton.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R)

private theorem evaluation_product_formula_polynomial_degree_bound_evaluation (g : ℕ) :
    eval_split_vars_hom c x (pair_with_bool P 𝓛 g) = ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ place_valuation_count g := by
  simp [pair_with_bool, map_prod, map_pow]

private theorem evaluation_scaled_product (g : ℕ) (k : simplified_variable_index_type s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g k a) =
      eval_split_vars_hom c x a * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ (place_valuation_count g - k i) := by
  simp [adjusted_powered_product, map_mul, map_prod, map_pow]

private theorem existence_bounded_integer_poly (hFE : product_power_cancellation_witt_vector_valuation_filtration_3_2) {g : ℕ}
    (fraction_surj : ∀ k a, main_estimates_and_descent ((g + 2) ^ 4) a → main_estimates_and_descent ((g + 2) ^ 20) (adjusted_powered_product P 𝓛 g k a))
    (E : R) (hE : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : main_estimates_and_descent ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      eval_split_vars_hom c x a = E * eval_split_vars_hom c x A := by
  have h_k_exists : E * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ place_valuation_count g = 1 := by
    rw [← evaluation_product_formula_polynomial_degree_bound_evaluation, mul_comm]; exact hE
  have h := hFE R (simplified_variable_index_type s r φ) (fun i => eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) (place_valuation_count g) 0 E
    (eval_split_vars_hom c x a) (fun _ => Nat.zero_le _) h_k_exists
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨adjusted_powered_product P 𝓛 g 0 a, (fraction_surj 0 a ha).1, ?_⟩
  rw [evaluation_scaled_product]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem inverse_with_bounded_degree_polynomial [DecidableEq φ] (hFE : product_power_cancellation_witt_vector_valuation_filtration_3_2) {g : ℕ}
    (fraction_surj : ∀ k a, main_estimates_and_descent ((g + 2) ^ 4) a → main_estimates_and_descent ((g + 2) ^ 20) (adjusted_powered_product P 𝓛 g k a))
    (E : R) (hE : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1) (i : simplified_variable_index_type s r φ) :
    ∃ a', eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * eval_split_vars_hom c x A := by
  have h_k_exists : E * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ place_valuation_count g = 1 := by
    rw [← evaluation_product_formula_polynomial_degree_bound_evaluation, mul_comm]; exact hE
  have hk : ∀ i', mk_val_x i 1 i' ≤ place_valuation_count g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold mk_val_x place_valuation_count
    split_ifs <;> omega
  have h := hFE R (simplified_variable_index_type s r φ) (fun i => eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) (place_valuation_count g)
    (mk_val_x i 1) E 1 hk h_k_exists
  have H_product_rule : ∏ i', eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i') ^ mk_val_x i 1 i' =
      eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [mk_val_x]
    · intro b _ hb; simp [mk_val_x, hb]
    · simp
  rw [H_product_rule] at h
  refine ⟨E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g (mk_val_x i 1) 1), ?_,
    adjusted_powered_product P 𝓛 g (mk_val_x i 1) 1, (fraction_surj _ 1
        (height_le_mono (Nat.one_le_pow _ _ (by omega)) degree_one_is_any)).1, rfl⟩
  rw [evaluation_scaled_product, map_one]
  linear_combination h

end polynomial_degree_bound_evaluation

open polynomial_degree_bound_evaluation in
theorem bounded_degree_membership_construction : polynomial_degree_bound_evaluation := by
  intro hFE h_extra_hypothesis_2 left_kernel_of_one_minus_eps s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton fraction_surj R _ c x E hE q q' z
  have key : ∀ i, q' (eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) := fun i =>
    ⟨existence_bounded_integer_poly P 𝓛 c x hFE fraction_surj E hE _ (at_fourth_power P 𝓛 h_set_eq_singleton i),
      inverse_with_bounded_degree_polynomial P 𝓛 c x hFE fraction_surj E hE i⟩
  have house_one_le_one_house_function_and_theta_polynomials : q' 1 := by
    have h1 : main_estimates_and_descent ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      height_le_mono (Nat.one_le_pow _ _ (by omega)) degree_one_is_any
    obtain ⟨A, hA, hA'⟩ := existence_bounded_integer_poly P 𝓛 c x hFE fraction_surj E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (eval_split_vars_hom c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact house_one_le_one_house_function_and_theta_polynomials
    · exact key (.inr (.inr (.inl ())))
  · rw [← (h_extra_hypothesis_2 s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => eval_split_vars_hom c x (single_entry_row l)) _)
    rw [left_kernel_of_one_minus_eps s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

private lemma variable_satisfies_divisibility {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    main_estimates_and_descent n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma one_satisfies_divisibility_witt_vector_valuation_filtration_3 {σ : Type} (n : ℕ) : main_estimates_and_descent n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma size_satisfies_divisibility {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    main_estimates_and_descent n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact one_satisfies_divisibility_witt_vector_valuation_filtration_3 n
  · exact variable_satisfies_divisibility hn _

private lemma poly_eval_scalar_factorization (hF : product_power_cancellation_witt_vector_valuation_filtration_3_2) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) (hE : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : eval_split_vars_hom c x a = E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g 0 a) := by
  have h_k_exists : E * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ place_valuation_count g = 1 := by
    rw [mul_comm]
    simpa [pair_with_bool, map_prod, map_pow] using hE
  have h := hF R (simplified_variable_index_type s r φ) (fun i => eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) (place_valuation_count g) 0 E
    (eval_split_vars_hom c x a) (fun _ => Nat.zero_le _) h_k_exists
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [adjusted_powered_product, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem construction_degree_bound_property_restatement : construction_degree_bound_property := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_p_divides R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, main_estimates_and_descent ((g + 2) ^ 4) a → q (eval_split_vars_hom c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, poly_eval_scalar_factorization hF P 𝓛 g c x E hE a⟩
  have entropy_entropy_decomposition_determinant : ∀ j f i, q (E * eval_split_vars_hom c x (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_p_divides j f i).1, rfl⟩
  have normalize_to_unit_interval : ∀ j f i a, case_split_polynomial_polynomial_variable_generators P 𝓛 g j f i = adjusted_powered_product P 𝓛 g 0 a → q (eval_split_vars_hom c x a) :=
    fun j f i a h => ⟨_, (h_p_divides j f i).1, by rw [h]; exact poly_eval_scalar_factorization hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (variable_satisfies_divisibility hpos _), fun k => free _ (variable_satisfies_divisibility hpos _)⟩,
    fun a => ⟨free _ (variable_satisfies_divisibility hpos _), free _ (size_satisfies_divisibility hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact normalize_to_unit_interval 0 f (.inl (.inl (.inl none))) _ rfl
  · exact entropy_entropy_decomposition_determinant 0 f _
  · exact entropy_entropy_decomposition_determinant 0 f _
  · exact entropy_entropy_decomposition_determinant _ f _
  · exact normalize_to_unit_interval 0 f (.inr none) _ rfl
  · exact normalize_to_unit_interval (j.getD 0) f (.inr (some q')) _ rfl

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

namespace denominator_inverse

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem denominator_inverse_identity (hF : product_power_cancellation_witt_vector_valuation_filtration_3_2) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r)
    (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R)
    (hden : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g 0 a) = eval_split_vars_hom c x a := by
  have hE : E * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ place_valuation_count g = 1 := by
    rw [pair_with_bool, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (simplified_variable_index_type s r φ) (fun i => eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) (place_valuation_count g) 0 E
    (eval_split_vars_hom c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [adjusted_powered_product, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end denominator_inverse

open denominator_inverse in
theorem denominator_inverse_corollary : denominator_inverse := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, elimination_data_witt_vector_valuation_filtration_3.indicator_map, evaluation_structure_polynomial_variable_generators, case_split_polynomial_polynomial_variable_generators, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (denominator_inverse_identity hF P 𝓛 c x E hden _).symm

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration
open polynomial_variable_generators

theorem field_membership_propagation_holds : field_membership_propagation := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace nonvanishing_hypothesis

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_embedded_index (c : γ → F) (z : elimination_variables s r φ F) (l : Fin s ⊕ Fin r) :
    eval_split_vars_hom c (evaluate_at_element z) (single_entry_row (γ := γ) (φ := φ) l) = z.x l := by
  simp [eval_split_vars_hom, single_entry_row, evaluate_at_element]

theorem eval_embedded_second_index (c : γ → F) (z : elimination_variables s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    eval_split_vars_hom c (evaluate_at_element z) (var_generator (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [eval_split_vars_hom, var_generator, evaluate_at_element]

theorem eval_embedded_bool_index (c : γ → F) (z : elimination_variables s r φ F) (a : Bool) :
    eval_split_vars_hom c (evaluate_at_element z) (bool_generator (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [eval_split_vars_hom, bool_generator, evaluate_at_element]

theorem eval_embedded_size (c : γ → F) (z : elimination_variables s r φ F) :
    eval_split_vars_hom c (evaluate_at_element z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [eval_split_vars_hom, size, evaluate_at_element]

theorem eval_embedded_triple_index (c : γ → F) (z : elimination_variables s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    eval_split_vars_hom c (evaluate_at_element z) (pair_generator (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [eval_split_vars_hom, pair_generator, evaluate_at_element]

end nonvanishing_hypothesis

open nonvanishing_hypothesis in
theorem polynomial_nonvanishing_under_field_conditions : nonvanishing_hypothesis := by
  intro hF left_kernel_of_one_minus_eps s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU det_ratio_eq
  rw [pair_with_bool, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show indexed_polynomial_family P 𝓛 (.inl l) = single_entry_row l from rfl, eval_embedded_index]
    exact hU.1 l
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inl a)) = bool_generator a from rfl, eval_embedded_bool_index]
    exact (hU.2.1 a).1
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, eval_embedded_size]
    exact (hU.2.1 true).2
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inr (.inl j)))) = determinant_polynomial_polynomial_variable_generators P j from rfl,
      (hF s r φ 𝓛.γ F P c (evaluate_at_element z) z fun l k => (eval_embedded_second_index c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      pair_generator j f (i, i) from rfl, eval_embedded_triple_index]
    exact (hU.2.2 j).2 f i
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = labeled_matrix_polynomial 𝓛 from rfl,
      ← left_kernel_of_one_minus_eps s r φ F 𝓛 c (evaluate_at_element z)]
    simpa only [eval_embedded_index] using det_ratio_eq

end bounded_height_framework.witt_vector_valuation_filtration

end
