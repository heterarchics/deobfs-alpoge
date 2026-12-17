import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

namespace polynomial_evaluation_recovery

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_aeval_coord_commute_gaussian_theta_transformations_3 (c : γ → F) (z : subadditive_bound_class s r φ F) (l : Fin s ⊕ Fin r) :
    ring_hom_from_pq c (evaluate_at_element z) (coeff_in_W_of_sum_mem (γ := γ) (φ := φ) l) = z.x l := by
  simp [coeff_in_W_of_sum_mem, ring_hom_from_pq, evaluate_at_element]

theorem eval_bool_component (c : γ → F) (z : subadditive_bound_class s r φ F) (a : Bool) :
    ring_hom_from_pq c (evaluate_at_element z) (bool_generator (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [bool_generator, ring_hom_from_pq, evaluate_at_element]

theorem eval_size_component (c : γ → F) (z : subadditive_bound_class s r φ F) (ratio_le_sum_cross : z.v false = 1) (a : Bool) :
    ring_hom_from_pq c (evaluate_at_element z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, ring_hom_from_pq, evaluate_at_element, ratio_le_sum_cross]

theorem eval_bilinear_eq_b (c : γ → F) (z : subadditive_bound_class s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    ring_hom_from_pq c (evaluate_at_element z) (pair_generator (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [pair_generator, ring_hom_from_pq, evaluate_at_element, h]
  · simp [pair_generator, h, hb q (lt_of_not_ge h)]

theorem eval_y_eq_y (c : γ → F) (z : subadditive_bound_class s r φ F) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    ring_hom_from_pq c (evaluate_at_element z) (kind_one_indicator (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [kind_one_indicator, ring_hom_from_pq, evaluate_at_element, h]
  · simp [kind_one_indicator, h, hy h i]

theorem prod_exponent_eq_pow [Fintype φ] [DecidableEq φ] (U : simplified_variable_index_type s r φ → F) (i : simplified_variable_index_type s r φ) (n : ℕ) :
    ∏ i', U i' ^ mk_val_x i n i' = U i ^ n := by
  simp [mk_val_x, pow_ite]

theorem exponent_le_n [DecidableEq φ] (i i' : simplified_variable_index_type s r φ) (n : ℕ) : mk_val_x i n i' ≤ n := by
  unfold mk_val_x; split <;> omega

theorem ratio_divides_product [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : variable_index_type_polynomial_variable_generators s r φ → F) (k : simplified_variable_index_type s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ fin_to_finsupp_degree_vector g) (hδ : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) ≠ 0) :
    ring_hom_from_pq c x (choose_rep P 𝓛 g k a) / ring_hom_from_pq c x (mk_n_pair P 𝓛 g) =
      ring_hom_from_pq c x a / ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ k i := by
  have hsplit : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) =
      (∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ (fin_to_finsupp_degree_vector g - k i)) *
        ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ k i := by
    rw [mk_n_pair, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [choose_rep, map_mul, map_prod, mul_comm (ring_hom_from_pq c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem denominator_inverse_identity [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : variable_index_type_polynomial_variable_generators s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) ≠ 0) :
    ring_hom_from_pq c x (choose_rep P 𝓛 g 0 a) / ring_hom_from_pq c x (mk_n_pair P 𝓛 g) = ring_hom_from_pq c x a := by
  rw [ratio_divides_product P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem sum_nat_abs_le_g_sq (κ : monomial_kind (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.monomial_kind_bounded W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem le_cubic_bound (κ : monomial_kind (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.monomial_kind_bounded W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.valuation_log_sup D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := sum_nat_abs_le_g_sq κ W g hκ hW hsr
  unfold monomial_kind.valuation_log_sup
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end polynomial_evaluation_recovery

open polynomial_evaluation_recovery in
theorem module_2 : polynomial_evaluation_recovery := by
  intro _ h_main_11 h_extra_57 h_aeval_nonzero s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton F _ c z h_good_regime hU det_ratio_eq
  have hδ := h_aeval_nonzero h_main_11 h_extra_57 s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hU det_ratio_eq
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, h_witness_10, witness_8, -⟩, -, hsum⟩ := h_set_eq_singleton
  obtain ⟨ratio_le_sum_cross, h_witt⟩ := h_good_regime
  obtain ⟨hloc, multi_index_state_construction, hj⟩ := h_witt f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((h_witness_10 f).1 l).trans (by omega)
  have exp_nilpotent_intertiner : 3 * (g * g) + 3 * g + 1 ≤ fin_to_finsupp_degree_vector g := by unfold fin_to_finsupp_degree_vector; nlinarith
  have hfr := fun k a hk => ratio_divides_product P 𝓛 g c (evaluate_at_element z) k a hk hδ
  have h_denom_inverse := fun a => denominator_inverse_identity P 𝓛 g c (evaluate_at_element z) a hδ
  have eval_split_vars : ∀ a, ring_hom_from_pq c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 (bool_to_index a)) = z.u a := fun a => eval_bool_component c z a
  have eval_split_eq : ∀ l, ring_hom_from_pq c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 (fst_component l)) = z.x l := fun l => eval_aeval_coord_commute_gaussian_theta_transformations_3 c z l
  have h_eval_eq_16 : ring_hom_from_pq c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 tag_special_inr_inr_inl) = z.v true := eval_size_component c z ratio_le_sum_cross true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g 0 (bool_generator (P.shape f).real)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) = z.u (P.shape f).real
      rw [h_denom_inverse, eval_bool_component]
    | some l =>
      show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g (mk_val_x (bool_to_index (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) = z.u' f l
      have hk : ∀ i : simplified_variable_index_type s r φ, mk_val_x (bool_to_index (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat i ≤ fin_to_finsupp_degree_vector g :=
        fun i => (exponent_le_n _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, prod_exponent_eq_pow, eval_split_vars, poly_scaled_by_shape_exponent_neg, map_mul, map_pow, eval_aeval_coord_commute_gaussian_theta_transformations_3, eval_bool_component,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g (mk_val_x (fst_component (φ := φ) l) 1 + mk_val_x (bool_to_index (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) = z.t f l
    have hk : ∀ i : simplified_variable_index_type s r φ, ((mk_val_x (fst_component l) 1 + mk_val_x (bool_to_index (P.shape f).real)
        (-(P.shape f).e l).toNat : simplified_variable_index_type s r φ → ℕ)) i ≤ fin_to_finsupp_degree_vector g := fun i => by
      have h1 := exponent_le_n (fst_component l) i 1
      have h2 := exponent_le_n (bool_to_index (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_exponent_eq_pow, eval_split_vars, eval_split_eq,
      poly_scaled_by_shape_exponent_pos, map_mul, map_pow, eval_bool_component, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat * (hloc l).2
  · show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g 0 (kind_one_indicator P j f i)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) = z.y j f (none, i)
    rw [h_denom_inverse, eval_y_eq_y c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g 0 (size (P.shape f).real)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) = z.v (P.shape f).real
      rw [h_denom_inverse, eval_size_component c z ratio_le_sum_cross]
    | some q =>
      show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g 0 (pair_generator j f q)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) = z.b j f q
      rw [h_denom_inverse, eval_bilinear_eq_b c z j f (hj j).2.1]
  · cases o with
    | none =>
      show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g 0 (base_element_power_by_sign P 𝓛 e t f)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) = z.β none f
      rw [h_denom_inverse, base_element_power_by_sign, map_pow, eval_aeval_coord_commute_gaussian_theta_transformations_3, multi_index_state_construction]
    | some j' =>
      show ring_hom_from_pq c (evaluate_at_element z) (choose_rep P 𝓛 g (valuation_with_D_W P D W j' f) (product_power_expression P 𝓛 D T j' f)) / ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, cl_plus_aj_bound⟩ := hj j'
      have degree_bound_eq_3 := le_cubic_bound (P.shape f) D W g (h_witness_10 f) (by omega) (by omega) (by omega)
      have hG := (witness_8 j').1
      have hk : ∀ i, valuation_with_D_W P D W j' f i ≤ fin_to_finsupp_degree_vector g := fun i => by
        have h1 := exponent_le_n (bool_to_index (φ := φ) (P.shape f).real) i ((P.shape f).valuation_log_sup D W)
        have h2 : (if (P.shape f).real then mk_val_x tag_special_inr_inr_inl (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact exponent_le_n _ _ _
          · exact Nat.zero_le _
        simp only [valuation_with_D_W, Pi.add_apply]
        omega
      have H_product_rule : ∏ i, ring_hom_from_pq c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 i) ^ valuation_with_D_W P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).valuation_log_sup D W * z.v (P.shape f).real ^ P.G j' := by
        unfold valuation_with_D_W
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, prod_exponent_eq_pow, eval_split_vars, ratio_le_sum_cross, one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_exponent_eq_pow, eval_split_vars,
            h_eval_eq_16]
      have hnum : ring_hom_from_pq c (evaluate_at_element z) (product_power_expression P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [product_power_expression, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [eval_aeval_coord_commute_gaussian_theta_transformations_3, eval_bilinear_eq_b c z j' f hb']
      rw [hfr _ _ hk, H_product_rule, hnum, ← cl_plus_aj_bound, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end bounded_height_framework_2.witt_vector_valuation_filtration
