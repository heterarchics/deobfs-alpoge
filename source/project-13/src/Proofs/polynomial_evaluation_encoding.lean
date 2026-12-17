import Proofs.poly_variable_generators
import Proofs.cardinality_height_polynomial_bound
import Proofs.ball_containment_grade_bounds
import Proofs.polynomial_height_bounds_4
import Proofs.valuation_evaluation_identities
import Proofs.valuation_degree_bounds

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

namespace polynomial_evaluation_recovery

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_of_sum_inl_eq_x (c : γ → F) (z : elimination_variables s r φ F) (l : Fin s ⊕ Fin r) :
    eval_split_vars_hom c (evaluate_at_element z) (single_entry_row (γ := γ) (φ := φ) l) = z.x l := by
  simp [single_entry_row, eval_split_vars_hom, evaluate_at_element]

theorem eval_bool_component (c : γ → F) (z : elimination_variables s r φ F) (a : Bool) :
    eval_split_vars_hom c (evaluate_at_element z) (bool_generator (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [bool_generator, eval_split_vars_hom, evaluate_at_element]

theorem eval_size_component (c : γ → F) (z : elimination_variables s r φ F) (boolean_component_weight : z.v false = 1) (a : Bool) :
    eval_split_vars_hom c (evaluate_at_element z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, eval_split_vars_hom, evaluate_at_element, boolean_component_weight]

theorem eval_bilinear_eq_b (c : γ → F) (z : elimination_variables s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    eval_split_vars_hom c (evaluate_at_element z) (pair_generator (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [pair_generator, eval_split_vars_hom, evaluate_at_element, h]
  · simp [pair_generator, h, hb q (lt_of_not_ge h)]

theorem eval_y_eq_y (c : γ → F) (z : elimination_variables s r φ F) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    eval_split_vars_hom c (evaluate_at_element z) (kind_one_indicator (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [kind_one_indicator, eval_split_vars_hom, evaluate_at_element, h]
  · simp [kind_one_indicator, h, hy h i]

theorem product_power_identity [Fintype φ] [DecidableEq φ] (U : simplified_variable_index_type s r φ → F) (i : simplified_variable_index_type s r φ)
    (n : ℕ) :
    ∏ i', U i' ^ mk_val_x i n i' = U i ^ n := by
  simp [mk_val_x, pow_ite]

theorem exponent_le_n [DecidableEq φ] (i i' : simplified_variable_index_type s r φ) (n : ℕ) : mk_val_x i n i' ≤ n := by
  unfold mk_val_x; split <;> omega

theorem ratio_divides_product [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : variable_index_type_polynomial_variable_generators s r φ → F) (k : simplified_variable_index_type s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ place_valuation_count g) (hδ : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) ≠ 0) :
    eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g k a) / eval_split_vars_hom c x (pair_with_bool P 𝓛 g) =
      eval_split_vars_hom c x a / ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ k i := by
  have hsplit : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) =
      (∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ (place_valuation_count g - k i)) *
        ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ k i := by
    rw [pair_with_bool, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [adjusted_powered_product, map_mul, map_prod, mul_comm (eval_split_vars_hom c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem denominator_inverse_identity [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : variable_index_type_polynomial_variable_generators s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) ≠ 0) :
    eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g 0 a) / eval_split_vars_hom c x (pair_with_bool P 𝓛 g) = eval_split_vars_hom c x a := by
  rw [ratio_divides_product P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem sum_nat_abs_le_g_sq (κ : monomial_kind (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.bounded_error_term W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem le_cubic_bound (κ : monomial_kind (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.bounded_error_term W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.monomial_kind_degree D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := sum_nat_abs_le_g_sq κ W g hκ hW hsr
  unfold monomial_kind.monomial_kind_degree
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end polynomial_evaluation_recovery

open polynomial_evaluation_recovery in
theorem evaluation_division_hypothesis_main : polynomial_evaluation_recovery := by
  intro _ h_main_2 h_extra_17 h_aeval_nonzero s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton F _ c z h_good_regime hU det_ratio_eq
  have hδ := h_aeval_nonzero h_main_2 h_extra_17 s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hU det_ratio_eq
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, h_witness_3, witness_3, -⟩, -, hsum⟩ := h_set_eq_singleton
  obtain ⟨boolean_component_weight, h_witt⟩ := h_good_regime
  obtain ⟨hloc, multi_index_state_construction, hj⟩ := h_witt f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((h_witness_3 f).1 l).trans (by omega)
  have exp_nilpotent_intertiner : 3 * (g * g) + 3 * g + 1 ≤ place_valuation_count g := by unfold place_valuation_count; nlinarith
  have hfr := fun k a hk => ratio_divides_product P 𝓛 g c (evaluate_at_element z) k a hk hδ
  have h_denom_inverse := fun a => denominator_inverse_identity P 𝓛 g c (evaluate_at_element z) a hδ
  have eval_split_vars : ∀ a, eval_split_vars_hom c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 (bool_to_index a)) = z.u a :=
      fun a => eval_bool_component c z a
  have eval_split_eq : ∀ l, eval_split_vars_hom c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 (tag_inl_embedding l)) = z.x l :=
      fun l => eval_of_sum_inl_eq_x c z l
  have h_eval_eq_8 : eval_split_vars_hom c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 tag_special_inr_inr_inl) = z.v true := eval_size_component c z boolean_component_weight true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g 0 (bool_generator (P.shape f).real)) / eval_split_vars_hom c (evaluate_at_element z)
          (pair_with_bool P 𝓛 g) = z.u (P.shape f).real
      rw [h_denom_inverse, eval_bool_component]
    | some l =>
      show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g
          (mk_val_x (bool_to_index (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) / eval_split_vars_hom c (evaluate_at_element z) (pair_with_bool P 𝓛 g) = z.u' f l
      have hk : ∀ i : simplified_variable_index_type s r φ, mk_val_x (bool_to_index (φ := φ) (P.shape f).real)
          ((P.shape f).e l).toNat i ≤ place_valuation_count g :=
        fun i => (exponent_le_n _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, product_power_identity, eval_split_vars, poly_scaled_by_shape_exponent_neg, map_mul, map_pow, eval_of_sum_inl_eq_x, eval_bool_component,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g
        (mk_val_x (tag_inl_embedding (φ := φ) l) 1 + mk_val_x (bool_to_index (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) / eval_split_vars_hom c (evaluate_at_element z)
          (pair_with_bool P 𝓛 g) = z.t f l
    have hk : ∀ i : simplified_variable_index_type s r φ, ((mk_val_x (tag_inl_embedding l) 1 + mk_val_x (bool_to_index (P.shape f).real)
        (-(P.shape f).e l).toNat : simplified_variable_index_type s r φ → ℕ)) i ≤ place_valuation_count g := fun i => by
      have h1 := exponent_le_n (tag_inl_embedding l) i 1
      have h2 := exponent_le_n (bool_to_index (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, product_power_identity, eval_split_vars, eval_split_eq,
      poly_scaled_by_shape_exponent_pos, map_mul, map_pow, eval_bool_component, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat *
        (hloc l).2
  · show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g 0 (kind_one_indicator P j f i)) / eval_split_vars_hom c (evaluate_at_element z)
        (pair_with_bool P 𝓛 g) = z.y j f (none, i)
    rw [h_denom_inverse, eval_y_eq_y c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g 0 (size (P.shape f).real)) / eval_split_vars_hom c (evaluate_at_element z)
          (pair_with_bool P 𝓛 g) = z.v (P.shape f).real
      rw [h_denom_inverse, eval_size_component c z boolean_component_weight]
    | some q =>
      show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g 0 (pair_generator j f q)) / eval_split_vars_hom c (evaluate_at_element z)
          (pair_with_bool P 𝓛 g) = z.b j f q
      rw [h_denom_inverse, eval_bilinear_eq_b c z j f (hj j).2.1]
  · cases o with
    | none =>
      show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g 0 (base_element_power_by_sign P 𝓛 e t f)) / eval_split_vars_hom c (evaluate_at_element z)
          (pair_with_bool P 𝓛 g) = z.β none f
      rw [h_denom_inverse, base_element_power_by_sign, map_pow, eval_of_sum_inl_eq_x, multi_index_state_construction]
    | some j' =>
      show eval_split_vars_hom c (evaluate_at_element z) (adjusted_powered_product P 𝓛 g (valuation_with_D_W P D W j' f) (diagonal_product_polynomial P 𝓛 D T j' f)) /
          eval_split_vars_hom c (evaluate_at_element z) (pair_with_bool P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, cl_plus_aj_bound⟩ := hj j'
      have degree_bound_eq := le_cubic_bound (P.shape f) D W g (h_witness_3 f) (by omega) (by omega) (by omega)
      have hG := (witness_3 j').1
      have hk : ∀ i, valuation_with_D_W P D W j' f i ≤ place_valuation_count g := fun i => by
        have h1 := exponent_le_n (bool_to_index (φ := φ) (P.shape f).real) i ((P.shape f).monomial_kind_degree D W)
        have h2 : (if (P.shape f).real then mk_val_x tag_special_inr_inr_inl (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact exponent_le_n _ _ _
          · exact Nat.zero_le _
        simp only [valuation_with_D_W, Pi.add_apply]
        omega
      have H_product_rule : ∏ i, eval_split_vars_hom c (evaluate_at_element z) (indexed_polynomial_family P 𝓛 i) ^ valuation_with_D_W P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).monomial_kind_degree D W * z.v (P.shape f).real ^ P.G j' := by
        unfold valuation_with_D_W
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, product_power_identity, eval_split_vars, boolean_component_weight,
              one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, product_power_identity,
              eval_split_vars,
            h_eval_eq_8]
      have hnum : eval_split_vars_hom c (evaluate_at_element z) (diagonal_product_polynomial P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [diagonal_product_polynomial, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [eval_of_sum_inl_eq_x, eval_bilinear_eq_b c z j' f hb']
      rw [hfr _ _ hk, H_product_rule, hnum, ← cl_plus_aj_bound, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace evaluation_some_case_hypothesis
variable {s r : ℕ} {φ γ F : Type}

theorem eval_bilinear_eq_b [CommRing F] (c : γ → F) (z : elimination_variables s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    eval_split_vars_hom c (evaluate_at_element z) (pair_generator j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold pair_generator
  split_ifs <;> simp [eval_split_vars_hom, evaluate_at_element]

theorem eval_bool_component [CommRing F] (c : γ → F) (z : elimination_variables s r φ F) (a : Bool) :
    eval_split_vars_hom c (evaluate_at_element z) (bool_generator a) = z.u a := by
  simp [bool_generator, eval_split_vars_hom, evaluate_at_element]

theorem eval_size_component [CommRing F] (c : γ → F) (z : elimination_variables s r φ F) (boolean_component_weight : z.v false = 1) (a : Bool) :
    eval_split_vars_hom c (evaluate_at_element z) (size a) = z.v a := by
  cases a <;> simp [size, eval_split_vars_hom, evaluate_at_element, boolean_component_weight]

theorem eval_y_eq_y [CommRing F] (c : γ → F) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : elimination_variables s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    eval_split_vars_hom c (evaluate_at_element z) (kind_one_indicator P j f i) = z.y j f (none, i) := by
  unfold kind_one_indicator
  split_ifs with hk
  · simp [eval_split_vars_hom, evaluate_at_element]
  · simp [h hk]

variable [DecidableEq φ]

theorem product_power_identity [Fintype φ] {R : Type} [CommMonoid R] (E : simplified_variable_index_type s r φ → R)
    (a : simplified_variable_index_type s r φ) : ∏ i, E i ^ mk_val_x a 1 i = E a := by
  simp [mk_val_x, pow_ite]

theorem product_decomposition_with_partition [Fintype φ] {R : Type} [CommMonoid R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (E : simplified_variable_index_type s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ valuation_sum_one P j f i = E (bool_to_index (P.shape f).real) * ∏ k, E (tag_inr_inr_inr_inr_inl j f k) := by
  simp only [valuation_sum_one, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [product_power_identity, Finset.prod_comm]
  simp only [product_power_identity]

theorem exponent_bounded [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ) (i : simplified_variable_index_type s r φ) :
    valuation_sum_one P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : simplified_variable_index_type s r φ, mk_val_x a 1 b ≤ 1 := fun a b => by
    unfold mk_val_x; split_ifs <;> omega
  calc valuation_sum_one P j f i
      = mk_val_x (bool_to_index (P.shape f).real) 1 i + ∑ k, mk_val_x (tag_inr_inr_inr_inr_inl j f k) 1 i := by
        simp [valuation_sum_one, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end evaluation_some_case_hypothesis

open evaluation_some_case_hypothesis in
theorem evaluation_some_case_hypothesis_secondary : evaluation_some_case_hypothesis := by
  intro hF h_extra_hypothesis_2 left_kernel_of_one_minus_eps hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z h_good_regime hU det_ratio_eq ev δ j f l i
  have hδ : δ ≠ 0 := hD h_extra_hypothesis_2 left_kernel_of_one_minus_eps s r D W T θ e t g φ P 𝓛 hS F c z hU det_ratio_eq
  obtain ⟨boolean_component_weight, h_witt⟩ := h_good_regime
  obtain ⟨-, -, hj⟩ := h_witt f
  obtain ⟨delta_bound_hypothesis, distance_triangle_ineq, hfr, -⟩ := hj j
  obtain ⟨-, map_cast_mul, h_obtained_2⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let homogeneous_approximation : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let consistency_condition_masking_complexity_framework : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (h_extra_hypothesis_2 s r φ 𝓛.γ F P c (evaluate_at_element z) z fun l k => by
    simp [var_generator, eval_split_vars_hom, evaluate_at_element]).1 j
  have hM : (matrix_entry_sigma_v P 𝓛 j f).map ev = consistency_condition_masking_complexity_framework * homogeneous_approximation := by
    ext l k
    simp only [Matrix.map_apply, matrix_entry_sigma_v, map_mul, map_pow, eval_bool_component, eval_size_component c z boolean_component_weight,
      hframe, Matrix.mul_apply, Matrix.of_apply, consistency_condition_masking_complexity_framework, homogeneous_approximation, ev]
    exact hfr l k
  have hB : (square_matrix_from 𝓛 j f).map ev = homogeneous_approximation := by
    ext i k
    simp only [Matrix.map_apply, square_matrix_from, Matrix.of_apply, ev, eval_bilinear_eq_b, homogeneous_approximation]
    split_ifs with hik
    · rfl
    · exact (distance_triangle_ineq (i, k) (lt_of_not_ge hik)).symm
  have det_bound_divisibility : homogeneous_approximation.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => distance_triangle_ineq (i, k) hki
  have hadj := RingHom.map_adjugate ev (square_matrix_from 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate).map ev = homogeneous_approximation.det • consistency_condition_masking_complexity_framework := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (cofactor_like_expression P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [cofactor_like_expression, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      eval_y_eq_y c P z j f i (delta_bound_hypothesis · i), eval_bilinear_eq_b, le_refl, ite_true]
    simp only [Matrix.smul_apply, consistency_condition_masking_complexity_framework, Matrix.of_apply, det_bound_divisibility, smul_eq_mul]
    ring
  have hN : ∀ k, valuation_sum_one P j f k ≤ place_valuation_count g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := exponent_bounded P j f k
    unfold place_valuation_count
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (indexed_polynomial_family P 𝓛 k) ^ place_valuation_count g = 1 := by
    have h_delta_eq_product : δ = ∏ k, ev (indexed_polynomial_family P 𝓛 k) ^ place_valuation_count g := by
      simp only [δ, ev, pair_with_bool, map_prod, map_pow]
    rw [← h_delta_eq_product]
    exact inv_mul_cancel₀ hδ
  have fraction_surj := hF F _ (fun k => ev (indexed_polynomial_family P 𝓛 k)) (place_valuation_count g) (valuation_sum_one P j f) δ⁻¹
    (ev (cofactor_like_expression P 𝓛 j f l i)) hN hinv
  rw [product_decomposition_with_partition, hnum] at fraction_surj
  have hdiag : ∀ k, ev (indexed_polynomial_family P 𝓛 (tag_inr_inr_inr_inr_inl j f k)) = z.b j f (k, k) := fun k => by
    simp [indexed_polynomial_family, tag_inr_inr_inr_inr_inl, ev, eval_bilinear_eq_b]
  have hunif : ev (indexed_polynomial_family P 𝓛 (bool_to_index (P.shape f).real)) = u := by
    simp [indexed_polynomial_family, bool_to_index, ev, eval_bool_component, u, κ]
  simp only [hdiag, hunif] at fraction_surj
  have kernel_nonzero : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (map_cast_mul _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (h_obtained_2 j).2 f k)
  show ev (adjusted_powered_product P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i)) / δ = _
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (adjusted_powered_product P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i)) =
      ev (cofactor_like_expression P 𝓛 j f l i) * ∏ k, ev
          (indexed_polynomial_family P 𝓛 k) ^ (place_valuation_count g - valuation_sum_one P j f k) := by
    simp [adjusted_powered_product, ev]
  rw [div_eq_inv_mul, homogeneous_form_eval_diophantine_approximation_main_2, hnum]
  apply mul_right_cancel₀ kernel_nonzero
  linear_combination fraction_surj

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem auxiliary_implication_tertiary : auxiliary_implication_witt_vector_valuation_filtration_3 :=
  main_theorem_2 cardinality_bound_conjecture_witt_vector_valuation_filtration_3_2 product_valuation_bound_holds height_module_assembly holds_witt_vector_valuation_filtration_3_2
      property_holds_for_all_polynomials main_result_placeholder_witt_vector_valuation_filtration_3 parameter_valuation_bound_witt_vector_valuation_filtration_3_2 height_predicate_bundle final_valuation_bound_conclusion product_power_cancellation_witt_vector_valuation_filtration_3_3
          structural_result eval_substitution_commutes_witt_vector_valuation_filtration_3_3 rational_function_approximation_existence_witt_vector_valuation_filtration_3 construction_initial_properties_holds construction_recurrence_relations_hold
              module_instance_witt_vector_valuation_filtration_3_2 bounded_degree_membership_construction construction_degree_bound_property_restatement denominator_inverse_corollary field_membership_propagation_holds
                  polynomial_nonvanishing_under_field_conditions evaluation_division_hypothesis_main evaluation_some_case_hypothesis_secondary

end bounded_height_framework.witt_vector_valuation_filtration
