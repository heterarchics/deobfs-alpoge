import Proofs.multivariate_poly_generators

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

def bounded_complexity_condition_witt_vector_valuation_filtration_3 {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (𝓛 : system_data (Fin s) r) : Prop :=
  P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g ∧ 𝓛.size_bound_class g ∧ s + r + D + W + T + e + t + card φ ≤ g

def variable_index_cardinality_cubic_bound : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (variable_index_type_polynomial_variable_generators s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def product_valuation_bound_witt_vector_valuation_filtration_3 : Prop := polynomial_l1_norm_height → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), bounded_height_number_field_conditions b a → (∀ i, bounded_height_number_field_conditions B (F i)) →
    bounded_height_number_field_conditions (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def polynomial_height_bounds_3 : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ i, bounded_height_number_field_conditions (3 * (g + 2) ^ 2) (indexed_polynomial_family P 𝓛 i)

def main_valuation_bounds : Prop := polynomial_l1_norm_height → product_valuation_bound_witt_vector_valuation_filtration_3 → polynomial_height_bounds_3 →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
    bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 → bounded_height_number_field_conditions ((g + 2) ^ 20) (mk_n_pair P 𝓛 g) ∧
      ∀ k a, bounded_height_number_field_conditions ((g + 2) ^ 4) a → bounded_height_number_field_conditions ((g + 2) ^ 20) (choose_rep P 𝓛 g k a)

def ball_containment_degree : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, bounded_height_number_field_conditions ((g + 2) ^ 4) (coeff_in_W_of_sum_mem (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), bounded_height_number_field_conditions ((g + 2) ^ 4) (var_generator (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, bounded_height_number_field_conditions ((g + 2) ^ 4) (bool_generator (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, bounded_height_number_field_conditions ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), bounded_height_number_field_conditions ((g + 2) ^ 4) (pair_generator (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, bounded_height_number_field_conditions ((g + 2) ^ 4) (kind_one_indicator (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, bounded_height_number_field_conditions ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) ∧
    (∀ f l, bounded_height_number_field_conditions ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) ∧ ∀ f, bounded_height_number_field_conditions ((g + 2) ^ 4) (base_element_power_by_sign P 𝓛 e t f)

def cross_term_valuation_bound_witt_vector_valuation_filtration_3 : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ j f l i, bounded_height_number_field_conditions ((g + 2) ^ 4) (cofactor_like_expression P 𝓛 j f l i)

def ball_containment_grade_bounds : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ j f, bounded_height_number_field_conditions ((g + 2) ^ 4) (product_power_expression P 𝓛 D T j f)

def polynomial_height_bounds_2_2 : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ i, bounded_height_number_field_conditions ((g + 2) ^ 20) (pair_option_polynomial (φ := φ) 𝓛 i)

def final_valuation_conclusion : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
    (∀ k a, bounded_height_number_field_conditions ((g + 2) ^ 4) a → bounded_height_number_field_conditions ((g + 2) ^ 20) (choose_rep P 𝓛 g k a)) →
    (∀ a, bounded_height_number_field_conditions ((g + 2) ^ 4) (bool_generator (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, bounded_height_number_field_conditions ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), bounded_height_number_field_conditions ((g + 2) ^ 4) (pair_generator (γ := 𝓛.γ) j f q)) →
    (∀ j f i, bounded_height_number_field_conditions ((g + 2) ^ 4) (kind_one_indicator (γ := 𝓛.γ) P j f i)) →
    (∀ f l, bounded_height_number_field_conditions ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) →
    (∀ f l, bounded_height_number_field_conditions ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) → (∀ f, bounded_height_number_field_conditions ((g + 2) ^ 4) (base_element_power_by_sign P 𝓛 e t f)) →
    (∀ j f l i, bounded_height_number_field_conditions ((g + 2) ^ 4) (cofactor_like_expression P 𝓛 j f l i)) →
    (∀ j f, bounded_height_number_field_conditions ((g + 2) ^ 4) (product_power_expression P 𝓛 D T j f)) →
    (∀ j f i, bounded_height_number_field_conditions ((g + 2) ^ 20) (matrix_entry_poly P 𝓛 g j f i)) ∧
      ∀ o f, bounded_height_number_field_conditions ((g + 2) ^ 20) (option_elim_polynomial P 𝓛 D W T e t g o f)

def product_power_cancellation_witt_vector_valuation_filtration_3_2 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def eval_polynomial_commute : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (c : γ → R)
  (x : variable_index_type_polynomial_variable_generators s r φ → R) (z : subadditive_bound_class s r φ R), (∀ l k, z.ν l k = ring_hom_from_pq c x (var_generator l k)) →
    (∀ j l k, ring_hom_from_pq c x (P.extend_derivations_to_adjoin (variable_bundle (γ := γ)) j l k) = P.extend_derivations_to_adjoin z j l k) ∧
      ∀ j, ring_hom_from_pq c x (determinant_polynomial_polynomial_variable_generators (γ := γ) P j) = ((P.extend_derivations_to_adjoin z j).submatrix finSumFinEquiv.symm id).det

def polynomial_subst_rename_commute : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : system_data (Fin s) r)
  (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R),
    eval (fun l => ring_hom_from_pq c x (coeff_in_W_of_sum_mem l)) (det_ratio_def fun i => subst c (𝓛.ρ i)) =
      ring_hom_from_pq c x (labeled_matrix_polynomial (φ := φ) 𝓛)

def vector_substitution_evaluation : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : system_data (Fin s) r)
  (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (z : subadditive_bound_class s r φ R), (∀ l, z.x l = ring_hom_from_pq c x (coeff_in_W_of_sum_mem l)) →
    (∀ l k, z.ν l k = ring_hom_from_pq c x (var_generator l k)) →
      ∀ i, kernel_eval_hom (fun i => subst c (𝓛.ρ i)) z i = ring_hom_from_pq c x (pair_option_polynomial (φ := φ) 𝓛 i)

def valuation_evaluation_identities : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1 → let z := build_evaluation_structure P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def product_exponent_decomposition : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1 → let z := build_evaluation_structure P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.extend_derivations_to_adjoin z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def valuation_product_bounds : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1 → let z := build_evaluation_structure P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.valuation_log_sup D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def polynomial_degree_bound_evaluation : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → polynomial_subst_rename_commute → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
  bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  (∀ k a, bounded_height_number_field_conditions ((g + 2) ^ 4) a → bounded_height_number_field_conditions ((g + 2) ^ 20) (choose_rep P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * ring_hom_from_pq c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := build_evaluation_structure P 𝓛 D W T e t g c x E
    P.lifting_hypotheses z q' ∧ q' (eval z.x (det_ratio_def fun i => subst c (𝓛.ρ i)))

def construction_degree_bound_property : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  (∀ k a, bounded_height_number_field_conditions ((g + 2) ^ 4) a → bounded_height_number_field_conditions ((g + 2) ^ 20) (choose_rep P 𝓛 g k a)) →
  (∀ j f i, bounded_height_number_field_conditions ((g + 2) ^ 20) (matrix_entry_poly P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * ring_hom_from_pq c x A
    P.elimination_full_membership (build_evaluation_structure P 𝓛 D W T e t g c x E) q

def denominator_inverse : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1 → let z := build_evaluation_structure P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * ring_hom_from_pq c x (option_elim_polynomial P 𝓛 D W T e t g j f) ∧
      ∀ i, P.indicator_map z j f i = E * ring_hom_from_pq c x (matrix_entry_poly P 𝓛 g (j.getD 0) f i)

def field_membership_propagation : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : subadditive_bound_class s r φ F)
  (q : F → Prop), P.elimination_full_membership z q → ∀ l, q (evaluate_at_element z l)

def embedded_vector_evaluation : Prop := eval_polynomial_commute → polynomial_subst_rename_commute → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : subadditive_bound_class s r φ F), P.lifting_hypotheses z (· ≠ 0) →
    eval z.x (det_ratio_def fun i => subst c (𝓛.ρ i)) ≠ 0 → ring_hom_from_pq c (evaluate_at_element z) (mk_n_pair P 𝓛 g) ≠ 0

def polynomial_evaluation_recovery : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → polynomial_subst_rename_commute → embedded_vector_evaluation → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
  bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : subadditive_bound_class s r φ F), P.tendsto_cubic_bound z D W T e t → P.lifting_hypotheses z (· ≠ 0) →
    eval z.x (det_ratio_def fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := ring_hom_from_pq c (evaluate_at_element z); let δ := ev (mk_n_pair P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (matrix_entry_poly P 𝓛 g j f (.inl (.inl (.inl o)))) / δ = P.indicator_map z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (matrix_entry_poly P 𝓛 g j f (.inl (.inl (.inr l)))) / δ = P.indicator_map z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (matrix_entry_poly P 𝓛 g j f (.inl (.inr (none, i)))) / δ = P.indicator_map z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (matrix_entry_poly P 𝓛 g j f (.inr o)) / δ = P.indicator_map z j f (.inr o)) ∧
      ∀ o, ev (option_elim_polynomial P 𝓛 D W T e t g o f) / δ = z.β o f

def ratio_formula_some_case : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → polynomial_subst_rename_commute → embedded_vector_evaluation → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
  bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : subadditive_bound_class s r φ F), P.tendsto_cubic_bound z D W T e t → P.lifting_hypotheses z (· ≠ 0) →
    eval z.x (det_ratio_def fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := ring_hom_from_pq c (evaluate_at_element z); let δ := ev (mk_n_pair P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (matrix_entry_poly P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end bounded_height_framework_2.witt_vector_valuation_filtration
