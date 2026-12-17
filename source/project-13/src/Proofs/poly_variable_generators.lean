import Proofs.witt_vector_filtration_12

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.polynomial_variable_generators
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

abbrev variable_index_type_polynomial_variable_generators (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ

abbrev simplified_variable_index_type (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def single_entry_row (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def var_generator (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def bool_generator (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def pair_generator (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def kind_one_indicator (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def variable_bundle : elimination_variables s r φ (Poly γ s r φ) :=
  ⟨single_entry_row, var_generator, bool_generator, size, 0, 0, 0, pair_generator, 0⟩

def determinant_polynomial_polynomial_variable_generators (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.param_matrix (variable_bundle (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def labeled_matrix_polynomial (𝓛 : system_data (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (jacobian_matrix_outside_set fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def indexed_polynomial_family (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) : simplified_variable_index_type s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim single_entry_row <| Sum.elim bool_generator <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => determinant_polynomial_polynomial_variable_generators P j) <| Sum.elim (fun q => pair_generator q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => labeled_matrix_polynomial 𝓛

def place_valuation_count (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def pair_with_bool [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, indexed_polynomial_family P 𝓛 i ^ place_valuation_count g

def adjusted_powered_product [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ) (k : simplified_variable_index_type s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, indexed_polynomial_family P 𝓛 i ^ (place_valuation_count g - k i)

instance decidable_eq_index_type [DecidableEq φ] : DecidableEq (simplified_variable_index_type s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance decidable_eq_extended_index [DecidableEq φ] : DecidableEq (variable_index_type_polynomial_variable_generators s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section bounded_composition_main_development
variable [DecidableEq φ]
def mk_val_x (i : simplified_variable_index_type s r φ) (n : ℕ) : simplified_variable_index_type s r φ → ℕ := fun i' => if i' = i then n else 0
def bool_to_index (a : Bool) : simplified_variable_index_type s r φ := .inr (.inl a)
def tag_special_inr_inr_inl : simplified_variable_index_type s r φ := .inr (.inr (.inl ()))
def tag_inl_embedding (l : Fin s ⊕ Fin r) : simplified_variable_index_type s r φ := .inl l
def tag_inr_inr_inr_inr_inl (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : simplified_variable_index_type s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end bounded_composition_main_development

section Values
variable [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (D W T e t g : ℕ)

def poly_scaled_by_shape_exponent_neg (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  single_entry_row l * bool_generator (P.shape f).real ^ (-(P.shape f).e l).toNat
def poly_scaled_by_shape_exponent_pos (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  bool_generator (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def matrix_entry_sigma_v (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => bool_generator (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.param_matrix (variable_bundle (γ := 𝓛.γ)) j l k
def square_matrix_from (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => pair_generator j f (i, k)
def cofactor_like_expression (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * kind_one_indicator P j f i * ∏ i', pair_generator j f (i', i')
def diagonal_product_polynomial (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, single_entry_row l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      pair_generator j f (i, i)) ^ (T - 2 * P.y j - 1)
def base_element_power_by_sign (f : φ) : Poly 𝓛.γ s r φ :=
  single_entry_row P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def valuation_sum_one (j : Fin (s + 1)) (f : φ) : simplified_variable_index_type s r φ → ℕ :=
  mk_val_x (bool_to_index (P.shape f).real) 1 + ∑ i, mk_val_x (tag_inr_inr_inr_inr_inl j f i) 1
def valuation_with_D_W (j : Fin (s + 1)) (f : φ) : simplified_variable_index_type s r φ → ℕ :=
  mk_val_x (bool_to_index (P.shape f).real) ((P.shape f).monomial_kind_degree D W) +
    if (P.shape f).real then mk_val_x tag_special_inr_inr_inl (P.G j) else 0

def case_split_polynomial_polynomial_variable_generators (j : Fin (s + 1)) (f : φ) : index_type_for_evaluation s r → Poly 𝓛.γ s r φ :=
  let fr := adjusted_powered_product P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (bool_generator κ.real)) fun l => fr (mk_val_x (bool_to_index κ.real) (κ.e l).toNat)
      (poly_scaled_by_shape_exponent_neg P 𝓛 f l))
    (fun l => fr (mk_val_x (tag_inl_embedding l) 1 + mk_val_x (bool_to_index κ.real) (-κ.e l).toNat)
        (poly_scaled_by_shape_exponent_pos P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (kind_one_indicator P j f q.2)) fun l =>
        fr (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (pair_generator j f q)

def option_elim_polynomial (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (adjusted_powered_product P 𝓛 g 0 (base_element_power_by_sign P 𝓛 e t f)) fun j =>
    adjusted_powered_product P 𝓛 g (valuation_with_D_W P D W j f) (diagonal_product_polynomial P 𝓛 D T j f)

open Classical in
def pair_option_polynomial (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (single_entry_row l * var_generator l a)

def delta_family : multivariate_polynomial_data_witt_vector_valuation_filtration_3 𝓛.γ (variable_index_type_polynomial_variable_generators s r φ) (index_type_for_evaluation s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨pair_with_bool P 𝓛 g, fun o f => case_split_polynomial_polynomial_variable_generators P 𝓛 g (o.getD 0) f, fun o f =>
      option_elim_polynomial P 𝓛 D W T e t g o f,
    pair_option_polynomial 𝓛⟩

def evaluation_structure_polynomial_variable_generators {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) :
    elimination_variables s r φ R :=
  let ev := eval_split_vars_hom c x
  ⟨fun l => ev (single_entry_row l), fun l k => ev (var_generator l k), fun a => ev (bool_generator a), fun a => ev (size a),
    fun f l => E * ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (pair_generator j f q), fun o f => E * ev (option_elim_polynomial P 𝓛 D W T e t g o f)⟩
end Values

def evaluate_at_element {F : Type} (z : elimination_variables s r φ F) : variable_index_type_polynomial_variable_generators s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end bounded_height_framework.witt_vector_valuation_filtration.polynomial_variable_generators

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

def bounded_complexity_condition_witt_vector_valuation_filtration_3 {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (𝓛 : system_data (Fin s) r) : Prop :=
  P.parameter_constraints_structure_lattice_approximation_construction W T θ g ∧ 𝓛.size_parameter_class g ∧ s + r + D + W + T + e + t + card φ ≤ g

def variable_index_cardinality_cubic_bound : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (variable_index_type_polynomial_variable_generators s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def product_valuation_bound_witt_vector_valuation_filtration_3 : Prop := polynomial_l1_norm_height → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), main_estimates_and_descent b a → (∀ i, main_estimates_and_descent B (F i)) →
    main_estimates_and_descent (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def polynomial_height_bounds_3 : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ i, main_estimates_and_descent (3 * (g + 2) ^ 2) (indexed_polynomial_family P 𝓛 i)

def main_valuation_bounds : Prop := polynomial_l1_norm_height → product_valuation_bound_witt_vector_valuation_filtration_3 → polynomial_height_bounds_3 →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
    bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 → main_estimates_and_descent ((g + 2) ^ 20) (pair_with_bool P 𝓛 g) ∧
      ∀ k a, main_estimates_and_descent ((g + 2) ^ 4) a → main_estimates_and_descent ((g + 2) ^ 20) (adjusted_powered_product P 𝓛 g k a)

def integrality_hypothesis : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, main_estimates_and_descent ((g + 2) ^ 4) (single_entry_row (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), main_estimates_and_descent ((g + 2) ^ 4) (var_generator (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, main_estimates_and_descent ((g + 2) ^ 4) (bool_generator (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, main_estimates_and_descent ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        main_estimates_and_descent ((g + 2) ^ 4) (pair_generator (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, main_estimates_and_descent ((g + 2) ^ 4) (kind_one_indicator (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, main_estimates_and_descent ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) ∧
    (∀ f l, main_estimates_and_descent ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) ∧ ∀ f,
        main_estimates_and_descent ((g + 2) ^ 4) (base_element_power_by_sign P 𝓛 e t f)

def cross_term_valuation_bound_witt_vector_valuation_filtration_3 : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ j f l i, main_estimates_and_descent ((g + 2) ^ 4) (cofactor_like_expression P 𝓛 j f l i)

def ball_containment_grade_bounds : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ j f, main_estimates_and_descent ((g + 2) ^ 4) (diagonal_product_polynomial P 𝓛 D T j f)

def polynomial_height_bounds_2_2 : Prop := polynomial_l1_norm_height → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
    ∀ i, main_estimates_and_descent ((g + 2) ^ 20) (pair_option_polynomial (φ := φ) 𝓛 i)

def integrality_propagation_hypothesis : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
    (∀ k a, main_estimates_and_descent ((g + 2) ^ 4) a → main_estimates_and_descent ((g + 2) ^ 20) (adjusted_powered_product P 𝓛 g k a)) →
    (∀ a, main_estimates_and_descent ((g + 2) ^ 4) (bool_generator (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, main_estimates_and_descent ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        main_estimates_and_descent ((g + 2) ^ 4) (pair_generator (γ := 𝓛.γ) j f q)) →
    (∀ j f i, main_estimates_and_descent ((g + 2) ^ 4) (kind_one_indicator (γ := 𝓛.γ) P j f i)) →
    (∀ f l, main_estimates_and_descent ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) →
    (∀ f l, main_estimates_and_descent ((g + 2) ^ 4) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) →
        (∀ f, main_estimates_and_descent ((g + 2) ^ 4) (base_element_power_by_sign P 𝓛 e t f)) →
    (∀ j f l i, main_estimates_and_descent ((g + 2) ^ 4) (cofactor_like_expression P 𝓛 j f l i)) →
    (∀ j f, main_estimates_and_descent ((g + 2) ^ 4) (diagonal_product_polynomial P 𝓛 D T j f)) →
    (∀ j f i, main_estimates_and_descent ((g + 2) ^ 20) (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f i)) ∧
      ∀ o f, main_estimates_and_descent ((g + 2) ^ 20) (option_elim_polynomial P 𝓛 D W T e t g o f)

def product_power_cancellation_witt_vector_valuation_filtration_3_2 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def eval_polynomial_commute : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (c : γ → R)
  (x : variable_index_type_polynomial_variable_generators s r φ → R) (z : elimination_variables s r φ R), (∀ l k, z.ν l k = eval_split_vars_hom c x (var_generator l k)) →
    (∀ j l k, eval_split_vars_hom c x (P.param_matrix (variable_bundle (γ := γ)) j l k) = P.param_matrix z j l k) ∧
      ∀ j, eval_split_vars_hom c x (determinant_polynomial_polynomial_variable_generators (γ := γ) P j) = ((P.param_matrix z j).submatrix finSumFinEquiv.symm id).det

def polynomial_subst_rename_commute : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : system_data (Fin s) r)
  (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R),
    eval (fun l => eval_split_vars_hom c x (single_entry_row l)) (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i)) =
      eval_split_vars_hom c x (labeled_matrix_polynomial (φ := φ) 𝓛)

def vector_substitution_evaluation : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : system_data (Fin s) r)
  (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (z : elimination_variables s r φ R), (∀ l, z.x l = eval_split_vars_hom c x (single_entry_row l)) →
    (∀ l k, z.ν l k = eval_split_vars_hom c x (var_generator l k)) →
      ∀ i, kernel_eval_map (fun i => subst c (𝓛.ρ i)) z i = eval_split_vars_hom c x (pair_option_polynomial (φ := φ) 𝓛 i)

def valuation_evaluation_identities : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1 → let z := evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def main_identity_hypothesis : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
      bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1 → let z := evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.param_matrix z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def valuation_product_bounds : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1 → let z := evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.monomial_kind_degree D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def polynomial_degree_bound_evaluation : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → polynomial_subst_rename_commute → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
  bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  (∀ k a, main_estimates_and_descent ((g + 2) ^ 4) a → main_estimates_and_descent ((g + 2) ^ 20) (adjusted_powered_product P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * eval_split_vars_hom c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E
    P.large_parameters_hypotheses z q' ∧ q' (eval z.x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i)))

def construction_degree_bound_property : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  (∀ k a, main_estimates_and_descent ((g + 2) ^ 4) a → main_estimates_and_descent ((g + 2) ^ 20) (adjusted_powered_product P 𝓛 g k a)) →
  (∀ j f i, main_estimates_and_descent ((g + 2) ^ 20) (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * eval_split_vars_hom c x A
    P.predicate_q_holds_on_all_constructions (evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E) q

def denominator_inverse : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r), bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R),
    eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1 → let z := evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * eval_split_vars_hom c x (option_elim_polynomial P 𝓛 D W T e t g j f) ∧
      ∀ i, P.indicator_map z j f i = E * eval_split_vars_hom c x (case_split_polynomial_polynomial_variable_generators P 𝓛 g (j.getD 0) f i)

def field_membership_propagation : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : elimination_variables s r φ F)
  (q : F → Prop), P.predicate_q_holds_on_all_constructions z q → ∀ l, q (evaluate_at_element z l)

def nonvanishing_hypothesis : Prop := eval_polynomial_commute → polynomial_subst_rename_commute → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
      bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : elimination_variables s r φ F), P.large_parameters_hypotheses z (· ≠ 0) →
    eval z.x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i)) ≠ 0 → eval_split_vars_hom c (evaluate_at_element z) (pair_with_bool P 𝓛 g) ≠ 0

def polynomial_evaluation_recovery : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → polynomial_subst_rename_commute → nonvanishing_hypothesis →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
  bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : elimination_variables s r φ F), P.tendsto_cubic_bound z D W T e t →
      P.large_parameters_hypotheses z (· ≠ 0) →
    eval z.x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := eval_split_vars_hom c (evaluate_at_element z); let δ := ev (pair_with_bool P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.indicator_map z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.indicator_map z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.indicator_map z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f (.inr o)) / δ = P.indicator_map z j f (.inr o)) ∧
      ∀ o, ev (option_elim_polynomial P 𝓛 D W T e t g o f) / δ = z.β o f

def evaluation_some_case_hypothesis : Prop := product_power_cancellation_witt_vector_valuation_filtration_3_2 → eval_polynomial_commute → polynomial_subst_rename_commute → nonvanishing_hypothesis →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
  bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : elimination_variables s r φ F), P.tendsto_cubic_bound z D W T e t →
      P.large_parameters_hypotheses z (· ≠ 0) →
    eval z.x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := eval_split_vars_hom c (evaluate_at_element z); let δ := ev (pair_with_bool P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (case_split_polynomial_polynomial_variable_generators P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

theorem main_theorem_2 (hcard : variable_index_cardinality_cubic_bound) (hfb : product_valuation_bound_witt_vector_valuation_filtration_3)
    (select_local_pick_structure : polynomial_height_bounds_3) (hdb : main_valuation_bounds) (hln : integrality_hypothesis)
    (derivation_valuation_transfer_from_hypotheses : cross_term_valuation_bound_witt_vector_valuation_filtration_3) (hgn : ball_containment_grade_bounds) (computable_bound_existence_established : polynomial_height_bounds_2_2) (h_remainder_6 : integrality_propagation_hypothesis)
    (hfe : product_power_cancellation_witt_vector_valuation_filtration_3_2) (hfr : eval_polynomial_commute) (poly_subst_rename : polynomial_subst_rename_commute) (hasFDeriv_re_of_hasDerivAt : vector_substitution_evaluation)
    (hul : valuation_evaluation_identities) (huf : main_identity_hypothesis) (h_valuation_bounds : valuation_product_bounds)
    (h_u_le_pow13 : polynomial_degree_bound_evaluation) (h_u_fourth_bound : construction_degree_bound_property) (h_product_bound_4 : denominator_inverse) (hfp : field_membership_propagation)
    (hfd : nonvanishing_hypothesis) (hfl : polynomial_evaluation_recovery) (hfc : evaluation_some_case_hypothesis) : auxiliary_implication_witt_vector_valuation_filtration_3 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_set_eq_singleton : bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, fraction_surj⟩ := hdb hL hfb select_local_pick_structure s r D W T θ e t g φ P 𝓛 h_set_eq_singleton
  obtain ⟨-, -, hu, boolean_component_weight, distance_triangle_ineq, delta_bound_hypothesis, hloc, hinv, multi_index_state_construction⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton
  obtain ⟨h_p_divides, cl_plus_aj_bound⟩ := h_remainder_6 s r D W T θ e t g φ P 𝓛 fraction_surj hu boolean_component_weight distance_triangle_ineq delta_bound_hypothesis hloc hinv multi_index_state_construction
    (derivation_valuation_transfer_from_hypotheses hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton) (hgn hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton)
  refine ⟨variable_index_type_polynomial_variable_generators s r φ, inferInstance, delta_family P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_p_divides _ _ _, fun j f => cl_plus_aj_bound _ _, computable_bound_existence_established hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE
    have h_result_4 := h_valuation_bounds hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE
    have hu' := h_u_le_pow13 hfe hfr poly_subst_rename s r D W T θ e t g φ P 𝓛 h_set_eq_singleton fraction_surj R c x E hE
    refine ⟨evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_result_4 f j⟩⟩⟩, hu'.1, hu'.2,
      h_u_fourth_bound hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton fraction_surj h_p_divides R c x E hE,
      h_product_bound_4 hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE,
      hasFDeriv_re_of_hasDerivAt s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU left_kernel_of_one_minus_eps hE
    have hδ := hfd hfr poly_subst_rename s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hU left_kernel_of_one_minus_eps
    have hfl_result := hfl hfe hfr poly_subst_rename hfd s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hF hU left_kernel_of_one_minus_eps
    have hcol := hfc hfe hfr poly_subst_rename hfd s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hF hU left_kernel_of_one_minus_eps
    refine ⟨evaluate_at_element z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hfl_result (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hasFDeriv_re_of_hasDerivAt s r φ F 𝓛 c (evaluate_at_element z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hfl_result (j.getD 0) f).1 o
      · exact (hfl_result (j.getD 0) f).2.1 l
      · exact (hfl_result (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hfl_result (j.getD 0) f).2.2.2.1 o
    · simp [single_entry_row, evaluate_at_element, eval_split_vars_hom]
    · simp [var_generator, evaluate_at_element, eval_split_vars_hom]

end bounded_height_framework.witt_vector_valuation_filtration

end
