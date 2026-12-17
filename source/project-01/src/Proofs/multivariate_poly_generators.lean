import Proofs.monomial_elimination_data

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.polynomial_variable_generators
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

abbrev variable_index_type_polynomial_variable_generators (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ

abbrev simplified_variable_index_type (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def coeff_in_W_of_sum_mem (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def var_generator (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def bool_generator (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def pair_generator (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def kind_one_indicator (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def variable_bundle : subadditive_bound_class s r φ (Poly γ s r φ) :=
  ⟨coeff_in_W_of_sum_mem, var_generator, bool_generator, size, 0, 0, 0, pair_generator, 0⟩

def determinant_polynomial_polynomial_variable_generators (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.extend_derivations_to_adjoin (variable_bundle (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def labeled_matrix_polynomial (𝓛 : system_data (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (det_ratio_def fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def indexed_polynomial_family (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) : simplified_variable_index_type s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim coeff_in_W_of_sum_mem <| Sum.elim bool_generator <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => determinant_polynomial_polynomial_variable_generators P j) <| Sum.elim (fun q => pair_generator q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => labeled_matrix_polynomial 𝓛

def fin_to_finsupp_degree_vector (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def mk_n_pair [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, indexed_polynomial_family P 𝓛 i ^ fin_to_finsupp_degree_vector g

def choose_rep [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ) (k : simplified_variable_index_type s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, indexed_polynomial_family P 𝓛 i ^ (fin_to_finsupp_degree_vector g - k i)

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
def fst_component (l : Fin s ⊕ Fin r) : simplified_variable_index_type s r φ := .inl l
def tag_inr_inr_inr_inr_inl (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : simplified_variable_index_type s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end bounded_composition_main_development

section Values
variable [Fintype φ] [DecidableEq φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (D W T e t g : ℕ)

def poly_scaled_by_shape_exponent_neg (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  coeff_in_W_of_sum_mem l * bool_generator (P.shape f).real ^ (-(P.shape f).e l).toNat
def poly_scaled_by_shape_exponent_pos (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  bool_generator (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def matrix_entry_sigma_v (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => bool_generator (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.extend_derivations_to_adjoin (variable_bundle (γ := 𝓛.γ)) j l k
def square_matrix_from (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => pair_generator j f (i, k)
def cofactor_like_expression (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * kind_one_indicator P j f i * ∏ i', pair_generator j f (i', i')
def product_power_expression (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, coeff_in_W_of_sum_mem l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, pair_generator j f (i, i)) ^ (T - 2 * P.y j - 1)
def base_element_power_by_sign (f : φ) : Poly 𝓛.γ s r φ :=
  coeff_in_W_of_sum_mem P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def valuation_sum_one (j : Fin (s + 1)) (f : φ) : simplified_variable_index_type s r φ → ℕ :=
  mk_val_x (bool_to_index (P.shape f).real) 1 + ∑ i, mk_val_x (tag_inr_inr_inr_inr_inl j f i) 1
def valuation_with_D_W (j : Fin (s + 1)) (f : φ) : simplified_variable_index_type s r φ → ℕ :=
  mk_val_x (bool_to_index (P.shape f).real) ((P.shape f).valuation_log_sup D W) +
    if (P.shape f).real then mk_val_x tag_special_inr_inr_inl (P.G j) else 0

def matrix_entry_poly (j : Fin (s + 1)) (f : φ) : extended_variable_index s r → Poly 𝓛.γ s r φ :=
  let fr := choose_rep P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (bool_generator κ.real)) fun l => fr (mk_val_x (bool_to_index κ.real) (κ.e l).toNat)
      (poly_scaled_by_shape_exponent_neg P 𝓛 f l))
    (fun l => fr (mk_val_x (fst_component l) 1 + mk_val_x (bool_to_index κ.real) (-κ.e l).toNat) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (kind_one_indicator P j f q.2)) fun l => fr (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (pair_generator j f q)

def option_elim_polynomial (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (choose_rep P 𝓛 g 0 (base_element_power_by_sign P 𝓛 e t f)) fun j =>
    choose_rep P 𝓛 g (valuation_with_D_W P D W j f) (product_power_expression P 𝓛 D T j f)

open Classical in
def pair_option_polynomial (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (coeff_in_W_of_sum_mem l * var_generator l a)

def delta_family : multivariate_polynomial_data_witt_vector_valuation_filtration_3 𝓛.γ (variable_index_type_polynomial_variable_generators s r φ) (extended_variable_index s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) :=
  ⟨mk_n_pair P 𝓛 g, fun o f => matrix_entry_poly P 𝓛 g (o.getD 0) f, fun o f => option_elim_polynomial P 𝓛 D W T e t g o f,
    pair_option_polynomial 𝓛⟩

def build_evaluation_structure {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) : subadditive_bound_class s r φ R :=
  let ev := ring_hom_from_pq c x
  ⟨fun l => ev (coeff_in_W_of_sum_mem l), fun l k => ev (var_generator l k), fun a => ev (bool_generator a), fun a => ev (size a),
    fun f l => E * ev (matrix_entry_poly P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (matrix_entry_poly P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (matrix_entry_poly P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (pair_generator j f q), fun o f => E * ev (option_elim_polynomial P 𝓛 D W T e t g o f)⟩
end Values

def evaluate_at_element {F : Type} (z : subadditive_bound_class s r φ F) : variable_index_type_polynomial_variable_generators s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end bounded_height_framework_2.witt_vector_valuation_filtration.polynomial_variable_generators
