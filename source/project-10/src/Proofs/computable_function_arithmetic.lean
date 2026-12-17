module

public import Proofs.explicit_septic_bound

@[expose] public section

namespace valuation_height_bounds_4

variable {α : Type} [Primcodable α]

private theorem primrec2_pow_gaussian_theta_transformations : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec2_pow_gaussian_theta_transformations.to_comp.comp hf hg

private theorem computable_max_of_computable {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_affine_of_computable (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const a) Computable.id) (Computable.const b)

private theorem computable_add_one : Computable fun n : ℕ => n + 1 :=
  computable_add_height_and_lattice_definitions Computable.id (Computable.const 1)

private theorem computable_composition_with_linear {C : ℕ → ℕ} (hC : Computable C) (a b : ℕ) :
    Computable fun n : ℕ => C (a * n + b) :=
  hC.comp (computable_affine_of_computable a b)

private theorem computable_c_n_definition : Computable c_n_definition :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_pow_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) computable_add_one)
      (computable_pow_height_and_lattice_definitions (Computable.const 2) computable_add_one)

private theorem computable_squared_c_at_odd {C : ℕ → ℕ} (hC : Computable C) :
    Computable (squared_c_at_odd C) :=
  show Computable fun n : ℕ => C (2 * n + 1) ^ 2 from
    computable_pow_height_and_lattice_definitions (computable_composition_with_linear hC 2 1) (Computable.const 2)

private theorem computable_scaled_product_64 {S C : ℕ → ℕ} (hS : Computable S)
    (hC : Computable C) : Computable (scaled_product_64 S C) :=
  show Computable fun n : ℕ => 64 * S (4 * n + 3) * C (4 * n + 3) from
    computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 64) (computable_composition_with_linear hS 4 3))
      (computable_composition_with_linear hC 4 3)

private theorem computable_composite_bound_function : Computable composite_bound_function_valuation_height_bounds_5 :=
  computable_scaled_product_64 (computable_squared_c_at_odd computable_c_n_definition)
    computable_c_n_definition

private theorem computable_polynomial_cusp_bound (c : ℕ) {P : ℕ → ℕ} (hP : Computable P) :
    Computable (polynomial_cusp_bound c P) :=
  show Computable fun n : ℕ => 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1) from
    computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const _)
      (computable_pow_height_and_lattice_definitions computable_add_one (Computable.const 2)))
      (computable_composition_with_linear hP 2 1)

private theorem computable_composite_cusp_bound : Computable composite_cusp_bound :=
  computable_polynomial_cusp_bound scaled_log_bound_valuation_height_bounds_5 computable_composite_bound_function

private theorem computable_explicit_septic_bound_K {K : ℕ → ℕ} (hK : Computable K) :
    Computable (explicit_septic_bound_K K) :=
  show Computable fun m : ℕ => 6 ^ 12 * 36 ^ 7 * max (K (36 * m + 40)) 1 ^ 7 from
    computable_mul_height_and_lattice_definitions (Computable.const _)
      (computable_pow_height_and_lattice_definitions (computable_max_of_computable (computable_composition_with_linear hK 36 40) (Computable.const 1))
        (Computable.const 7))

private theorem computable_explicit_bound_formula (c : ℕ) {P S : ℕ → ℕ} (hP : Computable P)
    (hS : Computable S) : Computable (explicit_bound_formula_valuation_height_bounds_5_3 c P S) :=
  show Computable fun n : ℕ => 80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1) from
    computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const _)
      (computable_mul_height_and_lattice_definitions (Computable.const 72)
        (computable_pow_height_and_lattice_definitions computable_add_one (Computable.const 2))))
      (computable_composition_with_linear hP 3 2)) (computable_add_height_and_lattice_definitions hS (Computable.const 1))

theorem computability_conditions_hold : computability_conditions :=
  ⟨computable_c_n_definition, computable_composite_bound_function, computable_composite_cusp_bound,
    fun _ hK => computable_explicit_bound_formula scaled_log_bound_valuation_height_bounds_5 computable_composite_bound_function
      (computable_explicit_septic_bound_K hK)⟩

end valuation_height_bounds_4
