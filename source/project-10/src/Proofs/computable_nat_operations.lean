module
public import Proofs.sieve_weight_bounds
public import Proofs.computable_arith_fn
public import Proofs.computable_function_arithmetic

@[expose] public section

namespace valuation_height_bounds_4

variable {α : Type} [Primcodable α]

private theorem primrec2_pow_gaussian_theta_transformations : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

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

private theorem computable_nat_sub_local_density_root_counting {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_div_of_computable {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

private theorem computable_affine_of_computable {f : α → ℕ} (hf : Computable f) (a b : ℕ) :
    Computable fun x => a * f x + b :=
  computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const a) hf) (Computable.const b)

private theorem computable_two_pow_triangular {f : α → ℕ} (hf : Computable f) :
    Computable fun x => 2 ^ (f x * (f x - 1) / 2) :=
  computable_pow_height_and_lattice_definitions (Computable.const 2)
    (computable_div_of_computable (computable_mul_height_and_lattice_definitions hf (computable_nat_sub_local_density_root_counting hf (Computable.const 1)))
      (Computable.const 2))

private theorem computable_quadratic_bound_of_computable_K {K : ℕ → ℕ} (hK : Computable K) :
    Computable (quadratic_bound_K K) :=
  show Computable fun m : ℕ => 3888 * max (K (3 * m + 7)) 1 ^ 2 from
    computable_mul_height_and_lattice_definitions (Computable.const 3888)
      (computable_pow_height_and_lattice_definitions (computable_max_of_computable (hK.comp (computable_affine_of_computable Computable.id 3 7))
        (Computable.const 1)) (Computable.const 2))

private theorem computable_sieve_weight_formula (d s : ℕ) : Computable (sieve_weight_formula d s) :=
  show Computable fun k : ℕ => 2 ^ (k * (k - 1) / 2) * (d * s) ^ k from
    computable_mul_height_and_lattice_definitions (computable_two_pow_triangular Computable.id)
      (computable_pow_height_and_lattice_definitions (Computable.const _) Computable.id)

private theorem computable_sieve_error_term_triple_eval {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => sieve_error_term_def C P R t p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : ℕ × ℕ × ℕ => 2 * p.2.2 + 1 :=
    computable_affine_of_computable (Computable.snd.comp Computable.snd) 2 1
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (hC.comp Computable.fst hm)
    (Computable.const _)) (hP.comp hm)) (hR.comp (Computable.fst.comp Computable.snd))

private theorem computable_explicit_bound_coefficient (m l : ℕ) {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) : Computable (explicit_bound_coefficient m l C P) := by
  have hm : Computable fun n : ℕ => 4 * n + 3 := computable_affine_of_computable Computable.id 4 3
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const _)
    (computable_pow_height_and_lattice_definitions (computable_add_height_and_lattice_definitions Computable.id (Computable.const 1)) (Computable.const 2)))
    (hC.comp (Computable.const 0) hm)) (hP.comp hm)

private theorem computable_scaled_s_function_binary {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) (d : ℕ) :
    Computable₂ (scaled_s_function S d) := by
  have hS' : Computable fun p : ℕ × ℕ => S p.1 0 p.2 :=
    hS.comp (Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.snd))
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_two_pow_triangular Computable.fst) hS')
    (computable_pow_height_and_lattice_definitions (Computable.const _) (computable_nat_sub_local_density_root_counting Computable.fst (Computable.const 1)))

private theorem computable_power_factor_unary (d : ℕ) :
    Computable (power_factor d) :=
  computable_mul_height_and_lattice_definitions (computable_two_pow_triangular Computable.id)
    (computable_pow_height_and_lattice_definitions (Computable.const _) (computable_nat_sub_local_density_root_counting Computable.id (Computable.const 1)))

private theorem computable_combined_bound_triple (m l : ℕ) {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => combined_bound_valuation_height_bounds_5_4 m l C P R t p.1 p.2.1 p.2.2 :=
  computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (Computable.const 1) (computable_sieve_error_term_triple_eval hC hP hR t))
    ((computable_explicit_bound_coefficient m l hC hP).comp (Computable.snd.comp Computable.snd))

private theorem computable_scaled_discriminant_bound {D : ℕ → ℕ} (hD : Computable D) :
    Computable (scaled_discriminant_bound D) :=
  computable_mul_height_and_lattice_definitions hD (Computable.const _)

private theorem computable_scaled_s_bound_triple {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => scaled_s_bound S p.1 p.2.1 p.2.2 :=
  computable_mul_height_and_lattice_definitions hS (Computable.const _)

theorem main_computability_package_result : computability_package_for_k := by
  intro K hK
  have hC : Computable₂ specialized_bound_function := computability_of_explicit_constants_result.2.1
  have hP := computable_quadratic_bound_of_computable_K hK
  have hR : Computable (k_height_function K) := computable_sieve_weight_formula _ _
  have hS : Computable fun p : ℕ × ℕ × ℕ => k_combined_bound_fn K p.1 p.2.1 p.2.2 :=
    computable_sieve_error_term_triple_eval hC hP hR _
  exact ⟨hS, computable_explicit_bound_coefficient _ _ hC hP, computable_scaled_s_function_binary hS _, hR,
    computable_power_factor_unary _, computable_combined_bound_triple _ _ hC hP hR _,
    computable_scaled_discriminant_bound (computability_conditions_hold.2.2.2 K hK),
    computable_scaled_s_bound_triple hS⟩

end valuation_height_bounds_4
