module

public import Proofs.tower_exponent_bounds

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

private theorem factorial_as_nat_rec_gaussian_theta_transformations (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem factorial_is_primrec_root_height_bounds_3 : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (factorial_as_nat_rec_gaussian_theta_transformations n).symm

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

private theorem computable_factorial_height_and_lattice_definitions_3 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  factorial_is_primrec_root_height_bounds_3.to_comp.comp hf

private theorem computable_add_one {f : α → ℕ} (hf : Computable f) :
    Computable fun a => f a + 1 :=
  computable_add_height_and_lattice_definitions hf (Computable.const 1)

private theorem computable_c_n_definition : Computable c_n_definition :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_pow_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) (computable_add_one Computable.id))
      (computable_pow_height_and_lattice_definitions (Computable.const 2) (computable_add_one Computable.id))

private theorem computable2_valuation_height_bounds_5_2 : Computable₂ tower_exponent_bound_valuation_height_bounds_5_3 := by
  have hA : Computable fun p : ℕ × ℕ => p.1 + 1 := computable_add_one Computable.fst
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := computable_add_one Computable.snd
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Computable f → Computable fun p => f p ^ 2 :=
    fun hf => computable_pow_height_and_lattice_definitions hf (Computable.const 2)
  have hQ : Computable fun p : ℕ × ℕ => 192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 :=
    computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const _) (hsq hA)) (hsq hn)
  have hE : Computable fun p : ℕ × ℕ => 24 * (p.1 + 1) * (p.2 + 1) :=
    computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 24) hA) hn
  have hB : Computable fun p : ℕ × ℕ =>
      3 * ((p.1 + 1) + 1 + (p.1 + 1) ^ 2) + 6 +
        3 ^ 25 * (192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2) ^ (24 * (p.1 + 1) * (p.2 + 1)) :=
    computable_add_height_and_lattice_definitions
      (computable_add_height_and_lattice_definitions
        (computable_mul_height_and_lattice_definitions (Computable.const 3)
          (computable_add_height_and_lattice_definitions (computable_add_one hA) (hsq hA)))
        (Computable.const 6))
      (computable_mul_height_and_lattice_definitions (Computable.const _) (computable_pow_height_and_lattice_definitions hQ hE))
  exact computable_pow_height_and_lattice_definitions (Computable.const 3) hB

private theorem computable2_valuation_height_bounds_5_3 : Computable₂ specialized_bound_function := by
  have hL : Computable fun p : ℕ × ℕ => tower_exponent_bound_valuation_height_bounds_5_3 combined_parameter_value p.2 :=
    computable2_valuation_height_bounds_5_2.comp (Computable.const combined_parameter_value) Computable.snd
  have hV : Computable fun p : ℕ × ℕ => scaled_function_d c_n_definition p.2 :=
    show Computable fun p : ℕ × ℕ => 320 * 3 ^ 44 * c_n_definition p.2 from
      computable_mul_height_and_lattice_definitions (Computable.const _) (computable_c_n_definition.comp Computable.snd)
  have h : Computable fun p : ℕ × ℕ => p.1.factorial *
      max (tower_exponent_bound_valuation_height_bounds_5_3 combined_parameter_value p.2 * (6 * (combined_parameter_value + 1) * (p.2 + 1)) ^ p.1)
        (scaled_function_d c_n_definition p.2 * (p.2 + 4) ^ p.1) :=
    computable_mul_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 Computable.fst)
      (computable_max_of_computable
        (computable_mul_height_and_lattice_definitions hL
          (computable_pow_height_and_lattice_definitions
            (computable_mul_height_and_lattice_definitions (Computable.const _) (computable_add_one Computable.snd))
            Computable.fst))
        (computable_mul_height_and_lattice_definitions hV
          (computable_pow_height_and_lattice_definitions (computable_add_height_and_lattice_definitions Computable.snd (Computable.const 4))
            Computable.fst)))
  exact h

private theorem computable2_valuation_height_bounds_5_4 : Computable₂ triple_bound_valuation_height_bounds_5 :=
  show Computable fun p : ℕ × ℕ => 3 * specialized_bound_function p.1 p.2 from
    computable_mul_height_and_lattice_definitions (Computable.const 3) computable2_valuation_height_bounds_5_3

theorem computability_of_explicit_constants_result : computability_of_explicit_constants :=
  ⟨computable2_valuation_height_bounds_5_2, computable2_valuation_height_bounds_5_3, computable2_valuation_height_bounds_5_4⟩

end valuation_height_bounds_4
