module
public import Proofs.unit_equation_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

variable {α : Type} [Primcodable α]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem finset_sum_as_nat_rec_computable_height_bounds_2 (f : ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), f e =
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k s => f (k + 1) + s) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm]

private theorem finite_sum_computable {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun d => ∑ e ∈ Finset.range (d + 1), f e := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => f (q.1 + 1) + q.2 :=
    computable_add_height_and_lattice_definitions (hf.comp (computable_add_height_and_lattice_definitions (Computable.fst.comp Computable.snd)
      (Computable.const 1))) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) step).of_eq fun d =>
    (finset_sum_as_nat_rec_computable_height_bounds_2 f d).symm

private theorem height_count_bound_computability : Computable₂ height_count_bound_valuation_height_bounds_5 :=
  show Computable fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) from
    computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (Computable.const 3) Computable.snd)
      (computable_mul_height_and_lattice_definitions Computable.fst
        (computable_pow_height_and_lattice_definitions
          (computable_add_height_and_lattice_definitions
            (computable_mul_height_and_lattice_definitions
              (computable_pow_height_and_lattice_definitions (Computable.const 2)
                (computable_add_height_and_lattice_definitions Computable.fst (Computable.const 1)))
              (computable_pow_height_and_lattice_definitions (Computable.const 9)
                (computable_mul_height_and_lattice_definitions Computable.fst Computable.snd)))
            (Computable.const 1))
          (computable_add_height_and_lattice_definitions Computable.fst (Computable.const 1))))

private theorem computability_of_bound_d_plus_one_times_sum {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable (bound_d_plus_one_times_sum B) :=
  show Computable fun d => (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1) from
    computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions Computable.id (Computable.const 1))
      (computable_add_height_and_lattice_definitions (finite_sum_computable (hB.comp Computable.id (Computable.const 1)))
        (Computable.const 1))

private theorem computability_of_sum_A_plus_C {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (sum_A_plus_C A C) :=
  finite_sum_computable (computable_add_height_and_lattice_definitions (hA.comp Computable.id (Computable.const 0)) hC)

private theorem computability_of_quadratic_bound {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (bound_quadratic_in_sum A C) :=
  have hM := computability_of_sum_A_plus_C hA hC
  show Computable fun d =>
      2 * (5 + sum_A_plus_C A C d + sum_A_plus_C A C d * sum_A_plus_C A C d * d) from
    computable_mul_height_and_lattice_definitions (Computable.const 2)
      (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (Computable.const 5) hM)
        (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hM hM) Computable.id))

private theorem computability_of_bound_scaled_by_g {A : ℕ → ℕ → ℕ} {C g : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) (hg : Computable g) : Computable (bound_scaled_by_g A C g) :=
  have hK := computability_of_quadratic_bound hA hC
  show Computable fun d => bound_quadratic_in_sum A C d * g d + bound_quadratic_in_sum A C d + 1 from
    computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hK hg) hK) (Computable.const 1)

theorem main_computability_of_bound_result : prop_computability_of_bound :=
  ⟨computability_of_bound_d_plus_one_times_sum height_count_bound_computability, fun _ _ hA hC =>
    computability_of_bound_scaled_by_g hA hC (computability_of_bound_d_plus_one_times_sum height_count_bound_computability)⟩

end valuation_height_bounds_4
