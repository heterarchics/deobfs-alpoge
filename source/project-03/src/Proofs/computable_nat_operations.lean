module

public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

variable {α : Type} [Primcodable α]

private theorem primrec2_pow_gaussian_theta_transformations : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem primrec_nat_factorial_exponential_and_computability_lemmas : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    rw [Nat.factorial_succ, ← ih]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow_of_computable {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec2_pow_gaussian_theta_transformations.to_comp.comp hf hg

private theorem computable_factorial_height_and_lattice_definitions_3 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial_exponential_and_computability_lemmas.to_comp.comp hf

private theorem computable_binomial_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => factorial_power_bound_height_and_lattice_definitions_4 (f a) (g a) := by
  unfold factorial_power_bound_height_and_lattice_definitions_4
  exact computable_mul_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hf)
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hg (Computable.const 1)) hf)

private theorem computable_opaque_binary_operation_pointwise {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => extended_factorial_power_bound (f a) (g a) := by
  unfold extended_factorial_power_bound
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hf (Computable.const 1))
    (computable_binomial_height_and_lattice_definitions hf hg)) (computable_add_height_and_lattice_definitions hg (Computable.const 1))

private theorem computable_iterated {A : ℕ → ℕ} (hA : Computable A) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => partial_sum_A A (f a) := by
  have hrec : Computable fun s : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (A 0) (fun y sum => sum + A (y + 1)) s :=
    Computable.nat_rec Computable.id (Computable.const (A 0))
      (computable_add_height_and_lattice_definitions (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (hrec.comp hf).of_eq fun a => ?_
  unfold partial_sum_A
  induction f a with
  | zero => simp
  | succ n ih => simp only at ih ⊢; rw [Finset.sum_range_succ, ← ih]

private theorem computable_composition_with_three_parameters {A : ℕ → ℕ} (hA : Computable A) {s G P : α → ℕ}
    (hs : Computable s) (hG : Computable G) (hP : Computable P) :
    Computable fun a => exponential_bound_height_and_lattice_definitions A (s a) (G a) (P a) := by
  unfold exponential_bound_height_and_lattice_definitions
  have hs1 := computable_add_height_and_lattice_definitions hs (Computable.const 1)
  exact computable_mul_height_and_lattice_definitions (computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2)
    (computable_nat_pow_of_computable hG hs1)) (computable_nat_pow_of_computable hP hs1)) (computable_iterated hA hs)) hG

private theorem computability_of_composite_bound_with_height {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => auxiliary_height_bound_height_and_lattice_definitions A (s a) (L a) (H a) := by
  unfold auxiliary_height_bound_height_and_lattice_definitions
  have hF := computable_binomial_height_and_lattice_definitions hL hH
  exact computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hF (computable_factorial_height_and_lattice_definitions_3 hF))
    (computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hs (Computable.const 2))
      (computable_composition_with_three_parameters hA hs (computable_opaque_binary_operation_pointwise hL hH)
        (computable_add_height_and_lattice_definitions hH (Computable.const 1))))

private theorem computability_of_power_bound_variant {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => power_bound_height_and_lattice_definitions A (s a) (L a) (H a) := by
  unfold power_bound_height_and_lattice_definitions
  have one_le_h := computable_add_height_and_lattice_definitions hH (Computable.const 1)
  exact computable_add_height_and_lattice_definitions one_le_h (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hs one_le_h)
    (computable_nat_pow_of_computable one_le_h (computability_of_composite_bound_with_height hA hs hL hH)))

theorem main_result_33 : computable_bound_function := by
  intro A hA
  have hs : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hH : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  unfold composite_bound_height_and_lattice_definitions
  have hF := computable_binomial_height_and_lattice_definitions hL hH
  exact computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computability_of_composite_bound_with_height hA hs hL hH) hF)
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hL hF) (computable_add_height_and_lattice_definitions (computability_of_power_bound_variant hA hs hL hH)
      (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hD (computable_add_height_and_lattice_definitions hH (Computable.const 1))) hF)))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
