import Proofs.linear_recurrence_asymptotics
import Proofs.linear_recurrence_height

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def binomial_coefficient_bound_exponential_and_computability_lemmas (k B : ℕ) : ℕ := bound_d_h k.factorial (B + 1)

def sup_of_four_argument_function (A : ℕ → ℕ → ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    A n k d (2 * binomial_coefficient_bound_exponential_and_computability_lemmas k B * (B + 1))

def sup_of_three_argument_function (C : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k * (k + 2) + 1)).sup fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d

def composite_product_bound (k B : ℕ) : ℕ :=
  k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) * (4 * binomial_coefficient_bound_exponential_and_computability_lemmas k B) ^ (k * (k.factorial + 1)) *
    (k * (k.factorial + 1)).factorial

def total_degree_bound_exponential_and_computability_lemmas (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  sup_of_four_argument_function A k B * (1 + (k + 1) * (B + 1) + sup_of_three_argument_function C k * (B + 2)) +
    4 * binomial_coefficient_bound_exponential_and_computability_lemmas k B * composite_product_bound k B + B + 4

section Computable

variable {α : Type*} [Primcodable α]

private theorem nat_pow_is_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem nat_factorial_is_primrec : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_add_nat_exponential_and_computability_lemmas {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_nat_exponential_and_computability_lemmas {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow_nat_exponential_and_computability_lemmas {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  nat_pow_is_primrec.to_comp.comp hf hg

private theorem computable_factorial_exponential_and_computability_lemmas {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  nat_factorial_is_primrec.to_comp.comp hf

private theorem computable_finset_sup {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_krull_dimension {k B : α → ℕ} (hk : Computable k) (hB : Computable B) :
    Computable fun a => binomial_coefficient_bound_exponential_and_computability_lemmas (k a) (B a) := by
  unfold binomial_coefficient_bound_exponential_and_computability_lemmas bound_d_h
  exact computable_mul_nat_exponential_and_computability_lemmas (.const 2) (computable_pow_nat_exponential_and_computability_lemmas (.const 3)
    (computable_mul_nat_exponential_and_computability_lemmas (computable_factorial_exponential_and_computability_lemmas hk) (computable_add_nat_exponential_and_computability_lemmas
      (computable_mul_nat_exponential_and_computability_lemmas (.const 4) (computable_add_nat_exponential_and_computability_lemmas hB (.const 1))) (.const 1))))

end Computable

theorem computable_iterated_recursion_exponential_and_computability_lemmas {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) (hB : Computable₂ B) :
    Computable₂ fun k H => total_degree_bound_exponential_and_computability_lemmas A C k (B k H) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := .fst
  have hB' : Computable fun p : ℕ × ℕ => B p.1 p.2 := hB
  have hG := computable_krull_dimension hk hB'
  have g_analytic_at : Computable fun p : ℕ × ℕ => sup_of_four_argument_function A p.1 (B p.1 p.2) := by
    unfold sup_of_four_argument_function
    refine computable_finset_sup (computable_add_nat_exponential_and_computability_lemmas hk (.const 1)) ?_
    refine computable_finset_sup (computable_add_nat_exponential_and_computability_lemmas (computable_factorial_exponential_and_computability_lemmas (hk.comp .fst)) (.const 1)) ?_
    exact hA.comp ((Computable.snd.comp .fst).pair ((hk.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (computable_mul_nat_exponential_and_computability_lemmas (computable_mul_nat_exponential_and_computability_lemmas (.const 2)
        (hG.comp (Computable.fst.comp .fst))) (computable_add_nat_exponential_and_computability_lemmas (hB'.comp
          (Computable.fst.comp .fst)) (.const 1))))))
  have h_finrank_bound_3 : Computable fun p : ℕ × ℕ => sup_of_three_argument_function C p.1 := by
    unfold sup_of_three_argument_function
    refine computable_finset_sup (computable_add_nat_exponential_and_computability_lemmas (computable_mul_nat_exponential_and_computability_lemmas hk (computable_add_nat_exponential_and_computability_lemmas hk (.const 2)))
      (.const 1)) ?_
    refine computable_finset_sup (computable_add_nat_exponential_and_computability_lemmas (computable_factorial_exponential_and_computability_lemmas (hk.comp .fst)) (.const 1)) ?_
    exact hC.comp ((Computable.snd.comp .fst).pair .snd)
  have hE : Computable fun p : ℕ × ℕ => p.1 * (p.1.factorial + 1) :=
    computable_mul_nat_exponential_and_computability_lemmas hk (computable_add_nat_exponential_and_computability_lemmas (computable_factorial_exponential_and_computability_lemmas hk) (.const 1))
  have hP : Computable fun p : ℕ × ℕ => composite_product_bound p.1 (B p.1 p.2) := by
    unfold composite_product_bound
    exact computable_mul_nat_exponential_and_computability_lemmas (computable_mul_nat_exponential_and_computability_lemmas (computable_mul_nat_exponential_and_computability_lemmas hk (computable_pow_nat_exponential_and_computability_lemmas
      (computable_mul_nat_exponential_and_computability_lemmas (computable_add_nat_exponential_and_computability_lemmas hk (.const 1)) (computable_add_nat_exponential_and_computability_lemmas hB' (.const 1)))
      (computable_add_nat_exponential_and_computability_lemmas (computable_factorial_exponential_and_computability_lemmas hk) (.const 1))))
      (computable_pow_nat_exponential_and_computability_lemmas (computable_mul_nat_exponential_and_computability_lemmas (.const 4) hG) hE)) (computable_factorial_exponential_and_computability_lemmas hE)
  unfold total_degree_bound_exponential_and_computability_lemmas
  exact computable_add_nat_exponential_and_computability_lemmas (computable_add_nat_exponential_and_computability_lemmas (computable_add_nat_exponential_and_computability_lemmas (computable_mul_nat_exponential_and_computability_lemmas g_analytic_at
    (computable_add_nat_exponential_and_computability_lemmas (computable_add_nat_exponential_and_computability_lemmas (.const 1) (computable_mul_nat_exponential_and_computability_lemmas (computable_add_nat_exponential_and_computability_lemmas hk (.const 1))
      (computable_add_nat_exponential_and_computability_lemmas hB' (.const 1)))) (computable_mul_nat_exponential_and_computability_lemmas h_finrank_bound_3 (computable_add_nat_exponential_and_computability_lemmas hB' (.const 2)))))
    (computable_mul_nat_exponential_and_computability_lemmas (computable_mul_nat_exponential_and_computability_lemmas (.const 4) hG) hP)) hB') (.const 4)

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
