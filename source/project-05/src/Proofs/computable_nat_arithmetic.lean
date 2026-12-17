module
public import Proofs.smooth_number_bounds
import Mathlib.Data.Nat.Log

@[expose] public section

namespace valuation_height_bounds_4

private theorem computable_add_nat_valuation_height_bounds_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_nat_valuation_height_bounds_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow_nat_valuation_height_bounds_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_max_nat_valuation_height_bounds_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem finset_sum_as_nat_rec_computable_height_bounds_2 (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i s ↦ s + f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

private theorem finite_sum_computable {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n ↦ ∑ i ∈ Finset.range n, f i := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦ q.2 + f q.1 :=
    computable_add_nat_valuation_height_bounds_5 (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec Computable.id (Computable.const 0) step).of_eq fun n ↦
    (finset_sum_as_nat_rec_computable_height_bounds_2 f n).symm

private theorem factorial_as_nat_rec_valuation_height_bounds_5 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ ↦ ℕ) 1 (fun i p ↦ (i + 1) * p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem nat_factorial_computable : Computable fun n : ℕ ↦ n.factorial := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦ (q.1 + 1) * q.2 :=
    computable_mul_nat_valuation_height_bounds_5 (computable_add_nat_valuation_height_bounds_5 (Computable.fst.comp Computable.snd) (Computable.const 1))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const 1) step).of_eq fun n ↦
    (factorial_as_nat_rec_valuation_height_bounds_5 n).symm

private theorem log2_succ_step (m : ℕ) :
    Nat.log 2 (m + 1) =
      if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  set l := Nat.log 2 m with hl
  have hlt : m < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ l ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [hl, h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ m)
  split_ifs with h
  · apply Nat.log_eq_of_pow_le_of_lt_pow h
    rw [pow_succ 2 (l + 1)]
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

private theorem log2_as_nat_rec (n : ℕ) :
    Nat.log 2 n = Nat.rec (motive := fun _ ↦ ℕ) 0
      (fun m l ↦ if 2 ^ (l + 1) ≤ m + 1 then l + 1 else l) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [log2_succ_step, ih]

private theorem computable_log2 : Computable fun n : ℕ ↦ Nat.log 2 n := by
  have le : PrimrecPred fun q : ℕ × ℕ ↦ 2 ^ (q.2 + 1) ≤ q.1 + 1 :=
    Primrec.nat_le.comp
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  have step : Primrec fun q : ℕ × ℕ ↦ if 2 ^ (q.2 + 1) ≤ q.1 + 1 then q.2 + 1 else q.2 :=
    Primrec.ite le (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) Primrec.snd
  have step₂ : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦
      if 2 ^ (q.2 + 1) ≤ q.1 + 1 then q.2 + 1 else q.2 :=
    step.to_comp.comp Computable.snd
  exact (Computable.nat_rec Computable.id (Computable.const 0) step₂).of_eq fun n ↦
    (log2_as_nat_rec n).symm

private theorem computable_snd_comp {κ : ℕ → ℕ} (hκ : Computable κ) :
    Computable fun p : ℕ × ℕ ↦ cumulative_kappa_sum κ p.2 :=
  (finite_sum_computable hκ).comp (computable_add_nat_valuation_height_bounds_5 Computable.snd (Computable.const 2))

private theorem computable_pair_op {κ C : ℕ → ℕ} (hκ : Computable κ)
    (hC : Computable C) : Computable fun p : ℕ × ℕ ↦ smooth_bound_coefficient C κ p.1 p.2 :=
  computable_add_nat_valuation_height_bounds_5
    (computable_mul_nat_valuation_height_bounds_5
      (computable_mul_nat_valuation_height_bounds_5 Computable.fst
        ((finite_sum_computable hC).comp (computable_add_nat_valuation_height_bounds_5 Computable.snd (Computable.const 2))))
      (computable_pow_nat_valuation_height_bounds_5 (nat_factorial_computable.comp Computable.fst)
        (computable_snd_comp hκ)))
    Computable.fst

private theorem computable_log2_max_op {κ C : ℕ → ℕ} (hκ : Computable κ) (hC : Computable C) :
    Computable fun p : ℕ × ℕ ↦ Nat.log 2 (max (smooth_bound_coefficient C κ p.1 p.2) 1) :=
  computable_log2.comp (computable_max_nat_valuation_height_bounds_5 (computable_pair_op hκ hC)
    (Computable.const 1))

theorem computability_of_bounds_valuation_height_bounds_5_3 : computability_of_bounds_valuation_height_bounds_5_2 := by
  intro κ C hκ hC
  have hmax : Computable fun p : ℕ × ℕ ↦ max (cumulative_kappa_sum κ p.2) 1 :=
    computable_max_nat_valuation_height_bounds_5 (computable_snd_comp hκ) (Computable.const 1)
  refine ⟨computable_pair_op hκ hC, ?_, ?_⟩
  · exact computable_add_nat_valuation_height_bounds_5 (computable_add_nat_valuation_height_bounds_5 hmax (computable_log2_max_op hκ hC)) (Computable.const 1)
  · exact computable_add_nat_valuation_height_bounds_5 (computable_add_nat_valuation_height_bounds_5 (computable_log2_max_op hκ hC) (Computable.const 1))
      (computable_mul_nat_valuation_height_bounds_5 (Computable.const 2) hmax)

end valuation_height_bounds_4
