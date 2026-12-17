module
public import Proofs.factorial_growth_bound_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace primrec_composite_bound

variable {α : Type*} [Primcodable α]

theorem nat_pow_primrec2_primrec_composite_bound : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem primrec_exponentiation {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  nat_pow_primrec2_primrec_composite_bound.comp hf hg

theorem primrec_binom_of_primrec {m k : α → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a => power_one_plus_km (m a) (k a) :=
  primrec_exponentiation (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hk hm)) hk

theorem primrec_three_arg_op {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => composite_bound_m_k_K0 (m a) (k a) (c a) := by
  have hS := primrec_binom_of_primrec hm hk
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.const 1) hS)
    (primrec_exponentiation
      (Primrec.nat_mul.comp (primrec_exponentiation (Primrec.nat_add.comp hc (Primrec.const 1)) hk)
        (primrec_exponentiation (Primrec.nat_mul.comp hS (primrec_exponentiation hk hk))
          (Primrec.nat_add.comp hk (Primrec.const 1))))
      hk)

theorem primrec_succ_of_primrec {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => power_four (k a) :=
  primrec_exponentiation (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hk)

theorem primrec_three_arg_op2 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => composite_bound_m_k (m a) (k a) (c a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (primrec_three_arg_op hm hk hc))
      (primrec_exponentiation (primrec_succ_of_primrec hk) (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) (primrec_exponentiation hk hk))

theorem computable_sum_with_computable_index {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, composite_bound_m_k p.1 k (K (k - 1)) := by
  have hbound : Computable fun r : ℕ × ℕ × ℕ => composite_bound_m_k r.1 r.2.1 r.2.2 :=
    (primrec_three_arg_op2 Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have pair_fst_arg : Computable fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1)) :=
    Computable.pair Computable.fst (Computable.pair Computable.snd
      (hK.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp))
  have log_height_bound : Computable fun q : ℕ × ℕ => composite_bound_m_k q.1 q.2 (K (q.2 - 1)) :=
    Computable.comp (f := fun r : ℕ × ℕ × ℕ => composite_bound_m_k r.1 r.2.1 r.2.2)
      (g := fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1))) hbound pair_fst_arg
  have h_lift_preserves_pair : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have reduce_polynomial_identity_to_S : Computable fun x : (ℕ × ℕ) × ℕ × ℕ =>
      x.2.2 + composite_bound_m_k x.1.1 x.2.1 (K (x.2.1 - 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.comp (f := fun q : ℕ × ℕ => composite_bound_m_k q.1 q.2 (K (q.2 - 1)))
        (g := fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1)) log_height_bound h_lift_preserves_pair)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun p q => q.2 + composite_bound_m_k p.1 q.1 (K (q.1 - 1)))
    Computable.snd (Computable.const 0) reduce_polynomial_identity_to_S.to₂).of_eq ?_
  rintro ⟨m, n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, ← ih]

end primrec_composite_bound

open primrec_composite_bound in
theorem computability_preservation_proposition : primrec_composite_bound := by
  refine ⟨primrec_three_arg_op2 Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd), fun K hK => ?_⟩
  have hsum := computable_sum_with_computable_index hK
  have pair_fst_arg : Computable fun m : ℕ => (m, m + 2) :=
    Computable.pair Computable.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  have valuation_bound_estimate_discriminant_solution_decomposition : Computable fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 2), composite_bound_m_k m k (K (k - 1)) :=
    Computable.comp (f := fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, composite_bound_m_k p.1 k (K (k - 1)))
      (g := fun m : ℕ => (m, m + 2)) hsum pair_fst_arg
  exact Primrec.nat_add.to_comp.comp (Computable.const 1) valuation_bound_estimate_discriminant_solution_decomposition

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
