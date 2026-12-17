module
public import Proofs.polynomial_bound_tower

@[expose] public section

namespace valuation_height_bounds_4.polynomial_bound_primitive_recursive

private theorem primrec_exponentiation : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem find_greatest_pow_two_eq_log_two (n : ℕ) :
    Nat.findGreatest (fun k => 2 ^ k ≤ n) n = Nat.log 2 n := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 ?_, fun k hk _ main_result_q_submodule_and_formal_series => ?_⟩
  · rintro rfl
    simp at h
  · exact hk.not_ge (Nat.le_log_of_pow_le one_lt_two main_result_q_submodule_and_formal_series)

theorem primrec_nat_log2 : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp (primrec_exponentiation.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).of_eq
    find_greatest_pow_two_eq_log_two

theorem bound_d_M_is_primitive_recursive : Primrec₂ bound_d_M :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_exponentiation.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))

theorem composite_bound_is_primitive_recursive :
    Primrec fun t : ℕ × ℕ × ℕ => composite_bound_polynomial_bound_primitive_recursive t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun t : ℕ × ℕ × ℕ => bound_d_M t.2.1 t.2.2 :=
    bound_d_M_is_primitive_recursive.comp hd (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hL
      (Primrec.nat_mul.comp (Primrec.const 3) (primrec_exponentiation.comp (Primrec.const 256) hd)))
    (primrec_nat_log2.comp (primrec_exponentiation.comp (Primrec.nat_mul.comp
      (primrec_exponentiation.comp Primrec.fst (Primrec.const 2)) (primrec_exponentiation.comp hL (Primrec.const 9))) hd))

theorem tower_bound_is_primitive_recursive : Primrec₂ tower_bound_polynomial_bound_primitive_recursive := by
  have hk : Primrec fun t : ℕ × ℕ => 6 * (t.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 13)
      (Primrec.nat_mul.comp (Primrec.const 6) (primrec_nat_log2.comp Primrec.fst)))
    (primrec_exponentiation.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (primrec_exponentiation.comp hk (Primrec.succ.comp (primrec_exponentiation.comp (Primrec.const 2) hk)))) hk)

theorem computable_opaque_fn_with_param {K : ℕ → ℕ} (hK : Computable K) :
    Computable₂ fun e M : ℕ => composite_bound_polynomial_bound_primitive_recursive (K (2 * e + 3)) (e + 2) M := by
  have he : Primrec fun t : ℕ × ℕ => 2 * t.1 + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun t : ℕ × ℕ => t.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have ht : Computable fun t : ℕ × ℕ => (K (2 * t.1 + 3), t.1 + 2, t.2) :=
    (hK.comp he.to_comp).pair (hd.to_comp.pair Computable.snd)
  exact (composite_bound_is_primitive_recursive.to_comp.comp ht).of_eq fun _ => rfl

theorem computable_unary_opaque_fn (K : ℕ) : Computable (tower_bound_polynomial_bound_primitive_recursive K) :=
  (tower_bound_is_primitive_recursive.comp (Primrec.const K) Primrec.id).to_comp

end valuation_height_bounds_4.polynomial_bound_primitive_recursive
