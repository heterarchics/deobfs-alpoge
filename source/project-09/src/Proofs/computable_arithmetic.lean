import Proofs.growth_tower_bounds

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

namespace computability_of_parameters

theorem computable_addition_computable_function_arithmetic {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

theorem computable_mul_nat_computable_function_arithmetic {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem computable_pow_nat_computable_function_arithmetic {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

theorem computable_max_nat_computable_function_arithmetic {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

theorem iterate_eq_nat_rec (f : ℕ → ℕ) (n j : ℕ) :
    f^[j] n = Nat.rec (motive := fun _ => ℕ) n (fun _ value => f value) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

theorem finset_range_sup_eq_nat_rec (g : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup g = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k value => max (g (k + 1)) value) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_finset_range_sup {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ} (hg : Computable₂ g)
    (hn : Computable n) : Computable fun a => (Finset.range (n a + 1)).sup (g a) := by
  have step : Computable₂ fun (a : α) (q : ℕ × ℕ) => max (g a (q.1 + 1)) q.2 :=
    computable_max_nat_computable_function_arithmetic (hg.comp Computable.fst (computable_addition_computable_function_arithmetic (Computable.fst.comp Computable.snd) (Computable.const 1)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0)) step).of_eq fun a =>
    (finset_range_sup_eq_nat_rec (g a) (n a)).symm

theorem computable_partial_evaluation {e : ℕ → ℕ} (he : Computable e) : Computable (grow_function e) := by
  have next : Computable fun n => e n + 1 := computable_addition_computable_function_arithmetic he (Computable.const 1)
  exact (computable_addition_computable_function_arithmetic Computable.id (computable_pow_nat_computable_function_arithmetic next next)).of_eq fun n => rfl

theorem computable_two_arg_partial_evaluation {e : ℕ → ℕ} (he : Computable e) : Computable₂ (iterate_grow e) := by
  have step : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => grow_function e q.2 :=
    (computable_partial_evaluation he).comp (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd Computable.fst step).of_eq fun p =>
    (iterate_eq_nat_rec (grow_function e) p.1 p.2).symm

theorem computable_shifted_polynomial_bound : Computable shifted_poly_bound_height_bound_growth_functions := by
  have three : Computable fun n : ℕ => n + 3 := computable_addition_computable_function_arithmetic Computable.id (Computable.const 3)
  have four : Computable fun n : ℕ => n + 4 := computable_addition_computable_function_arithmetic Computable.id (Computable.const 4)
  exact (computable_addition_computable_function_arithmetic (computable_addition_computable_function_arithmetic (computable_mul_nat_computable_function_arithmetic three (computable_pow_nat_computable_function_arithmetic four three)) Computable.id)
    (Computable.const 4)).of_eq fun n => rfl

theorem computable_tower_exponential_bound : Computable tower_exp_bound_height_bound_growth_functions := by
  have two : Computable fun n : ℕ => n + 2 := computable_addition_computable_function_arithmetic Computable.id (Computable.const 2)
  exact (computable_pow_nat_computable_function_arithmetic two (computable_mul_nat_computable_function_arithmetic (Computable.const 2) (computable_pow_nat_computable_function_arithmetic two (Computable.const 2)))).of_eq
    fun n => rfl

theorem computable_power_tower_exp_at_three : Computable fun n => power_tower_exp 3 (n + 2) := by
  have two : Computable fun n : ℕ => n + 2 := computable_addition_computable_function_arithmetic Computable.id (Computable.const 2)
  have null : Computable fun n : ℕ => power_tower_base 3 (n + 2) :=
    (computable_addition_computable_function_arithmetic (computable_mul_nat_computable_function_arithmetic (Computable.const 3) (computable_pow_nat_computable_function_arithmetic two (Computable.const (2 ^ 3))))
      (Computable.const 1)).of_eq fun n => rfl
  exact (computable_pow_nat_computable_function_arithmetic (computable_addition_computable_function_arithmetic null (Computable.const 1)) (Computable.const (2 * 3))).of_eq fun n => rfl

theorem computable_frame_density_bound {e : ℕ → ℕ} (he : Computable e) : Computable (ratio_mod_p e) := by
  have one : Computable fun n : ℕ => n + 1 := computable_addition_computable_function_arithmetic Computable.id (Computable.const 1)
  have size : Computable fun n => iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) (shifted_poly_bound_height_bound_growth_functions n) :=
    (computable_two_arg_partial_evaluation he).comp computable_shifted_polynomial_bound computable_shifted_polynomial_bound
  exact (computable_addition_computable_function_arithmetic (computable_addition_computable_function_arithmetic (computable_addition_computable_function_arithmetic (computable_addition_computable_function_arithmetic
    (computable_mul_nat_computable_function_arithmetic one (computable_tower_exponential_bound.comp size)) computable_shifted_polynomial_bound) (Computable.const 1))
    (computable_mul_nat_computable_function_arithmetic (Computable.const 8) (computable_pow_nat_computable_function_arithmetic one (Computable.const 3))))
    (computable_mul_nat_computable_function_arithmetic computable_power_tower_exp_at_three one)).of_eq fun n => rfl

theorem computable_lift {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (lift e C) := by
  have family : Computable₂ fun (p : ℕ × ℕ) (j : ℕ) => C (iterate_grow e (shifted_poly_bound_height_bound_growth_functions p.1) j) p.2 :=
    hC.comp ((computable_two_arg_partial_evaluation he).comp (computable_shifted_polynomial_bound.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.snd.comp Computable.fst)
  exact (computable_finset_range_sup family (computable_shifted_polynomial_bound.comp Computable.fst)).of_eq fun p => rfl

end computability_of_parameters

open computability_of_parameters in
theorem namespace_holds_height_bound_growth_functions : computability_of_parameters := fun _ _ he hC => ⟨computable_frame_density_bound he, computable_lift he hC⟩

end bounded_height_framework.decomposition_data_divisor_weight_renamings
