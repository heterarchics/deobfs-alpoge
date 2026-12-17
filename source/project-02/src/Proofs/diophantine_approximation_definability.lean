import Proofs.analytic_predicate_composition
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

theorem proj_satisfies (T : hypotheses) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ) x => algebraic_independence_bounding.Proj a.1 a.2 x := by
  have frame_derivative_formula : Primrec fun s : (List signed_nat_list × ℕ) × ℕ => if s.2 < 2 * s.1.2 then 2 * s.2 else 2 * s.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  have hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ) w =>
      satisfiable_by_interleave a.1 fun i => w (if i < 2 * a.2 then 2 * i else 2 * i + 1) :=
    analytic_pred_composition T analytic_pred_list_eval (f := fun a : List signed_nat_list × ℕ => a.1) Computable.fst frame_derivative_formula.to_comp fun _ _ => Iff.rfl
  refine analytic_pred_congr (analytic_pred_exists_interleave T hR) fun a x => ?_
  have e : ∀ y : ℕ → ℂ, (fun i => matrix_patch x y (if i < 2 * a.2 then 2 * i else 2 * i + 1)) =
      fun i => if i < 2 * a.2 then x i else y i := fun y => by
    funext i
    split_ifs <;> simp
  show (∃ y, _) ↔ _
  exact exists_congr fun y => by rw [e y]

theorem satisfies_diophantine_approximation_definability_2 (T : hypotheses) : bi_arithmetically_definable fun (r : ℕ) x => algebraic_independence_bounding.consistency_structure r x := by
  have h1 : bi_arithmetically_definable fun (p : ℕ × ℕ) x => x (2 * p.2) ≠ 0 :=
    discriminant_quantities_nonzero T (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp) (analytic_fun_zero T)
  have h2 : bi_arithmetically_definable fun (p : ℕ × ℕ) x => x (2 * p.2 + 1) ≠ 0 :=
    discriminant_quantities_nonzero T (T.term.var (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp)
      (analytic_fun_zero T)
  exact ergodic_avg_column_scale_inv (T.term.and (T.term.below h1 (n := fun r : ℕ => r) Computable.id).2
    (T.term.below h2 (n := fun r : ℕ => r) Computable.id).2) fun _ _ => Iff.rfl

def vanishing_or_divisibility_condition (r n N l i e : ℕ) (x γ : ℕ → ℂ) (τ f : ℂ) : Prop :=
  x (2 * l + 1) = 0 ∨ algebraic_independence_bounding.step_case N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * l + 1)

theorem iff_existential_condition (r : ℕ) (x : ℕ → ℂ) (n N : ℕ) (γ : ℕ → ℂ) (τ : ℂ) :
    algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ ∀ l < r, ∀ i < r, ∀ e ≤ 1, vanishing_or_divisibility_condition r n N l i e x γ τ f := Iff.rfl

abbrev nested_tuple_type : Type := (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem satisfies_diophantine_approximation_definability_3 (T : hypotheses) : bi_arithmetically_definable fun (p : nested_tuple_type) w =>
    vanishing_or_divisibility_condition p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * (2 * k + 1)))
      (fun k => w (2 * (2 * (k + 1)))) (w (2 * 0)) (w 1) := by
  have pa : Primrec fun p : nested_tuple_type => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : nested_tuple_type => p.1.1.1.1 := Primrec.fst.comp pa
  have sum_of_coefficients : Primrec fun p : nested_tuple_type => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have transform_neg_I_smul_composition : Primrec fun p : nested_tuple_type => p.1.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp pa)
  have pl : Primrec fun p : nested_tuple_type => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pi : Primrec fun p : nested_tuple_type => p.1.2 := Primrec.snd.comp Primrec.fst
  have perm_cond_apply : Primrec fun p : nested_tuple_type => p.2 := Primrec.snd
  have eval_polynomial_at_pair : ∀ {γ : Type} [Primcodable γ] {g : γ → ℕ}, Primrec g → Primrec fun c => 2 * (2 * g c + 1) :=
    fun hg => Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  have hxl : binary_tree fun (p : nested_tuple_type) w => w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) :=
    T.term.var (eval_polynomial_at_pair (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hxi : binary_tree fun (p : nested_tuple_type) w => w (2 * (2 * (2 * p.1.2) + 1)) :=
    T.term.var (eval_polynomial_at_pair (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hτ : binary_tree fun (_ : nested_tuple_type) w => w (2 * 0) := T.term.var (Computable.const (2 * 0))
  have hf : binary_tree fun (_ : nested_tuple_type) w => w 1 := T.term.var (Computable.const 1)
  have hy : binary_tree fun (p : nested_tuple_type) w => w 1 * w (2 * (2 * (2 * p.1.2) + 1)) ^ p.1.1.1.2.1 * w (2 * 0) ^ p.2 /
      w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) ^ p.1.1.1.2.1 :=
    T.term.div (T.term.mul (T.term.mul hf (T.term.pow hxi sum_of_coefficients.to_comp)) (T.term.pow hτ perm_cond_apply.to_comp))
      (T.term.pow hxl sum_of_coefficients.to_comp)
  have hγ : binary_tree fun (q : nested_tuple_type × ℕ) w => w (2 * (2 * (q.2 / 2 + 1))) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to_comp
  have h_k_g_snd : binary_tree fun (q : nested_tuple_type × ℕ) w => algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 :=
    T.term.comp (iterate_is_primitive_recursive T) (f := fun q : nested_tuple_type × ℕ => (q.1.1.1.1.1, q.2))
      (v := fun s : (nested_tuple_type × ℕ) × ℕ => 2 * (2 * s.2 + 1))
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp (eval_polynomial_at_pair Primrec.snd).to_comp
  have h_binary_tree_fn : binary_tree fun (q : nested_tuple_type × ℕ) w => w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.var (eval_polynomial_at_pair (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (pl.comp Primrec.fst)))).to_comp
  have hz : binary_tree fun (q : nested_tuple_type × ℕ) w => if q.2 % 2 = 0 then w (2 * (2 * (q.2 / 2 + 1))) else
      algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 / w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.ite (b := fun q : nested_tuple_type × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      hγ (T.term.div h_k_g_snd h_binary_tree_fn)
  have h0 := zero_set_of_primitive_recursive T hxl
  have hc := computable_iteration_composition T (N := fun p : nested_tuple_type => p.1.1.1.2.2) transform_neg_I_smul_composition.to_comp hy hz
  exact ergodic_avg_column_scale_inv (T.term.or h0 hc) fun p w => Iff.rfl

theorem satisfies_diophantine_approximation_definability_4 (T : hypotheses) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : ℕ × ℕ × ℕ) u =>
    algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications b.1 (fun i => u (2 * i + 1)) b.2.1 b.2.2 (fun i => u (2 * (i + 1))) (u 0) := by
  have h2 := valuation_bound_filtration T (satisfies_diophantine_approximation_definability_3 T) (n := fun _ => 1) (Computable.const 1)
  have h1 := (T.term.below h2 (n := fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1)
    (Primrec.fst.comp Primrec.fst).to_comp).1
  have h0 := (T.term.below h1 (n := fun b : ℕ × ℕ × ℕ => b.1) Computable.fst).1
  have hf := discriminant_quantities_nonzero T (T.term.var (f := fun _ : ℕ × ℕ × ℕ => 1) (Computable.const 1)) (analytic_fun_zero T)
  refine analytic_pred_congr (analytic_pred_exists_interleave T (T.term.and hf h0).1) fun b u => ?_
  simp only [interleave_one, interleave_even_index_polynomial_index_transformations, Nat.mul_zero, interleave_zero, iff_existential_condition]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

theorem combined_proj_and_satisfies (T : hypotheses) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ × ℕ × ℕ) z => ∃ x, algebraic_independence_bounding.Proj a.1 a.2.1 x ∧
    algebraic_independence_bounding.consistency_structure a.2.1 x ∧ algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0) := by
  have odd : Computable fun s : (List signed_nat_list × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
  have hP : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ × ℕ × ℕ) w => algebraic_independence_bounding.Proj a.1 a.2.1 fun i => w (2 * i + 1) :=
    analytic_pred_composition T (proj_satisfies T) (f := fun a : List signed_nat_list × ℕ × ℕ × ℕ => (a.1, a.2.1))
      (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)) odd fun _ _ => Iff.rfl
  have hL : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ × ℕ × ℕ) w => algebraic_independence_bounding.consistency_structure a.2.1 fun i => w (2 * i + 1) :=
    analytic_pred_composition T (satisfies_diophantine_approximation_definability_2 T).1 (f := fun a : List signed_nat_list × ℕ × ℕ × ℕ => a.2.1)
      (Computable.fst.comp Computable.snd) odd fun _ _ => Iff.rfl
  have hN : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ × ℕ × ℕ) w =>
      algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications a.2.1 (fun i => w (2 * i + 1)) a.2.2.1 a.2.2.2 (fun i => w (2 * (i + 1))) (w 0) :=
    analytic_pred_composition T (satisfies_diophantine_approximation_definability_4 T) (f := fun a : List signed_nat_list × ℕ × ℕ × ℕ => a.2)
      (v := fun s : (List signed_nat_list × ℕ × ℕ × ℕ) × ℕ => s.2) Computable.snd Computable.snd fun _ _ => Iff.rfl
  refine analytic_pred_congr (analytic_pred_exists_interleave T (T.arith_def_axioms.and hP (T.arith_def_axioms.and hL hN))) fun a z => ?_
  simp only [interleave_odd_index_equals_y, interleave_even_index_polynomial_index_transformations, interleave_zero]

end bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
