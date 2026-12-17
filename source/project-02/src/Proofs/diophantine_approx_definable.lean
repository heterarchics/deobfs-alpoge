import Proofs.analytic_predicate_composition
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

def degenerate_or_diophantine_condition_def (r m n N i j l : ℕ) (x : ℕ → ℂ) (f : ℂ) : Prop :=
  x (2 * i) * cons_nat 1 x j = 0 ∨ algebraic_independence_bounding.step_case N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * cons_nat 1 x j ^ n))
    fun u => if u % 2 = 0 then algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * i) else cons_nat 1 (algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x) (u / 2) / cons_nat 1 x j

theorem divisibility_iff_nonzero_witness (r : ℕ) (x : ℕ → ℂ) (m n N : ℕ) :
    algebraic_independence_bounding.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r x m n N ↔ ∃ f, f ≠ 0 ∧ ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, degenerate_or_diophantine_condition_def r m n N i j l x f := Iff.rfl

abbrev seven_tuple_type : Type := (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem universal_quantifier_over_tuple (T : hypotheses) : bi_arithmetically_definable fun (p : seven_tuple_type) w =>
    degenerate_or_diophantine_condition_def p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * k)) (w 1) := by
  have pa : Primrec fun p : seven_tuple_type => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : seven_tuple_type => p.1.1.1.1 := Primrec.fst.comp pa
  have pm : Primrec fun p : seven_tuple_type => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have sum_of_coefficients : Primrec fun p : seven_tuple_type => p.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have transform_neg_I_smul_composition : Primrec fun p : seven_tuple_type => p.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have pi : Primrec fun p : seven_tuple_type => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec fun p : seven_tuple_type => p.1.2 := Primrec.snd.comp Primrec.fst
  have pl : Primrec fun p : seven_tuple_type => p.2 := Primrec.snd
  have two : Primrec fun s : ℕ × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have sum_elim_nat_iterative_zeta_approximation_assembly : Primrec fun s : (seven_tuple_type × ℕ) × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hxi : binary_tree fun (p : seven_tuple_type) w => w (2 * (2 * p.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hxl : binary_tree fun (p : seven_tuple_type) w => w (2 * (2 * p.2 + 1)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hf : binary_tree fun (_ : seven_tuple_type) w => w 1 := T.term.var (Computable.const 1)
  have hcj : binary_tree fun (p : seven_tuple_type) w => cons_nat 1 (fun k => w (2 * k)) p.1.2 :=
    T.term.comp (cons_one_is_primitive_recursive T) (f := fun p : seven_tuple_type => p.1.2) (v := fun s : seven_tuple_type × ℕ => 2 * s.2) pj.to_comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
  have hy : binary_tree fun (p : seven_tuple_type) w => w 1 * w (2 * (2 * p.2 + 1)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1 + 1) /
      (w (2 * (2 * p.1.1.2)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1) * cons_nat 1 (fun k => w (2 * k)) p.1.2 ^ p.1.1.1.2.2.1) :=
    T.term.div (T.term.mul hf (T.term.pow hxl (Primrec.succ.comp (Primrec.nat_mul.comp pm sum_of_coefficients)).to_comp))
      (T.term.mul (T.term.pow hxi (Primrec.nat_mul.comp pm sum_of_coefficients).to_comp) (T.term.pow hcj sum_of_coefficients.to_comp))
  have h_k_g_snd : binary_tree fun (q : seven_tuple_type × ℕ) w => algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps q.1.1.1.1.1 (fun k => w (2 * k)) q.2 :=
    T.term.comp (iterate_is_primitive_recursive T) (f := fun q : seven_tuple_type × ℕ => (q.1.1.1.1.1, q.2)) (v := fun s : (seven_tuple_type × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp sum_elim_nat_iterative_zeta_approximation_assembly.to_comp
  have hcc : binary_tree fun (q : seven_tuple_type × ℕ) w => cons_nat 1 (algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) :=
    T.term.comp (iterate_cons_is_primitive_recursive T) (f := fun q : seven_tuple_type × ℕ => (q.1.1.1.1.1, q.2 / 2))
      (v := fun s : (seven_tuple_type × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))).to_comp sum_elim_nat_iterative_zeta_approximation_assembly.to_comp
  have alg_indep : binary_tree fun (q : seven_tuple_type × ℕ) w => w (2 * (2 * q.1.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (pi.comp Primrec.fst))).to_comp
  have h_binary_tree : binary_tree fun (q : seven_tuple_type × ℕ) w => cons_nat 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.comp (cons_one_is_primitive_recursive T) (f := fun q : seven_tuple_type × ℕ => q.1.1.2) (v := fun s : (seven_tuple_type × ℕ) × ℕ => 2 * s.2)
      (pj.comp Primrec.fst).to_comp sum_elim_nat_iterative_zeta_approximation_assembly.to_comp
  have hz : binary_tree fun (q : seven_tuple_type × ℕ) w => if q.2 % 2 = 0 then algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps q.1.1.1.1.1 (fun k => w (2 * k)) q.2 /
      w (2 * (2 * q.1.1.1.2)) else cons_nat 1 (algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) /
        cons_nat 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.ite (b := fun q : seven_tuple_type × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      (T.term.div h_k_g_snd alg_indep) (T.term.div hcc h_binary_tree)
  have h0 := zero_set_of_primitive_recursive T (T.term.mul hxi hcj)
  have hc := computable_iteration_composition T (N := fun p : seven_tuple_type => p.1.1.1.2.2.2) transform_neg_I_smul_composition.to_comp hy hz
  exact ergodic_avg_column_scale_inv (T.term.or h0 hc) fun p w => Iff.rfl

theorem diophantine_approximation_arithmetically_definable (T : hypotheses) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : ℕ × ℕ × ℕ × ℕ) x => algebraic_independence_bounding.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 a.1 x a.2.1 a.2.2.1 a.2.2.2 := by
  have h2 := (T.term.below (universal_quantifier_over_tuple T) (n := fun q : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp).1
  have h1 := valuation_bound_filtration T h2 (n := fun s : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 * s.1.1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)).to_comp
  have h0 := (T.term.below h1 (n := fun a : ℕ × ℕ × ℕ × ℕ => a.1) Computable.fst).1
  have hf := discriminant_quantities_nonzero T (T.term.var (f := fun _ : ℕ × ℕ × ℕ × ℕ => 1) (Computable.const 1)) (analytic_fun_zero T)
  refine analytic_pred_congr (analytic_pred_exists_interleave T (T.term.and hf h0).1) fun a x => ?_
  simp only [interleave_one, interleave_even_index_polynomial_index_transformations, divisibility_iff_nonzero_witness]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

end bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
