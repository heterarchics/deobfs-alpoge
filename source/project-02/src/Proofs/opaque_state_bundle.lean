import Proofs.diophantine_approximation_definability
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

abbrev state_type_product : Type := (List signed_nat_list × ℕ × ℕ × ℕ) × signed_nat_list

theorem opaque_master_hypothesis_bundle_application (T : hypotheses) (C : algebraic_independence_bounding.computable_negation_closure) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ × ℕ × ℕ) (_ : ℕ → ℂ) => algebraic_independence_bounding.existence_with_nonvanishing a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hc : binary_tree fun (q : state_type_product × ℕ) w => cons_nat (w 1) (fun i => w (2 * i)) q.2 :=
    T.term.cons (φ := fun (_ : state_type_product) w => w 1) (ψ := fun (q : state_type_product × ℕ) w => w (2 * q.2))
      (T.term.var (Computable.const 1)) (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp)
  have complex_sign_to_zmod2 : binary_tree fun (b : state_type_product) w => b.2.val (cons_nat (w 1) fun i => w (2 * i)) :=
    T.term.val (c := fun b : state_type_product => b.2) Computable.snd hc
  have S1 : bi_arithmetically_definable fun (b : state_type_product) w => b.2.val (cons_nat (w 1) fun i => w (2 * i)) ≠ 0 :=
    discriminant_quantities_nonzero T complex_sign_to_zmod2 (analytic_fun_zero T)
  have frame_derivative_formula : Primrec fun s : state_type_product × ℕ => if s.2 = 0 then 1 else 2 * (s.2 - 1) :=
    Primrec.ite (nat_eq_zero_is_primrec_pred.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hNF : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : state_type_product) w => ∃ x, algebraic_independence_bounding.Proj b.1.1 b.1.2.1 x ∧ algebraic_independence_bounding.consistency_structure b.1.2.1 x ∧
      algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications b.1.2.1 x b.1.2.2.1 b.1.2.2.2 (fun i => cons_nat (w 1) (fun i => w (2 * i)) (i + 1))
        (cons_nat (w 1) (fun i => w (2 * i)) 0) :=
    analytic_pred_composition T (combined_proj_and_satisfies T) (f := fun b : state_type_product => b.1) Computable.fst frame_derivative_formula.to_comp fun b w => by simp
  have kth_power_subalgebra_galois_action := C state_type_product _ hNF
  have weighted_finsupp_sum_def : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : state_type_product) γ => ∃ τ, b.2.val (cons_nat τ γ) ≠ 0 :=
    analytic_pred_congr (analytic_pred_exists_interleave T S1.1) fun b γ => by
      simp only [interleave_one, interleave_even_index_polynomial_index_transformations]
      exact exists_via_sequence_head
  have E2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : state_type_product) γ => ¬∃ τ, b.2.val (cons_nat τ γ) ≠ 0 ∧ ¬∃ x, algebraic_independence_bounding.Proj b.1.1 b.1.2.1 x ∧
      algebraic_independence_bounding.consistency_structure b.1.2.1 x ∧ algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications b.1.2.1 x b.1.2.2.1 b.1.2.2.2 γ τ :=
    C state_type_product _ (analytic_pred_congr (analytic_pred_exists_interleave T (T.arith_def_axioms.and S1.1 kth_power_subalgebra_galois_action)) fun b γ => by
      simp only [interleave_one, interleave_even_index_polynomial_index_transformations]
      exact exists_via_sequence_head)
  have arbitrary_instance := T.arith_def_axioms.any (l := fun a : List signed_nat_list × ℕ × ℕ × ℕ => enumerable_decode_list a.2.2.2) (T.arith_def_axioms.and weighted_finsupp_sum_def E2)
    (enumerable_decode_list_is_computable.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hodd := analytic_pred_composition T arbitrary_instance (f := fun a : List signed_nat_list × ℕ × ℕ × ℕ => a)
    (v := fun s : (List signed_nat_list × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1) Computable.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
    (S := fun a w => ∃ p ∈ enumerable_decode_list a.2.2.2, (∃ τ, p.val (cons_nat τ fun i => w (2 * i + 1)) ≠ 0) ∧
      ¬∃ τ, p.val (cons_nat τ fun i => w (2 * i + 1)) ≠ 0 ∧ ¬∃ x, algebraic_independence_bounding.Proj a.1 a.2.1 x ∧ algebraic_independence_bounding.consistency_structure a.2.1 x ∧
        algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications a.2.1 x a.2.2.1 a.2.2.2 (fun i => w (2 * i + 1)) τ) fun _ _ => Iff.rfl
  refine analytic_pred_congr (analytic_pred_exists_interleave T hodd) fun a _ => ?_
  simp only [interleave_odd_index_equals_y]
  constructor
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, mem_enumerable_decode_list_iff.2 hp, h1, ?_⟩
    rintro ⟨τ, hτ, hn⟩
    exact hn (h2 τ hτ)
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, mem_enumerable_decode_list_iff.1 hp, h1, fun τ hτ => ?_⟩
    by_contra hn
    exact h2 ⟨τ, hτ, hn⟩

end bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
