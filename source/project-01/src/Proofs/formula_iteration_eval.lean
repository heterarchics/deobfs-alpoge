import Proofs.representable_integral_closure

namespace number_field_discriminant_height_bounds

open number_field_discriminant_height_bounds.K MvPolynomial

theorem polynomial_eval_substitution_preservation {ι : Type} {f g : expr_x}
    (hf : is_constructible_predicate (fun _ _ _ x => x none = f.eval fun i => x (some i) : number_field_discriminant_height_bounds.K.root_coefficient_relations ℤ (Option ℕ)))
    (hg : is_constructible_predicate (fun _ _ _ x => x none = g.eval fun i => x (some i) : number_field_discriminant_height_bounds.K.root_coefficient_relations ℤ (Option ℕ))) (s : ℕ → ι)
    {Q : ∀ (Ω : Type) [Field Ω], (ι → Ω) → Ω → Ω → Prop}
    (hQ : is_constructible_predicate (fun Ω _ _ x => Q Ω (fun i => x (.inl i)) (x (.inr true)) (x (.inr false)) :
      number_field_discriminant_height_bounds.K.root_coefficient_relations ℤ (ι ⊕ Bool))) :
    is_constructible_predicate (fun Ω _ _ x => Q Ω x (f.eval fun i => x (s i)) (g.eval fun i => x (s i)) : number_field_discriminant_height_bounds.K.root_coefficient_relations ℤ ι) :=
  (is_constructible_predicate.ex (P := fun Ω _ _ x (y : Bool → Ω) => (y true = f.eval fun i => x (s i)) ∧
      (y false = g.eval fun i => x (s i)) ∧ Q Ω x (y true) (y false))
    ((hf.sum_option_equiv fun o => o.elim (.inr true) fun i => .inl (s i)).holds_for_and
      ((hg.sum_option_equiv fun o => o.elim (.inr false) fun i => .inl (s i)).holds_for_and hQ))).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, a, b, c⟩ => a ▸ b ▸ c, fun c => ⟨fun t => cond t _ _, rfl, rfl, c⟩⟩

theorem polynomial_eval_option_nat_trivial (t : expr_x) :
    is_constructible_predicate (fun _ _ _ x => x none = t.eval fun i => x (some i) : number_field_discriminant_height_bounds.K.root_coefficient_relations ℤ (Option ℕ)) := by
  induction t with
  | var i => exact (is_constructible_predicate.eq (X none) (X (some i))).congr fun _ _ _ _ _ => by simp [expr_x.eval]
  | nat n => exact (is_constructible_predicate.eq (X none) n).congr fun _ _ _ _ _ => by simp [expr_x.eval]
  | add a b ha hb =>
    exact polynomial_eval_substitution_preservation ha hb some (Q := fun _ _ x y z => x none = y + z)
      ((is_constructible_predicate.eq (X (.inl none)) (X (.inr true) + X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | mul a b ha hb =>
    exact polynomial_eval_substitution_preservation ha hb some (Q := fun _ _ x y z => x none = y * z)
      ((is_constructible_predicate.eq (X (.inl none)) (X (.inr true) * X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | neg a ha =>
    exact polynomial_eval_substitution_preservation ha ha some (Q := fun _ _ x y _ => x none = -y)
      ((is_constructible_predicate.eq (X (.inl none)) (-X (.inr true))).congr fun _ _ _ _ _ => by simp)
  | inv a ha =>
    refine polynomial_eval_substitution_preservation ha ha some (Q := fun _ _ x y _ => x none = y⁻¹)
      (((is_constructible_predicate.eq (X (.inl none) * X (.inr true)) 1).or_2 ((is_constructible_predicate.eq (X (.inl none)) 0).holds_for_and
        (is_constructible_predicate.eq (X (.inr true)) 0))).congr fun _ _ _ _ x => ?_)
    simp only [eval₂_mul, eval₂_X, eval₂_one, eval₂_zero]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h, k⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h, k, inv_zero]
    · by_cases k : x (.inr true) = 0 <;> simp [h, k]

theorem formula_empty_set_satisfaction (φ : arith_formula) : is_constructible_predicate (fun _ _ _ x => φ.representable ∅ ∅ x : number_field_discriminant_height_bounds.K.root_coefficient_relations ℤ ℕ) := by
  induction φ with
  | eq a b =>
    exact polynomial_eval_substitution_preservation (polynomial_eval_option_nat_trivial a) (polynomial_eval_option_nat_trivial b) id (Q := fun _ _ _ y z => y = z)
      ((is_constructible_predicate.eq (X (.inr true)) (X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | base a => exact is_constructible_predicate.const False
  | int a => exact is_constructible_predicate.const False
  | not a ha => exact ha.holds_for_neg
  | and a b ha hb => exact ha.holds_for_and hb
  | ex a ha =>
    refine is_constructible_predicate.ae_exists_of_option (P := fun Ω _ _ x y => a.representable ∅ ∅ fun i => Nat.casesOn (motive := fun _ => Ω) i y x)
      ((ha.sum_option_equiv fun i => Nat.casesOn (motive := fun _ => Option ℕ) i none some).congr fun _ _ _ _ x => iff_of_eq ?_)
    congr 1
    funext i
    cases i <;> rfl
  | multi_poly_index_map l a ha => exact ha.sum_option_equiv fun i => l.getD i 0

section
variable {Ω : Type} [Field Ω] {P O : Set Ω}

theorem iterate_formula_list_characterization (n : ℕ) (φ : arith_formula) (v : ℕ → Ω) :
    (arith_formula.ex^[n] φ).representable P O v ↔ ∃ w : List Ω, w.length = n ∧ φ.representable P O (primrec_fst_of_tuple w v) := by
  induction n generalizing φ with
  | zero => simp [list_append_stream_empty_list]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [list_append_stream_cons]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [list_append_stream_cons] at hx⟩

def formula_negated_iteration_not (φ : arith_formula) : arith_formula := .not (arith_formula.ex^[φ.arith_term_encode + 1] φ.not)

theorem negated_iteration_universal_equivalence (φ : arith_formula) (v : ℕ → Ω) : (formula_negated_iteration_not φ).representable P O v ↔ ∀ w, φ.representable P O w := by
  rw [formula_negated_iteration_not, arith_formula.representable, iterate_formula_list_characterization]
  refine ⟨fun h w => by_contra fun k => h ⟨(List.range (φ.arith_term_encode + 1)).map w, by simp, fun c => k ?_⟩,
    fun h ⟨_, _, k⟩ => k (h _)⟩
  refine (arithmetization_and_computable_predicates.predicate_invariant_on_initial_segment φ fun i hi => ?_).1 c
  simp [primrec_fst_of_tuple, Nat.lt_succ_of_le hi]

def polynomial_from_list_fold (l : List ℕ) : expr_x :=
  l.foldr (fun i s => .add (.mul s (.var 0)) (.var (i + 1))) (.nat 1)

theorem polynomial_range_eval_identity (n : ℕ) (x : Ω) (v : ℕ → Ω) : (polynomial_from_list_fold (List.range n)).eval (fun i => Nat.casesOn i x v) =
    x ^ n + ∑ i ∈ Finset.range n, v i * x ^ i := by
  suffices ∀ s : expr_x, ((List.range n).foldr (fun i s => expr_x.add (.mul s (.var 0)) (.var (i + 1))) s).eval
      (fun i => Nat.casesOn i x v) = s.eval (fun i => Nat.casesOn i x v) * x ^ n +
        ∑ i ∈ Finset.range n, v i * x ^ i by simpa [expr_x.eval, polynomial_from_list_fold] using this (.nat 1)
  induction n with
  | zero => simp
  | succ n ih =>
    intro s
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr, expr_x.eval, Nat.rec_zero]
    ring

def algebraic_closure_formula (n : ℕ) : arith_formula := .and (.and (.not (.base (.var 0))) (.not (.int (.var 0))))
  (.ex (.eq (polynomial_from_list_fold (List.range (n + 1))) (.nat 0)))

open Polynomial in
theorem algebraic_closure_formula_iff : (∀ n v, (algebraic_closure_formula n).representable P O v) ↔ P = ∅ ∧ O = ∅ ∧ IsAlgClosed Ω := by
  have e (n) (v : ℕ → Ω) : (algebraic_closure_formula n).representable P O v ↔ (v 0 ∉ P ∧ v 0 ∉ O) ∧
      ∃ x, x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), v i * x ^ i = 0 :=
    and_congr_right' (exists_congr fun x => by rw [← polynomial_range_eval_identity, ← Nat.cast_zero (R := Ω)]; rfl)
  simp only [e]
  refine ⟨fun h => ⟨Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.1,
    Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.2,
    .of_exists_root _ fun p m i => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n p.coeff).2
    refine ⟨x, ?_⟩
    rw [m.as_sum, hn]
    simpa [Polynomial.eval_finsetSum] using hx
  · rintro ⟨rfl, rfl, _⟩ n v
    refine ⟨⟨id, id⟩, ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (v i) * Polynomial.X ^ i) (by
        rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
        · exact_mod_cast n.succ_ne_zero
        · rw [degree_X_pow]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi =>
            (degree_C_mul_X_pow_le _ _).trans_lt ?_)
          exact_mod_cast Finset.mem_range.1 hi)
    exact ⟨x, by simpa [Polynomial.eval_finsetSum] using hx⟩

end

variable {A : Type} [Primcodable A]

theorem computable_formula_repred {φ : A → arith_formula} (h : Computable fun a => (φ a).arith_term_encode) :
    REPred fun a => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (v : ℕ → Ω), (φ a).representable ∅ ∅ v := by
  have h1 : Computable fun x : ℕ × ℕ => (polynomial_from_list_fold (List.range (x.2 + 1))).arith_term_encode :=
    (prime_ideal_containment_set.foldr (f := fun x : ℕ × ℕ => List.range (x.2 + 1)) (by fun_prop)
      (h := fun _ i s => Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair s (Nat.pair 0 0)))
        (Nat.pair 0 (i + 1)))) (s := fun _ => Nat.pair 1 1) (by fun_prop) (by fun_prop)).of_eq
      fun x => by
        rw [polynomial_from_list_fold]
        induction List.range (x.2 + 1) with
        | nil => rfl
        | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have h2 : Computable fun x : ℕ × ℕ => (algebraic_closure_formula x.2).arith_term_encode :=
    prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const _) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 5)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 0) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 h1 (.const _)))))
  have h3 : Computable fun a => (formula_negated_iteration_not (φ a)).arith_term_encode :=
    prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 3) ((prime_ideal_containment_set.iterate (h := fun _ c => Nat.pair 5 c)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 5) Computable.snd) (prime_ideal_containment_set.add h (.const 1)) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 3) h)).of_eq
        fun a => by
          induction (φ a).arith_term_encode + 1 with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, arith_formula.arith_term_encode])
  refine (recursively_enumerable_predicates_2.redpred_comp_computable (valid_representer_dup h2) ((Computable.const 0).pair h3)).of_eq fun a =>
    ⟨?_, fun k => ⟨_, rfl, fun Ω _ P O m => ?_⟩⟩
  · rintro ⟨ψ, e, k⟩ Ω _ _
    rw [formula_code_injective e] at k
    exact (negated_iteration_universal_equivalence _ _).1 (k Ω ∅ ∅ (algebraic_closure_formula_iff.2 ⟨rfl, rfl, ‹_›⟩))
  · obtain ⟨rfl, rfl, _⟩ := algebraic_closure_formula_iff.1 m
    exact (negated_iteration_universal_equivalence _ _).2 (k Ω)

theorem prime_spectrum_kernel_realization (q : PrimeSpectrum (MvPolynomial ℕ ℤ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (x : ℕ → Ω), RingHom.ker (eval₂Hom (Int.castRingHom Ω) x) = q.asIdeal := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal))
  let l : MvPolynomial ℕ ℤ →+* L := ((algebraMap _ L).comp
    (algebraMap _ (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)))).comp (Ideal.Quotient.mk q.asIdeal)
  refine ⟨L, _, inferInstance, fun i => l (X i), ?_⟩
  rw [show eval₂Hom (Int.castRingHom L) (fun i => l (X i)) = l from
    ringHom_ext (fun a => by simp) fun i => by simp,
    RingHom.ker_comp_of_injective _ (f := (algebraMap _ L).comp _)
      ((algebraMap (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)) L).injective.comp (IsFractionRing.injective _ _)),
    Ideal.mk_ker]

end number_field_discriminant_height_bounds
