import Proofs.padic_computable_family_2
import Proofs.padic_minpoly_degree_bound

namespace number_field_discriminant_height_bounds

variable {A : Type} [Primcodable A]
  {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def primrec_fst_of_tuple {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem list_append_stream_empty_list {Ω : Type} (v : ℕ → Ω) : primrec_fst_of_tuple [] v = v := by
  funext i; simp [primrec_fst_of_tuple]

theorem list_append_stream_cons {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    primrec_fst_of_tuple (x :: w) v = fun i => Nat.casesOn i x (primrec_fst_of_tuple w v) := by
  funext i; cases i <;> simp [primrec_fst_of_tuple]

theorem list_append_stream_within_bounds {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    primrec_fst_of_tuple w v i = w[i] := by
  simp [primrec_fst_of_tuple, h]

theorem list_append_stream_beyond_length {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    primrec_fst_of_tuple w v (n + i) = v i := by
  subst h; simp [primrec_fst_of_tuple]

theorem arith_formula_definable.primcodable_congr_number_field_discriminant_height_bounds (h : arith_formula_definable P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    arith_formula_definable Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem arith_formula_definable.holds_for_neg (h : arith_formula_definable P) : arith_formula_definable fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, arith_formula.truncation_cone_approximation]⟩

theorem arith_formula_definable.holds_for_and (h : arith_formula_definable P) (h' : arith_formula_definable Q) :
    arith_formula_definable fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 hφ hψ),
    fun a p _ v => by simp only [h, h', arith_formula.truncation_cone_approximation]⟩

theorem arith_formula_definable.comp {B : Type} [Primcodable B] (h : arith_formula_definable P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    arith_formula_definable fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .multi_poly_index_map (l b) (φ (g b)),
    prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 6) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (prime_ideal_containment_set.computable_encode_computable_function_closure_5 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, arith_formula.truncation_cone_approximation]⟩

theorem arith_formula_definable.index {B : Type} [Primcodable B] (h : arith_formula_definable P) {g : B → A}
    (hg : Computable g) : arith_formula_definable fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem arith_formula_definable.const {q : A → Prop} (hq : ComputablePred q) :
    arith_formula_definable fun a _ _ _ => q a := by
  classical
  exact ((computably_representable.computable_if_computable_function_closure_5 hq computably_representable.zero_2 computably_representable.one_2).eq computably_representable.zero_2).primcodable_congr_number_field_discriminant_height_bounds fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem iterate_shift_iff_exists_list (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : arith_formula) (v : ℕ → PadicAlgCl p) :
    (arith_formula.ex^[n] φ).truncation_cone_approximation p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.truncation_cone_approximation p (primrec_fst_of_tuple w v) := by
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

theorem arith_formula_definable.computable_exists_list_shift (h : arith_formula_definable P) {n : A → ℕ} (hn : Computable n) :
    arith_formula_definable fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (primrec_fst_of_tuple w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => arith_formula.ex^[n a] (φ a), (prime_ideal_containment_set.iterate (h := fun _ c => Nat.pair 5 c)
    (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, iterate_shift_iff_exists_list]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, arith_formula.arith_term_encode]

theorem arith_formula_definable.computable_forall_list {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : arith_formula_definable R)
    {l : A → List B} (hl : Computable l) :
    arith_formula_definable fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).arith_term_encode s))
      (s := fun _ => (arith_formula.eq (.nat 0) (.nat 0)).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (hφ.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [arith_formula.truncation_cone_approximation]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem arith_formula_definable.or_2 (h : arith_formula_definable P) (h' : arith_formula_definable Q) :
    arith_formula_definable fun a p _ v => P a p v ∨ Q a p v :=
  (h.holds_for_neg.holds_for_and h'.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by tauto

theorem arith_formula_definable.holds_for_imp (h : arith_formula_definable P) (h' : arith_formula_definable Q) :
    arith_formula_definable fun a p _ v => P a p v → Q a p v :=
  (h.holds_for_and h'.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by tauto

theorem arith_formula_definable.iff (h : arith_formula_definable P) (h' : arith_formula_definable Q) :
    arith_formula_definable fun a p _ v => P a p v ↔ Q a p v :=
  ((h.holds_for_imp h').holds_for_and (h'.holds_for_imp h)).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by tauto

theorem arith_formula_definable.forall_list_of_length (h : arith_formula_definable P) {n : A → ℕ} (hn : Computable n) :
    arith_formula_definable fun a p _ v => ∀ w : List (PadicAlgCl p), w.length = n a → P a p (primrec_fst_of_tuple w v) :=
  (h.holds_for_neg.computable_exists_list_shift hn).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem arith_formula_definable.exists_list {B : Type} [Primcodable B] {R : p_adic_family_predicate (A × B)} (h : arith_formula_definable R)
    {l : A → List B} (hl : Computable l) : arith_formula_definable fun a p _ v => ∃ b ∈ l a, R (a, b) p v :=
  (h.holds_for_neg.computable_forall_list hl).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem arith_formula_definable.forall_nat_bounded {R : p_adic_family_predicate (A × ℕ)} (h : arith_formula_definable R) {n : A → ℕ} (hn : Computable n) :
    arith_formula_definable fun a p _ v => ∀ i < n a, R (a, i) p v :=
  (h.computable_forall_list (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem arith_formula_definable.exists_nat_bounded {R : p_adic_family_predicate (A × ℕ)} (h : arith_formula_definable R) {n : A → ℕ} (hn : Computable n) :
    arith_formula_definable fun a p _ v => ∃ i < n a, R (a, i) p v :=
  (h.exists_list (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem arith_formula_definable.computable_forall_finite {ι : Type} [Finite ι] {R : ι → p_adic_family_predicate A} (h : ∀ i, arith_formula_definable (R i)) :
    arith_formula_definable fun a p _ v => ∀ i, R i a p v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, arith_formula_definable fun a p _ v => ∀ i ∈ s, R i a p v from
    (this Finset.univ).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (computably_representable.zero_2.eq computably_representable.zero_2).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp
  | insert i s _ ih => exact ((h i).holds_for_and ih).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem arith_formula_definable.computable_exists_finite {ι : Type} [Finite ι] {R : ι → p_adic_family_predicate A} (h : ∀ i, arith_formula_definable (R i)) :
    arith_formula_definable fun a p _ v => ∃ i, R i a p v :=
  (arith_formula_definable.computable_forall_finite fun i => (h i).holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

section
open Polynomial

noncomputable def partial_sum_polynomial_eval {Ω : Type} [Field Ω] (n : ℕ) (u : ℕ → Ω) (z : Ω) : Ω :=
  ∑ i ∈ Finset.range n, u i * z ^ i

theorem partial_sum_eq_aeval {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} {u : ℕ → Ω} {g : F[X]}
    (hg : g.degree < n) (h : ∀ i < n, u i = algebraMap F Ω (g.coeff i)) :
    partial_sum_polynomial_eval n u = fun z => aeval z g := by
  funext z
  by_cases g_at_base : g = 0
  · subst g_at_base
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]).trans
      (map_zero _).symm
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt g_at_base).2 hg)]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), Algebra.smul_def]

theorem computably_representable.partial_sum_polynomial_eval {F : valuation_class_entropy_decomposition_determinant_2 A} (h : computably_representable F) {n : A → ℕ} (hn : Computable n) :
    computably_representable fun a p _ v => partial_sum_polynomial_eval (n a) v (F a p v) :=
  computably_representable.finsum_x ((computably_representable.G_base_variable Computable.snd).mul ((h.comp Computable.fst).pow Computable.snd)) hn

theorem arith_formula_definable.computable_polynomial_interpolation {n : A → ℕ} (hn : Computable n)
    {C : A → ∀ (p : ℕ) [Fact p.Prime], ℕ → PadicAlgCl p → Prop}
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hC : arith_formula_definable fun (x : A × ℕ) p _ v => C x.1 p x.2 (v x.2))
    (hR : arith_formula_definable fun a p _ v => R a p (partial_sum_polynomial_eval (n a) v) fun i => v (n a + i)) :
    arith_formula_definable fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧
      (∀ i < n a, C a p i (algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i))) ∧
      R a p (fun z => aeval z g) v := by
  refine (((((computably_representable.G_base_variable Computable.snd).lift_to_extended_index.holds_for_and hC).forall_nat_bounded hn).holds_for_and hR).computable_exists_list_shift hn).primcodable_congr_number_field_discriminant_height_bounds
    fun a p _ v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, h1, h2⟩
    choose! c hc using fun i hi => (h1 i hi).1
    have co_intertwining : ∀ i < n a, primrec_fst_of_tuple w v i = algebraMap ℚ_[p] (PadicAlgCl p)
        ((∑ i ∈ Finset.range (n a), monomial i (c i)).coeff i) := fun i hi => by
      simp [coeff_monomial, hi, hc i hi]
    have hd : (∑ i ∈ Finset.range (n a), monomial i (c i)).degree < n a :=
      (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
        simp [coeff_monomial, hm]
    refine ⟨_, hd, fun i hi => co_intertwining i hi ▸ (h1 i hi).2, ?_⟩
    simpa only [partial_sum_eq_aeval hd co_intertwining, list_append_stream_beyond_length hw] using h2
  · rintro ⟨g, hg, h1, h2⟩
    have hw : ((List.range (n a)).map fun i =>
      algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)).length = n a := by simp
    have co_intertwining : ∀ i < n a, primrec_fst_of_tuple ((List.range (n a)).map fun i =>
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)) v i =
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i) := fun i hi => by
      rw [list_append_stream_within_bounds _ (hw.symm ▸ hi)]; simp
    refine ⟨_, hw, fun i hi => ⟨⟨_, (co_intertwining i hi).symm⟩, (co_intertwining i hi).symm ▸ h1 i hi⟩, ?_⟩
    simpa only [partial_sum_eq_aeval hg co_intertwining, list_append_stream_beyond_length hw] using h2

theorem arith_formula_definable.padic_approximation_by_polynomials {n : A → ℕ} (hn : Computable n)
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hR : arith_formula_definable fun a p _ v => R a p (partial_sum_polynomial_eval (n a) v) fun i => v (n a + i)) :
    arith_formula_definable fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧ R a p (fun z => aeval z g) v :=
  (arith_formula_definable.computable_polynomial_interpolation hn (C := fun _ _ _ _ z => z = z)
    ((computably_representable.G_base_variable Computable.snd).eq (computably_representable.G_base_variable Computable.snd)) hR).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

end

theorem padic_adjoin_degree_bound :
    arith_formula_definable fun (a : ℕ × List (ℕ × ℕ)) p _ v =>
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z | ∃ x ∈ a.2, z = v x.1}) ≤ a.1 ∧
      ∃ γ ∈ stabilizer_of_fixed_point (Set.range (algebraMap ℚ_[p] (PadicAlgCl p))), ∀ x ∈ a.2, γ (v x.1) = v x.2 := by
  have h1 := arith_formula_definable.padic_approximation_by_polynomials (A := ℕ × List (ℕ × ℕ)) Computable.fst
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.1)
    (((computably_representable.G_base_variable (by fun_prop)).partial_sum_polynomial_eval Computable.fst).eq
      ((computably_representable.G_base_variable (by fun_prop)).pow Computable.fst))
  have h2 := arith_formula_definable.padic_approximation_by_polynomials (A := ℕ × List (ℕ × ℕ)) (n := fun a => a.1 + 1) (by fun_prop)
    (R := fun a _ _ f v => f (v 0) = 0 ∧ f (v 1) ≠ 0)
    ((((computably_representable.G_base_variable (by fun_prop)).partial_sum_polynomial_eval (by fun_prop)).eq computably_representable.zero_2).holds_for_and
      (((computably_representable.G_base_variable (by fun_prop)).partial_sum_polynomial_eval (by fun_prop)).eq computably_representable.zero_2).holds_for_neg)
  have hn : Computable fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.fst
  have h3 := arith_formula_definable.padic_approximation_by_polynomials hn
    (R := fun a _ _ f v => f (v 0) = v (2 + a.2.1) ∧ f (v 1) = v (2 + a.2.2))
    ((((computably_representable.G_base_variable (prime_ideal_containment_set.add hn (Computable.const 0))).partial_sum_polynomial_eval hn).eq
        (computably_representable.G_base_variable (prime_ideal_containment_set.add hn (prime_ideal_containment_set.add (Computable.const 2) (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))))).holds_for_and
      (((computably_representable.G_base_variable (prime_ideal_containment_set.add hn (Computable.const 1))).partial_sum_polynomial_eval hn).eq
        (computably_representable.G_base_variable (prime_ideal_containment_set.add hn (prime_ideal_containment_set.add (Computable.const 2) (prime_ideal_containment_set.snd Computable.snd))))))
  refine ((h1.holds_for_and (h2.holds_for_neg.holds_for_and (h3.computable_forall_list Computable.snd))).computable_exists_list_shift (Computable.const 2)).primcodable_congr_number_field_discriminant_height_bounds
    fun a p _ v => ?_
  rw [padic_degree_norm_equivalences.adjoin_dim_equiv_theta_condition a.2 (fun x => v x.1) (fun x => v x.2) a.1]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨primrec_fst_of_tuple w v 0, primrec_fst_of_tuple w v 1, by simpa only [list_append_stream_beyond_length hw] using h⟩
  · rintro ⟨θ, θ', h⟩
    exact ⟨[θ, θ'], rfl, by simp only [list_append_stream_beyond_length (w := [θ, θ']) (n := 2) rfl]; exact h⟩

theorem padic_minpoly_degree_norm_bound :
    arith_formula_definable fun (a : ℕ × ℕ) p _ v =>
      (minpoly ℚ_[p] (v 0)).natDegree ≤ a.1 ∧ ‖v 0‖ < ‖(2 : PadicAlgCl p)‖ ^ a.2 := by
  have h1 := arith_formula_definable.computable_polynomial_interpolation (A := (ℕ × ℕ) × ℕ) Computable.snd
    (C := fun a p _ i c => c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ (a.1.2 * (a.2 - i)) / c)
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.2)
    (((computably_representable.G_base_variable Computable.snd).eq computably_representable.zero_2).or_2
      (((computably_representable.computable_of_nat 2).pow (prime_ideal_containment_set.mul (prime_ideal_containment_set.snd (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.fst))
        (prime_ideal_containment_set.sub_2 (prime_ideal_containment_set.snd Computable.fst) Computable.snd))).map_div_2 (computably_representable.G_base_variable Computable.snd)).padic_alg_cl_is_integral_over_z_p.holds_for_neg)
    (((computably_representable.G_base_variable (prime_ideal_containment_set.add Computable.snd (Computable.const 0))).partial_sum_polynomial_eval Computable.snd).eq
      ((computably_representable.G_base_variable (prime_ideal_containment_set.add Computable.snd (Computable.const 0))).pow Computable.snd))
  refine (h1.exists_nat_bounded (n := fun a => a.1 + 1) (by fun_prop)).primcodable_congr_number_field_discriminant_height_bounds fun a p _ v => ?_
  rw [padic_degree_norm_equivalences.padic_algcl_degree_norm_equiv _ _ (pow_pos (norm_pos_iff.2 two_ne_zero) _)]
  simp only [padic_degree_norm_equivalences.padic_norm_power_equiv, ← pow_mul]

theorem arith_formula_definable.computable_pred_from_encoding [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] {e : valuation_transfer_main} (he : primcodable_structure e) (h : arith_formula_definable P) :
    ComputablePred fun x : A × ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 he.sat (g := fun x : A × ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic => ((x.2.1, (φ x.1).arith_term_encode), x.2.2))
    (((prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd).pair (hφ.comp Computable.fst)).pair (prime_ideal_containment_set.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (arith_formula.injective_key_galois_stabilizer_arithmetic_3 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end number_field_discriminant_height_bounds
