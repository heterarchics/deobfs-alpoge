import Proofs.diophantine_approximation_data
import Proofs.quadratic_form_dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation number_field_data value_group_of_family Over)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield)
noncomputable section
variable {ι ι' τ τ' : Type}

section
variable [Fintype ι] [Fintype ι'] {D : ℕ → ℕ} {w : ℕ → ℝ}
def number_theoretic_transfer (D : ℕ → ℕ) (w : ℕ → ℝ) (x : ι → Q) : Prop := ∃ c : ℕ, ∀ᶠ n in germ_filter, weighted_sum_sieve_parameters_and_approximation (to_int_finsupp n x) ≤ c * (D n : ℝ) ^ c * w n
def transcendence_setup_transcendence_approximation_main (D : ℕ → ℕ) (w : ℕ → ℝ) : Prop := ∀ᶠ n in germ_filter, 1 ≤ D n ∧ 1 ≤ w n
theorem entrywise_bound_add_group_action_estimates {D w : ℝ} (h : 1 ≤ D) (h' : 0 ≤ w) (a b : ℕ) :
    a * D ^ a * w + b * D ^ b * w ≤ (a + b : ℕ) * D ^ (a + b) * w := by
  rw [Nat.cast_add, add_mul, add_mul]
  gcongr <;> omega
theorem bounded_growth_pair_iff {a : Q} : bounded_value_group_property D w a ↔ number_theoretic_transfer D w ![1, a] := exists_congr fun _ => eventually_congr
  ((germ_one_eventually_one (K := dual_algebraic_closure_Q)).mono fun n h => by rw [show to_int_finsupp n ![1, a] = ![1, germ_rep a n] by ext i; fin_cases i; exacts [h, rfl]])
theorem number_theoretic_transfer.bounded_growth_valuation_transfer (p : transcendence_setup_transcendence_approximation_main D w) {x : ι → Q} {z : ι' → Q} (h : number_theoretic_transfer D w x) {g : Q} (g_at_base : g ≠ 0)
    (v : ∀ O : ValuationSubring Q, Over dual_algebraic_closure_Q O → ∀ i, O.valuation (g * z i) ≤ value_group_of_family O x) : number_theoretic_transfer D w z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (reduction_valuation_roth.height_const_zero (germ_rep 0 n)).trans_le (by simp)⟩
  obtain ⟨c, h⟩ := h
  obtain ⟨C, e⟩ := successor_via.valuation_inequality_to_logarithmic_bound z x z0 1 1 g_at_base fun O o => by
    rw [pow_one, pow_one, ← reduction_valuation_roth.ultrafilter_limit_structure_reduction_valuation_roth.sup_valuation_mul]
    exact Finset.sup_le fun i _ => v O o i
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine ⟨c + b, ?_⟩
  filter_upwards [h, e, p] with n h e p
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := entrywise_bound_add_group_action_estimates d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  rw [Nat.cast_one, one_mul, one_mul] at e
  exact le_trans e (by change weighted_sum_sieve_parameters_and_approximation (to_int_finsupp n x) + C ≤ _; linarith)
theorem number_theoretic_transfer.mul (p : transcendence_setup_transcendence_approximation_main D w) {x : ι → Q} {y : ι' → Q} (h : number_theoretic_transfer D w x) (h' : number_theoretic_transfer D w y) (x0 : x ≠ 0) (residual_vector : y ≠ 0) :
    number_theoretic_transfer D w fun i : ι × ι' => x i.1 * y i.2 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h', p, vector_x_one_ne_zero x0, vector_x_one_ne_zero residual_vector, eventually_all.2 fun i : ι × ι' => germ_mul_eventually_mul (x i.1) (y i.2)] with n h h' p u v e
  exact ((congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext e)).trans (reduction_valuation_roth.height_mul_additive u v)).trans_le
    ((add_le_add h h').trans (entrywise_bound_add_group_action_estimates (Nat.one_le_cast.2 p.1) (zero_le_one.trans p.2) a b))
theorem valuation_of_element_le_sup_valuation (O : ValuationSubring Q) {x : ι → Q} {a : Q} (h : ∃ i, x i = a) : O.valuation a ≤ value_group_of_family O x :=
  h.elim fun i e => e ▸ Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem number_theoretic_transfer.map_div_2 (p : transcendence_setup_transcendence_approximation_main D w) {x : ι → Q} (h : number_theoretic_transfer D w x) (i j : ι) : bounded_value_group_property D w (x i / x j) := by
  rcases eq_or_ne (x j) 0 with e | e
  · exact bounded_growth_pair_iff.2 (number_theoretic_transfer.bounded_growth_valuation_transfer p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n => (reduction_valuation_roth.height_const_zero (germ_rep 1 n)).trans_le (by simp)⟩
      one_ne_zero fun O _ l => by fin_cases l <;> simp [e, value_group_of_family])
  · exact bounded_growth_pair_iff.2 (h.bounded_growth_valuation_transfer p e fun O _ l => by
      fin_cases l
      exacts [valuation_of_element_le_sup_valuation O ⟨j, (mul_one _).symm⟩, valuation_of_element_le_sup_valuation O ⟨i, (mul_div_cancel₀ _ e).symm⟩])
theorem exists_sublist_covering (p : transcendence_setup_transcendence_approximation_main D w) (s : Finset Q) (h : ∀ a ∈ s, bounded_value_group_property D w a) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → Q),
    number_theoretic_transfer D w x ∧ (∃ i, x i = 1) ∧ ∀ a ∈ s, ∃ i, x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, ⟨0, .of_forall fun n => (reduction_valuation_roth.height_const_zero (germ_rep 1 n)).trans_le (by simp)⟩,
      ⟨(), rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ι, _, x, a1, ⟨i, a2⟩, a3⟩ := ih fun b e => h b (Finset.mem_insert_of_mem e)
    exact ⟨_, inferInstance, _, a1.mul p (bounded_growth_pair_iff.1 (h a (Finset.mem_insert_self _ _)))
      (Function.ne_iff.2 ⟨i, a2.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨0, one_ne_zero⟩), ⟨(i, 0), by simp [a2]⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨(i, 1), by simp [a2]⟩, fun b e => (a3 b e).elim fun l q => ⟨(l, 0), by simp [q]⟩⟩⟩
theorem membership_iff_scalar_bounded (p : transcendence_setup_transcendence_approximation_main D w) {a : Q} : a ∈ subfield_bounded_by_D_w D w ↔ bounded_value_group_property D w a := by
  refine ⟨fun h => ?_, fun h => Subfield.subset_closure h⟩
  have n0 : ∀ a : Q, ![1, a] ≠ 0 := fun a => Function.ne_iff.2 ⟨0, one_ne_zero⟩
  induction h using Subfield.closure_induction with
  | mem _ h => exact h
  | one => simpa using (number_theoretic_transfer.map_div_2 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n =>
      (reduction_valuation_roth.height_const_zero (germ_rep 1 n)).trans_le (by simp)⟩ () ())
  | add a b _ _ h h' => exact bounded_growth_pair_iff.2 (((bounded_growth_pair_iff.1 h).mul p (bounded_growth_pair_iff.1 h') (n0 _) (n0 _)).bounded_growth_valuation_transfer p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuation_of_element_le_sup_valuation O ⟨(0, 0), rfl⟩, (congrArg _ (one_mul _)).trans_le
        (O.valuation.map_add_le (valuation_of_element_le_sup_valuation O ⟨(1, 0), mul_one _⟩) (valuation_of_element_le_sup_valuation O ⟨(0, 1), one_mul _⟩))])
  | neg a _ h => exact bounded_growth_pair_iff.2 ((bounded_growth_pair_iff.1 h).bounded_growth_valuation_transfer p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuation_of_element_le_sup_valuation O ⟨0, (one_mul _).symm⟩, ((congrArg _ (one_mul _)).trans (O.valuation.map_neg a)).trans_le
        (valuation_of_element_le_sup_valuation O ⟨1, rfl⟩)])
  | inv a _ h => simpa using (bounded_growth_pair_iff.1 h).map_div_2 p 0 1
  | mul a b _ _ h h' => simpa using ((bounded_growth_pair_iff.1 h).mul p (bounded_growth_pair_iff.1 h') (n0 _) (n0 _)).map_div_2 p (1, 1) (0, 0)
theorem bounded_growth_of_members (p : transcendence_setup_transcendence_approximation_main D w) {z : ι → Q} (h : ∀ i, z i ∈ subfield_bounded_by_D_w D w) : number_theoretic_transfer D w z := by
  classical
  obtain ⟨_, _, x, a1, -, a3⟩ := exists_sublist_covering p (Finset.univ.image z) (Finset.forall_mem_image.2 fun i _ => (membership_iff_scalar_bounded p).1 (h i))
  exact a1.bounded_growth_valuation_transfer p one_ne_zero fun O _ i => by rw [one_mul]; exact valuation_of_element_le_sup_valuation O (a3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
theorem bounded_set_is_subring (p : transcendence_setup_transcendence_approximation_main D w) : algebraically_closed_in_subfield (subfield_bounded_by_D_w D w) := fun a h => by
  classical
  obtain ⟨χ, m, e⟩ := h.isIntegral
  obtain ⟨_, _, x, a1, a2, a3⟩ := exists_sublist_covering p ((Finset.range χ.natDegree).image fun i => (χ.coeff i : Q))
    (Finset.forall_mem_image.2 fun i _ => (membership_iff_scalar_bounded p).1 (χ.coeff i).2)
  refine (membership_iff_scalar_bounded p).2 (bounded_growth_pair_iff.2 (a1.bounded_growth_valuation_transfer p one_ne_zero fun O _ l => ?_))
  rw [one_mul]
  fin_cases l
  · exact valuation_of_element_le_sup_valuation O a2
  refine not_lt.1 fun q : _ < O.valuation a => ?_
  have field_extension_valuation_closure : 1 < O.valuation a := ((map_one _).ge.trans (valuation_of_element_le_sup_valuation O a2)).trans_lt q
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul] at e
  refine (O.valuation.map_sum_lt (g := O.valuation a ^ χ.natDegree) (pow_ne_zero _ (zero_lt_one.trans field_extension_valuation_closure).ne')
    fun i hi => ?_).ne (by rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow])
  rw [map_mul, map_pow]
  exact (mul_lt_mul_of_pos_right ((valuation_of_element_le_sup_valuation O (a3 _ (Finset.mem_image_of_mem _ hi))).trans_lt q)
    (pow_pos (zero_lt_one.trans field_extension_valuation_closure) i)).trans_le ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ field_extension_valuation_closure.le (Finset.mem_range.1 hi)))
end

theorem sieve_parameter_conditions.probability_x {K : Type} [Field K] {σ : K →+* dual_algebraic_closure_Q} {m : ℕ} (C : sieve_parameter_conditions σ m) : homogeneous_prime_annihilator m (fun i => map σ (C.ι i)) (map σ C.q) :=
  ⟨⟨fun i => (C.hom.1 i).map σ, C.hom.2.map σ⟩, fun t h => C.lie_module_property t fun i => (eval_map σ t _).symm.trans (h i), C.prime,
    by rw [← map_bind₁, C.on, map_zero]⟩
theorem enriched_data.lam_ge_1 {δ n : ℕ} (d : enriched_data δ n) : 1 ≤ d.D := (sieve_parameter_conditions.probability_x (d.C.C 0)).to_nat_primrec.trans_le (d.C.le 0 (Nat.zero_le _))

namespace ultrafilter_limit_homomorphism
variable {δ : ℕ} (S : ultrafilter_limit_homomorphism δ)
theorem probability_x (n : ℕ) (j : ℤ) : homogeneous_prime_annihilator (S.m n j) (S.ι n j) (map (S.d n).σ ((S.d n).C.C (S.tag_of n j)).q) := sieve_parameter_conditions.probability_x _
theorem eq_scaled_up (n : ℕ) (j : ℤ) (t : Fin 2 → dual_algebraic_closure_Q) : scaled_y0 (S.ι n j) t = ((S.d n).C.C (S.tag_of n j)).scaled_y0 t :=
  _root_.funext fun _ => eval_map _ _ _
theorem index_shift_eventually (j : ℤ) (i : ℕ) : ∀ᶠ n in germ_filter, (S.tag_of n j : ℤ) = S.j₀ n + j ∧ S.tag_of n (j + i) = S.tag_of n j + i ∧
    S.tag_of n j + i ≤ 2 * (S.d n).J := (S.shift_join (j.natAbs + i)).mono fun n h => by simp only [tag_of]; omega
theorem degree_tau_bound_convergence : transcendence_setup_transcendence_approximation_main (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J := .of_forall fun n =>
  ⟨(S.d n).lam_ge_1, (S.d n).one.1.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity)))⟩
theorem membership_in_iff_eventually_in_range {a : Q} : a ∈ S.var_index_eq ↔ ∀ᶠ n in germ_filter, germ_rep a n ∈ (S.d n).σ.range :=
  ⟨fun h => (Subfield.closure_le (t := subfield_of_germs fun n => (S.d n).σ.fieldRange)).2 (fun _ h => h) h,
    fun h => Subfield.subset_closure h⟩
theorem eventually_in_range_implies_algebraic_closure {a : Q} (h : ∀ᶠ n in germ_filter, germ_rep a n ∈ (S.d n).σ.range) : a ∈ algebraicClosure S.var_index_eq Q :=
  (algebraicClosure S.var_index_eq Q).algebraMap_mem ⟨a, S.membership_in_iff_eventually_in_range.2 h⟩
theorem satisfies_specialization_and_algebraic_closure_transfer : algebraically_closed_in_subfield S.subfield_from_data := fun a h => bounded_set_is_subring S.degree_tau_bound_convergence _ (h.ringHom_of_comp_eq
  ((algebraMap S.algebraic_closure_type Q).restrict S.subfield_from_data _ fun _ h => h) (algebraMap S.algebraic_closure_type Q) (RingHom.injective _) rfl)
def Ext (b : ℕ) (E : ℕ → number_field_data) : Prop :=
  ∀ᶠ n in germ_filter, (∀ x, (S.d n).σ x ∈ (E n).F) ∧ finrank ℚ (E n).F ≤ b * finrank ℚ (S.d n).K
theorem fin (s : Finset S.algebraic_closure_type) : ∃ b E, S.Ext b E ∧ ∀ᶠ n in germ_filter, ∀ a ∈ s, germ_rep (a : Q) n ∈ (E n).F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n => ⟨(S.d n).σ.toRatAlgHom.fieldRange,
      (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finiteDimensional⟩, .of_forall fun n => ⟨fun x => ⟨x, rfl⟩,
        (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finrank_eq.ge.trans_eq (one_mul _).symm⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, E, h1, h2⟩ := ih
    obtain ⟨χ, c0, e⟩ := mem_algebraicClosure_iff.1 a.2
    obtain ⟨P, p1, p2⟩ := successor_via.rep_polynomial_degree_coeff (χ.map (algebraMap S.var_index_eq Q))
    have fd : ∀ n, FiniteDimensional (E n).F (IntermediateField.adjoin (E n).F {germ_rep (a : Q) n}) := fun n =>
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨b * χ.natDegree, fun n => ⟨(IntermediateField.adjoin (E n).F {germ_rep (a : Q) n}).restrictScalars ℚ,
      Module.Finite.trans (R := ℚ) (E n).F (IntermediateField.adjoin (E n).F {germ_rep (a : Q) n})⟩, ?_, h2.mono fun n h =>
        Finset.forall_mem_insert _ _ _ |>.2 ⟨IntermediateField.mem_adjoin_simple_self (E n).F _, fun c q =>
          (IntermediateField.adjoin (E n).F {germ_rep (a : Q) n}).algebraMap_mem ⟨_, h c q⟩⟩⟩
    have c1 := (Polynomial.map_ne_zero_iff (algebraMap S.var_index_eq Q).injective).2 c0
    filter_upwards [h1, p1, p2 a, germ_zero_eventually_zero (K := dual_algebraic_closure_Q), germ_ne_zero_eventually_ne_zero (Polynomial.leadingCoeff_ne_zero.2 c1), (eventually_all_finset
      (χ.map (algebraMap S.var_index_eq Q)).support).2 fun i _ => S.membership_in_iff_eventually_in_range.1 (χ.coeff i).2] with n h1 p1 p2 z integral_operator_analytic hc
    refine ⟨fun x => (IntermediateField.adjoin (E n).F {germ_rep (a : Q) n}).algebraMap_mem ⟨_, h1.1 x⟩,
      (finrank_mul_finrank ℚ (E n).F (IntermediateField.adjoin (E n).F {germ_rep (a : Q) n})).symm.trans_le
        ((Nat.mul_le_mul h1.2 ?_).trans_eq (mul_right_comm _ _ _))⟩
    obtain ⟨R, r⟩ : P n ∈ Polynomial.lifts (algebraMap (E n).F dual_algebraic_closure_Q) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      (p1.2 i).elim (fun q => ⟨0, q.1.symm⟩) fun q => (hc i q.1).elim fun x y =>
        ⟨⟨_, h1.1 x⟩, y.trans (by rw [q.2, Polynomial.coeff_map]; rfl)⟩
    have r : R.map (algebraMap (E n).F dual_algebraic_closure_Q) = P n := r
    have cross_ratio_field : R ≠ 0 := fun q => (p1.2 _).elim (fun u => Polynomial.leadingCoeff_ne_zero.2 c1 u.2) fun u =>
      integral_operator_analytic (u.2.symm.trans (by rw [← r, q, Polynomial.map_zero, Polynomial.coeff_zero]))
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← Polynomial.natDegree_map (algebraMap S.var_index_eq Q),
      ← p1.1, ← r, Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ cross_ratio_field ?_)
    rw [← Polynomial.eval_map_algebraMap, r]
    exact p2.1.symm.trans (by rw [Polynomial.eval_map_algebraMap, e]; exact z)
theorem int_valuation {b : ℕ} {E : ℕ → number_field_data} (h : S.Ext b E) {a : Q} (ha : ∀ᶠ n in germ_filter, germ_rep a n ∈ (E n).F) :
    a ∈ algebraicClosure S.var_index_eq Q := by
  have : ∀ᶠ n in germ_filter, ∃ c : Fin (b + 1) → dual_algebraic_closure_Q, c ≠ 0 ∧ (∀ i, c i ∈ (S.d n).σ.range) ∧ ∑ i, c i * germ_rep a n ^ (i : ℕ) = 0 := by
    filter_upwards [h, ha] with n h ha
    letI := ((S.d n).σ.codRestrict (E n).F h.1).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℚ (S.d n).K (E n).F
    have q := (finrank_mul_finrank ℚ (S.d n).K (E n).F).trans_le (h.2.trans_eq (mul_comm _ _))
    obtain ⟨c, c1, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (S.d n).K
      fun i : Fin (b + 1) => (⟨_, ha⟩ : (E n).F) ^ (i : ℕ) => by
        have := l.fintype_card_le_finrank.trans (Nat.le_of_mul_le_mul_left q finrank_pos)
        simp at this
    refine ⟨(S.d n).σ ∘ c, Function.ne_iff.2 ⟨i, (map_ne_zero _).2 c0⟩, fun i => ⟨_, rfl⟩, ?_⟩
    have := congrArg (E n).F.val c1
    rw [map_sum, map_zero] at this
    exact this
  obtain ⟨c, hc⟩ := this.choice
  obtain ⟨y, e⟩ := germ_finite_surjective c
  have m : ∀ i, y i ∈ S.var_index_eq := fun i => S.membership_in_iff_eventually_in_range.2 ((e.and hc).mono fun n q => (show germ_rep (y i) n = c n i from congrFun q.1 i).symm ▸ q.2.2.1 i)
  obtain ⟨i, residual_vector⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 fun z : y = 0 => ((e.and hc).and germ_zero_eventually_zero).exists.elim fun n q =>
    q.1.2.1 (q.1.1.symm.trans (z ▸ _root_.funext fun _ => q.2))
  refine mem_algebraicClosure_iff.2 ⟨∑ i : Fin (b + 1), Polynomial.monomial i ⟨y i, m i⟩, fun z => residual_vector ?_, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (Polynomial.coeff · i) z
  · have : ∑ i, y i * a ^ (i : ℕ) = block_map dual_algebraic_closure_Q (∑ i, germ_rep (y i) * germ_rep a ^ (i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, show ∀ a : Q, block_map dual_algebraic_closure_Q (germ_rep a) = a from germ_rep_coe_eq_id]
    simp only [map_sum, Polynomial.aeval_monomial]
    exact this.trans (Germ.coe_eq.2 ((e.and hc).mono fun n q => by simpa [← q.1, to_int_finsupp] using q.2.2.2))

variable {A B : MvPolynomial τ S.algebraic_closure_type}
theorem specialization_preserves_homogeneity {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (S.lift_mv_poly n A).IsHomogeneous e := trunc_preserves_homogeneity (h.map _) n
theorem polynomial_equality_iff_eventually_specialization_equality : A = B ↔ ∀ᶠ n in germ_filter, S.lift_mv_poly n A = S.lift_mv_poly n B :=
  (map_injective _ (algebraMap S.algebraic_closure_type Q).injective).eq_iff.symm.trans eq_iff_eventually_trunc_eq
theorem nonzero_polynomial_eventually_nonzero_specialization (h : A ≠ 0) : ∀ᶠ n in germ_filter, S.lift_mv_poly n A ≠ 0 :=
  nonzero_trunc_eventually_nonzero ((map_ne_zero_iff _ (map_injective _ (algebraMap S.algebraic_closure_type Q).injective)).2 h)
theorem specialization_additive_specialization_and_algebraic_closure_transfer (A B : MvPolynomial τ S.algebraic_closure_type) : ∀ᶠ n in germ_filter, S.lift_mv_poly n (A + B) = S.lift_mv_poly n A + S.lift_mv_poly n B := by
  simpa only [lift_mv_poly, map_add] using trunc_preserves_addition _ _
theorem block_matrix_mul_lattice_reduction_congruence (A B : MvPolynomial τ S.algebraic_closure_type) : ∀ᶠ n in germ_filter, S.lift_mv_poly n (A * B) = S.lift_mv_poly n A * S.lift_mv_poly n B := by
  simpa only [lift_mv_poly, map_mul] using trunc_preserves_multiplication _ _
theorem approx_preserves_constant_embedding (c : S.algebraic_closure_type) : ∀ᶠ n in germ_filter, S.lift_mv_poly n (C c : MvPolynomial τ _) = C (germ_rep (c : Q) n) := by
  simp only [lift_mv_poly, map_C]
  exact trunc_of_constant_germ _
theorem approx_preserves_variable (i : τ) : ∀ᶠ n in germ_filter, S.lift_mv_poly n (X i) = X i := by simpa only [lift_mv_poly, map_X] using germ_trunc_preserves_variable i
theorem approx_preserves_partial_derivative (i : τ) (A : MvPolynomial τ S.algebraic_closure_type) : ∀ᶠ n in germ_filter, S.lift_mv_poly n (pderiv i A) = pderiv i (S.lift_mv_poly n A) := by
  simpa only [lift_mv_poly, ← pderiv_map] using germ_trunc_commutes_with_formal_derivative i _
theorem approx_preserves_bind [Finite τ] (F : τ → MvPolynomial τ' S.algebraic_closure_type) (A : MvPolynomial τ S.algebraic_closure_type) :
    ∀ᶠ n in germ_filter, S.lift_mv_poly n (bind₁ F A) = bind₁ (fun i => S.lift_mv_poly n (F i)) (S.lift_mv_poly n A) := by
  simpa only [lift_mv_poly, map_bind₁] using trunc_commutes_with_bind1 _ _
theorem approx_commutes_with_aeval (y : τ → Q) (A : MvPolynomial τ S.algebraic_closure_type) : ∀ᶠ n in germ_filter, germ_rep (aeval y A) n = eval (to_int_finsupp n y) (S.lift_mv_poly n A) := by
  rw [aeval_def, ← eval_map]; exact germ_trunc_commutes_with_eval y _
theorem aeval_vanishing_from_eval {y : τ → Q} : aeval y A = 0 ↔ ∀ᶠ n in germ_filter, eval (to_int_finsupp n y) (S.lift_mv_poly n A) = 0 := by
  rw [aeval_def, ← eval_map]; exact eval_zero_iff_homogeneous
theorem eval_coe_eq_aeval_coe (y : τ → S.algebraic_closure_type) (A : MvPolynomial τ S.algebraic_closure_type) : ((eval y A : S.algebraic_closure_type) : Q) = aeval (fun i => (y i : Q)) A :=
  eval₂_comp (algebraMap S.algebraic_closure_type Q) y A
theorem alg_indep_elim [Finite τ] {Z : Finset (MvPolynomial τ S.algebraic_closure_type)} (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y A = 0) :
    ∀ᶠ n in germ_filter, ∀ y, (∀ G ∈ Z, eval y (S.lift_mv_poly n G) = 0) → eval y (S.lift_mv_poly n A) = 0 := germ_finite_forall_swap fun y => by
  by_cases e : ∀ G ∈ Z, aeval y G = 0
  · exact (S.aeval_vanishing_from_eval.1 (transfer (Z := Z) h y e)).mono fun _ a _ => a
  · push Not at e
    obtain ⟨G, a, b⟩ := e
    exact (germ_filter_complement (mt S.aeval_vanishing_from_eval.2 b)).mono fun _ c q => (c (q G a)).elim
theorem lift_bounded_degree_polynomial_sequence [Finite τ] (P : ℕ → MvPolynomial τ dual_algebraic_closure_Q) {b c : ℕ} {E : ℕ → number_field_data} (h : S.Ext c E)
    (hP : ∀ᶠ n in germ_filter, (P n).totalDegree ≤ b ∧ ∀ α, (P n).coeff α ∈ (E n).F) : ∃ A, ∀ᶠ n in germ_filter, S.lift_mv_poly n A = P n := by
  obtain ⟨A, e⟩ := germ_bounded_degree_lift P (hP.mono fun _ a => a.1)
  obtain ⟨A, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap S.algebraic_closure_type Q) (x := A)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact ⟨⟨_, S.int_valuation h (by filter_upwards [e, hP, eval_germ_poly_coeff_eventually (τ := τ) (K := dual_algebraic_closure_Q)] with n x y z using
        (by have w : (swap_sum_components n A).coeff α ∈ (E n).F := x ▸ y.2 α; rw [z] at w; exact w))⟩, rfl⟩
  exact ⟨A, e⟩
theorem lift_mapped_bounded_degree_polynomial_sequence [Finite τ] (P : ∀ n, MvPolynomial τ (S.d n).K) {b : ℕ} (hP : ∀ᶠ n in germ_filter, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in germ_filter, S.lift_mv_poly n A = map (S.d n).σ (P n) := by
  obtain ⟨c, E, h, -⟩ := S.fin ∅
  exact S.lift_bounded_degree_polynomial_sequence _ h ((h.and hP).mono fun n a => ⟨(Finset.sup_mono (support_map_subset _ _)).trans a.2,
    fun α => by rw [coeff_map]; exact a.1.1 _⟩)
theorem homogeneous_of_approx_homogeneous {e : ℕ} (h : ∀ᶠ n in germ_filter, (S.lift_mv_poly n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (eventually_homogeneous_implies_homogeneous h).of_map (algebraMap S.algebraic_closure_type Q).injective
theorem lift_ideal_generator_with_degree {N e : ℕ} {e' : ℕ → ℕ} (e0 : 0 < e) (he : ∀ᶠ n in germ_filter, e' n = e) (F : ∀ n, homogeneous_injective_system (S.d n).K N (e' n)) :
    ∃ f : E291425.homogeneous_injective_system S.algebraic_closure_type N, f.d = e ∧ ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (f.F i) = map (S.d n).σ ((F n).F i) := by
  choose G h using fun i => S.lift_mapped_bounded_degree_polynomial_sequence (fun n => (F n).F i) (he.mono fun n a => ((F n).hom i).totalDegree_le.trans_eq a)
  refine ⟨⟨G, e, e0, fun i => S.homogeneous_of_approx_homogeneous (((h i).and he).mono fun n a => by rw [a.1, ← a.2]; exact ((F n).hom i).map _),
    fun y z => by_contra fun residual_vector => ?_⟩, rfl, eventually_all.2 h⟩
  obtain ⟨n, a, b, c⟩ := ((vector_x_one_ne_zero (y := fun i => (y i : Q)) fun q => residual_vector (_root_.funext fun i => Subtype.ext (congrFun q i))).and
    ((eventually_all.2 h).and (eventually_all.2 fun i => S.aeval_vanishing_from_eval.1
      ((S.eval_coe_eq_aeval_coe y (G i)).symm.trans (congrArg _ (z i)))))).exists
  exact ((F n).map (S.d n).σ).eval_map_nonzero a (_root_.funext fun i => (congrArg _ (b i)).symm.trans (c i))
theorem converges_to_delta.pow {S : ultrafilter_limit_homomorphism δ} {f : E291425.homogeneous_injective_system S.algebraic_closure_type 2} (h : S.converges_to_delta f) (l : ℕ) : ∀ᶠ n in germ_filter, ∀ y,
    (fun i => eval y (S.lift_mv_poly n ((f.pow l).F i))) = ((S.d n).f.up (S.d n).σ)^[l] y := by
  induction l with
  | zero => exact (eventually_all.2 fun i : Fin 3 => S.approx_preserves_variable i).mono fun n a y =>
      _root_.funext fun i => (congrArg _ (a i)).trans (eval_X i)
  | succ l ih =>
    filter_upwards [ih, h.2, eventually_all.2 fun i => S.approx_preserves_bind (f.pow l).F (f.F i)] with n a b c y
    rw [Function.iterate_succ_apply', ← a]
    exact _root_.funext fun i => (congrArg _ (c i)).trans ((eval_bind_one_eq_ev_compose _ _ _).trans (by rw [b, eval_map]; rfl))
theorem converges_to_delta.pull {S : ultrafilter_limit_homomorphism δ} {f : E291425.homogeneous_injective_system S.algebraic_closure_type 2} (h : S.converges_to_delta f) (l : ℕ) (A : hermitian_complex_structure S.algebraic_closure_type 2) : ∀ᶠ n in germ_filter, ∀ y,
    eval y (S.lift_mv_poly n ((f.pow l).pull A)) = eval (((S.d n).f.up (S.d n).σ)^[l] y) (S.lift_mv_poly n A) := by
  filter_upwards [h.pow l, S.approx_preserves_bind (f.pow l).F A] with n a b y
  rw [← a]
  exact (congrArg _ b).trans (eval_bind_one_eq_ev_compose _ _ _)
end ultrafilter_limit_homomorphism

end
end height_chain_conjectures.approximation_germ_main
