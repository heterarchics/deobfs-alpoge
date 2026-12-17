import Proofs.good_elements_subfield
import Proofs.integral_element_valuation_3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open height_chain_conjectures MvPolynomial Module IntermediateField Filter reduction_valuation_roth E291425 ENNReal
noncomputable section
variable {ν : ℕ}

def main_existence_theorem_homogeneous_approximation_4 {L : Type} [Field L] (z : Fin (ν + 1) ⊕ Fin (ν + 1) → finsupp_zmod_p L ν) : Fin (ν + 1) → L := fun a =>
  (Matrix.updateRow (Matrix.of (z ∘ Sum.inl)) a (z (.inr 0))).det * (Matrix.updateRow (Matrix.of (z ∘ Sum.inr)) 0 (z (.inl a))).det
theorem determinant_bound_by_T {L : Type} [Field L] (O : ValuationSubring L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (h : M.det ≠ 0)
    (A : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) : O.valuation A.det ≤ O.valuation M.det * ∏ i, value_group_of_family O (M⁻¹.mulVec (A i)) := by
  rw [← Matrix.det_transpose, ← Matrix.mul_nonsing_inv_cancel_left M A.transpose h.isUnit, Matrix.det_mul, map_mul]
  exact mul_le_mul_right (valuation_det_le_product_of_valuations O _ (fun i => value_group_of_family O (M⁻¹.mulVec (A i))) fun a i =>
    ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (M⁻¹.mulVec (A i)) a) _
theorem row_update_valuation_product {L : Type} [Field L] (O : ValuationSubring L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)
    (A : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (a : Fin (ν + 1)) (y : finsupp_zmod_p L ν) :
    ∏ i, value_group_of_family O (M⁻¹.mulVec (Matrix.updateRow A a y i)) =
      value_group_of_family O (M⁻¹.mulVec y) * ∏ i ∈ Finset.univ.erase a, value_group_of_family O (M⁻¹.mulVec (A i)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Matrix.updateRow_self]
  exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)])
theorem bilinear_form_valuation_bound_valuation_and_integral_element_tools {L : Type} [Field L] (O : ValuationSubring L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (h : M.det ≠ 0)
    (z : Fin (ν + 1) ⊕ Fin (ν + 1) → finsupp_zmod_p L ν) : value_group_of_family O (main_existence_theorem_homogeneous_approximation_4 z) ≤ O.valuation M.det ^ 2 * ∏ t, value_group_of_family O (M⁻¹.mulVec (z t)) := by
  refine Finset.sup_le fun a _ => ?_
  have e1 := determinant_bound_by_T O M h (Matrix.updateRow (Matrix.of (z ∘ Sum.inl)) a (z (.inr 0)))
  have e2 := determinant_bound_by_T O M h (Matrix.updateRow (Matrix.of (z ∘ Sum.inr)) 0 (z (.inl a)))
  rw [row_update_valuation_product] at e1 e2
  have E : ∏ t, value_group_of_family O (M⁻¹.mulVec (z t)) =
      (value_group_of_family O (M⁻¹.mulVec (z (.inl a))) * ∏ i ∈ Finset.univ.erase a, value_group_of_family O (M⁻¹.mulVec (Matrix.of (z ∘ Sum.inl) i))) *
        (value_group_of_family O (M⁻¹.mulVec (z (.inr 0))) * ∏ i ∈ Finset.univ.erase 0, value_group_of_family O (M⁻¹.mulVec (Matrix.of (z ∘ Sum.inr) i))) := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm (Finset.mul_prod_erase _ _ (Finset.mem_univ 0)).symm
  rw [E, pow_two]
  exact (map_mul _ _ _).trans_le ((mul_le_mul' e1 e2).trans_eq (by ac_rfl))
theorem det_of_subfield_matrix {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (E : Subfield L) (A : Matrix ι ι L) (h : ∀ i j, A i j ∈ E) :
    A.det ∈ E := by
  have e : A = E.subtype.mapMatrix (Matrix.of fun i j => (⟨A i j, h i j⟩ : E)) := Matrix.ext fun i j => rfl
  rw [e, ← RingHom.map_det]
  exact Subtype.prop _
def transition_matrix_def_valuation_and_integral_element_tools {L : Type} [Field L] (p : Fin (ν + 1) → finsupp_zmod_p L ν) (q : Fin ν → finsupp_zmod_p L ν) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a b => (Matrix.updateRow (Matrix.of p) a (Pi.single b 1)).det *
    (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → finsupp_zmod_p L ν)).det
theorem transition_matrix_factorization {L : Type} [Field L] (p : Fin (ν + 1) → finsupp_zmod_p L ν) (q : Fin ν → finsupp_zmod_p L ν) :
    transition_matrix_def_valuation_and_integral_element_tools p q = Matrix.diagonal (fun a => (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → finsupp_zmod_p L ν)).det) *
      (Matrix.adjugate (Matrix.of p)).transpose := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.adjugate_apply, transition_matrix_def_valuation_and_integral_element_tools, Matrix.of_apply, mul_comm]
theorem update_row_cons_head {L : Type} [Field L] (q : Fin ν → finsupp_zmod_p L ν) (x y : finsupp_zmod_p L ν) :
    Matrix.updateRow (Matrix.of (Fin.cons y q : Fin (ν + 1) → finsupp_zmod_p L ν)) 0 x = Matrix.of (Fin.cons x q : Fin (ν + 1) → finsupp_zmod_p L ν) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Matrix.updateRow_self]; rfl
  · rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]; rfl
theorem transition_matrix_mul_vec {L : Type} [Field L] (p : Fin (ν + 1) → finsupp_zmod_p L ν) (q : Fin ν → finsupp_zmod_p L ν) (y : finsupp_zmod_p L ν) :
    main_existence_theorem_homogeneous_approximation_4 (Sum.elim p (Fin.cons y q)) = (transition_matrix_def_valuation_and_integral_element_tools p q).mulVec y := by
  funext a
  rw [transition_matrix_factorization, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.adjugate_transpose, ← Matrix.cramer_eq_adjugate_mulVec,
    Matrix.cramer_transpose_apply, main_existence_theorem_homogeneous_approximation_4]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, update_row_cons_head]
  exact mul_comm _ _
theorem transition_matrix_det_formula {L : Type} [Field L] (p : Fin (ν + 1) → finsupp_zmod_p L ν) (q : Fin ν → finsupp_zmod_p L ν) :
    (transition_matrix_def_valuation_and_integral_element_tools p q).det = (∏ a, (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → finsupp_zmod_p L ν)).det) * (Matrix.of p).det ^ ν := by
  rw [transition_matrix_factorization, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, Nat.add_sub_cancel]
theorem transition_matrix_entries_in_subfield {L : Type} [Field L] (E : Subfield L) (p : Fin (ν + 1) → finsupp_zmod_p L ν) (q : Fin ν → finsupp_zmod_p L ν)
    (hp : ∀ a b, p a b ∈ E) (hq : ∀ i b, q i b ∈ E) (a b) : transition_matrix_def_valuation_and_integral_element_tools p q a b ∈ E := by
  refine mul_mem (det_of_subfield_matrix E _ fun i j => ?_) (det_of_subfield_matrix E _ fun i j => ?_)
  · rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · exact hp i j
  · refine Fin.cases ?_ (fun i => ?_) i
    exacts [hp a j, hq i j]
theorem det_nonzero_from_valuation_conditions {L : Type} [Field L] (E : Fin (ν + 1) → Subfield L) (z : Fin (ν + 1) → finsupp_zmod_p L ν)
    (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i) (h : ∀ i, no_vanishing_over_subfield (E i) (z i)) : (Matrix.of z).det ≠ 0 := by
  have := eval_matrix_determinant_nonzero X (linearIndependent_X _ L) (isHomogeneous_X L) E z
    (fun i a α => by rw [coeff_X']; split_ifs; exacts [one_mem _, zero_mem _]) hz h
  simp only [eval_X] at this
  rwa [← Matrix.det_transpose]
theorem downward_subfield {L : Type} [Field L] {E E' : Subfield L} (h : E ≤ E') {z : finsupp_zmod_p L ν} (hz : no_vanishing_over_subfield E' z) : no_vanishing_over_subfield E z :=
  fun G m a b => hz G m a fun α => h (b α)
namespace matrix_step_function_data_structure
variable {s : ℕ} {η : ℝ} (d : matrix_step_function_data_structure ν s η)
def cost_structure (z : finsupp_zmod_p d.σ.Q ν) : Prop :=
  z 0 = 1 ∧ (∀ a, d.tofield_structure_def.closure_under_ops_analytic_closure_operations (z a)) ∧ d.σ.norm_tuple z ≤ 1 ∧ d.σ.norm_tuple (fun a => eval z (d.Φ a)) ≤ 1
def good_basis_data (E : Subfield d.σ.Q) : Prop := (E : Set d.σ.Q).Countable ∧ ∀ a ∈ E, d.tofield_structure_def.closure_under_ops_analytic_closure_operations a
theorem closure_of_countable_integral_set_admissible {S : Set d.σ.Q} (h : S.Countable) (h' : ∀ a ∈ S, d.tofield_structure_def.closure_under_ops_analytic_closure_operations a) : d.good_basis_data (Subfield.closure S) := by
  obtain ⟨E, hE⟩ := d.tofield_structure_def.good_elements_form_subfield
  exact ⟨Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max S).trans (max_le h.le_aleph0 le_rfl)),
    fun a ha => (hE a).1 (Subfield.closure_le.2 (fun b hb => (hE b).2 (h' b hb)) ha)⟩
theorem ext1 {E : Subfield d.σ.Q} (h : d.good_basis_data E) (u : Matrix (Fin (ν + 1)) (Fin (ν + 1)) d.σ.Q) (hu : ∀ a b, u a b ∈ E)
    (u0 : u.det ≠ 0) :
    ∃ z E', d.good_basis_data E' ∧ E ≤ E' ∧ (∀ a, z a ∈ E') ∧ (d.cost_structure z ∧ no_vanishing_over_subfield E z) ∧ ENNReal.ofReal η ≤ d.σ.norm_tuple (u.mulVec z) := by
  obtain ⟨z, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := d.pick E h.1 h.2 u hu u0
  exact ⟨z, _, d.closure_of_countable_integral_set_admissible (h.1.union (Set.countable_range z)) (fun a ha => ha.elim (h.2 a) fun ⟨i, e⟩ => e ▸ a2 i),
    fun a ha => Subfield.subset_closure (.inl ha), fun a => Subfield.subset_closure (.inr ⟨a, rfl⟩), ⟨⟨a1, a2, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩, a3⟩, iterate_ack_four_le_ack_six⟩
theorem lift_homogeneous_polynomial_sequence {E : Subfield d.σ.Q} (h : d.good_basis_data E) : ∃ (w : ℕ → finsupp_zmod_p d.σ.Q ν) (F : ℕ → Subfield d.σ.Q), F 0 = E ∧ Monotone F ∧
    (∀ n, d.good_basis_data (F n)) ∧ (∀ n a, w n a ∈ F (n + 1)) ∧ ∀ n, d.cost_structure (w n) ∧ no_vanishing_over_subfield (F n) (w n) := by
  choose w E' g l m s _ using fun E : {E // d.good_basis_data E} => d.ext1 E.2 1 (fun a b => by
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by simp)
  let F : ℕ → {E // d.good_basis_data E} := Nat.rec ⟨E, h⟩ fun _ E => ⟨E' E, g E⟩
  exact ⟨fun n => w (F n), fun n => (F n).1, rfl, monotone_nat_of_le_succ fun n => l (F n), fun n => (F n).2,
    fun n a => m (F n) a, fun n => s (F n)⟩
theorem exists_finite_extension_with_bounded_transcendence {E : Subfield d.σ.Q} (h : d.good_basis_data E) : ∃ (z : Fin (ν + 1) ⊕ Fin (ν + 1) → finsupp_zmod_p d.σ.Q ν) (E' : Subfield d.σ.Q),
    d.good_basis_data E' ∧ E ≤ E' ∧ (∀ t a, z t a ∈ E') ∧ (∀ t, d.cost_structure (z t) ∧ no_vanishing_over_subfield E (z t)) ∧ ENNReal.ofReal η ≤ d.σ.norm_tuple (main_existence_theorem_homogeneous_approximation_4 z) := by
  obtain ⟨w, F, ackermann_13, mono, g, m, s⟩ := d.lift_homogeneous_polynomial_sequence h
  let p : Fin (ν + 1) → finsupp_zmod_p d.σ.Q ν := fun a => w a
  let q : Fin ν → finsupp_zmod_p d.σ.Q ν := fun i => w (ν + 1 + i)
  have mem : ∀ n k a, n < k → w n a ∈ F k := fun n k a hk => mono (Nat.succ_le_of_lt hk) (m n a)
  have gen : ∀ n, no_vanishing_over_subfield E (w n) := fun n => downward_subfield (ackermann_13 ▸ mono n.zero_le) (s n).2
  have dp : (Matrix.of p).det ≠ 0 := det_nonzero_from_valuation_conditions (fun i => F i) p (fun i j hj a => mem _ _ a hj) fun i => (s i).2
  have dq : ∀ a, (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → finsupp_zmod_p d.σ.Q ν)).det ≠ 0 := fun a =>
    det_nonzero_from_valuation_conditions (Fin.cons E fun i : Fin ν => F (ν + 1 + i) : Fin (ν + 1) → Subfield d.σ.Q) _ (fun i j hj b => by
      induction i using Fin.cases with
      | zero => exact absurd hj (Fin.not_lt_zero j)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact mem _ _ b (by have := a.isLt; omega)
        | succ j =>
          simp only [Fin.cons_succ]
          exact mem _ _ b (by have : (j : ℕ) < i := Fin.succ_lt_succ_iff.1 hj; omega))
      fun i => by
        induction i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using gen a
        | succ i => simpa only [Fin.cons_succ] using (s _).2
  have top : ∀ n, n < 2 * ν + 1 → ∀ a, w n a ∈ F (2 * ν + 1) := fun n hn a => mem _ _ a hn
  obtain ⟨poly_f, E'', g', l', m', s', q'⟩ := d.ext1 (g (2 * ν + 1)) (transition_matrix_def_valuation_and_integral_element_tools p q)
    (transition_matrix_entries_in_subfield _ p q (fun a b => top _ (by have := a.isLt; omega) b) (fun i b => top _ (by have := i.isLt; omega) b))
    (by rw [transition_matrix_det_formula]; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => dq a) (pow_ne_zero _ dp))
  have arithmetical_definability : E ≤ E'' := (ackermann_13 ▸ mono (Nat.zero_le (2 * ν + 1))).trans l'
  refine ⟨Sum.elim p (Fin.cons poly_f q), E'', g', arithmetical_definability, ?_, ?_, q'.trans_eq (congrArg _ (transition_matrix_mul_vec p q poly_f).symm)⟩
  · rintro (a | i) b
    · exact l' (top _ (by have := a.isLt; omega) b)
    · induction i using Fin.cases with
      | zero => simpa only [Sum.elim_inr, Fin.cons_zero] using m' b
      | succ i => simpa only [Sum.elim_inr, Fin.cons_succ] using l' (top _ (by have := i.isLt; omega) b)
  · rintro (a | i)
    · exact ⟨(s _).1, gen _⟩
    · induction i using Fin.cases with
      | zero => simpa only [Sum.elim_inr, Fin.cons_zero] using
          (⟨s'.1, downward_subfield ((ackermann_13 ▸ mono (Nat.zero_le (2 * ν + 1)))) s'.2⟩ : d.cost_structure poly_f ∧ no_vanishing_over_subfield E poly_f)
      | succ i => simpa only [Sum.elim_inr, Fin.cons_succ] using (⟨(s _).1, gen _⟩ : d.cost_structure (q i) ∧ no_vanishing_over_subfield E (q i))
theorem fin_curry_equiv (E₀ : Subfield d.σ.Q) (h : (E₀ : Set d.σ.Q).Countable) (h' : ∀ a ∈ E₀, d.tofield_structure_def.closure_under_ops_analytic_closure_operations a) :
    ∃ (z : ℕ → Fin (ν + 1) ⊕ Fin (ν + 1) → finsupp_zmod_p d.σ.Q ν) (E : ℕ → Subfield d.σ.Q), (∀ i, E₀ ≤ E i) ∧
      (∀ i j, j < i → ∀ t a, z j t a ∈ E i) ∧
      ∀ i, (∀ t, d.cost_structure (z i t) ∧ no_vanishing_over_subfield (E i) (z i t)) ∧ ENNReal.ofReal η ≤ d.σ.norm_tuple (main_existence_theorem_homogeneous_approximation_4 (z i)) := by
  choose z E' g l m s q using fun E : {E // d.good_basis_data E} => d.exists_finite_extension_with_bounded_transcendence E.2
  let E : ℕ → {E // d.good_basis_data E} := Nat.rec ⟨E₀, h, h'⟩ fun _ E => ⟨E' E, g E⟩
  have mono : Monotone fun i => (E i).1 := monotone_nat_of_le_succ fun i => l (E i)
  exact ⟨fun i => z (E i), fun i => (E i).1, fun i => mono i.zero_le, fun i j hj t a => mono (Nat.succ_le_of_lt hj) (m (E j) t a),
    fun i => ⟨s _, q _⟩⟩
theorem algebraic_independence_from_transcendence_witness {L S : Type} [Field L] [CommRing S] [Algebra S L] (inj : Function.Injective (algebraMap S L)) {E : Subfield L}
    (hS : ∀ a, algebraMap S L a ∈ E) {z : finsupp_zmod_p L ν} (h0 : z 0 = 1) (h : no_vanishing_over_subfield E z) : AlgebraicIndependent S (z ∘ Fin.succ) := by
  refine algebraicIndependent_iff.2 fun b hb => ?_
  have h1 : ∀ (M : Type) [CommRing M] [Algebra S M] (y : Fin (ν + 1) → M), y 0 = 1 → aeval y (∑ i ∈ Finset.range
      (b.totalDegree + 1), X 0 ^ (b.totalDegree - i) * rename Fin.succ (homogeneousComponent i b)) =
        aeval (y ∘ Fin.succ) b := fun M _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent b]
    simp only [map_sum, map_mul, map_pow, aeval_X, hy, one_pow, one_mul, aeval_rename]
  have h2 := h (MvPolynomial.map (algebraMap S L) _) b.totalDegree (IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := S) (0 : Fin (ν + 1)) (b.totalDegree - i)).mul
      ((homogeneousComponent_isHomogeneous i b).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at this) _) (fun α => by rw [coeff_map]; exact hS _)
    ((eval_map _ _ _).trans ((h1 L z h0).trans hb))
  have := h1 (MvPolynomial (Fin ν) S) (Fin.cons 1 X) rfl
  rw [(map_eq_zero_iff _ (map_injective _ inj)).1 h2, map_zero] at this
  exact (aeval_X_left_apply b).symm.trans this.symm
theorem indep_pair_indep {L : Type} [Field L] (κ : Subfield L) (z : ℕ → finsupp_zmod_p L ν) (E : ℕ → Subfield L) (h0 : ∀ i, κ ≤ E i ∧ z i 0 = 1)
    (h1 : ∀ i j, j < i → ∀ a, z j a ∈ E i) (h : ∀ i, no_vanishing_over_subfield (E i) (z i)) (n : ℕ) :
    AlgebraicIndependent κ fun p : Fin n × Fin ν => z p.1 p.2.succ := by
  induction n with
  | zero => exact algebraicIndependent_empty_type
  | succ n ih =>
    have le : Algebra.adjoin κ (Set.range fun p : Fin n × Fin ν => z p.1 p.2.succ) ≤
        ((E n).toIntermediateField fun c : κ => (h0 n).1 c.2).toSubalgebra :=
      Algebra.adjoin_le (Set.range_subset_iff.2 fun p => h1 n _ p.1.2 _)
    have := (ih.sumElim (algebraic_independence_from_transcendence_witness Subtype.val_injective (fun a => le a.2) (h0 n).2 (h n))).comp
      (fun p : Fin (n + 1) × Fin ν => Fin.lastCases (motive := fun _ => Fin ν ⊕ Fin n × Fin ν) (.inl p.2) (fun i => .inr (i, p.2)) p.1)
      (by
        rintro ⟨i, a⟩ ⟨j, b⟩ e
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp_all)
    convert this using 1
    funext ⟨i, a⟩
    cases i using Fin.lastCases <;> simp
theorem null (hs : 0 < s) : ∃ (b₀ : ℕ) (A : Fin (ν + 1) → Fin (ν + 1) → embedding_data_multivariate_system_framework d.σ.Q ν) (e : ∀ O : ValuationSubring d.σ.Q, O.ValueGroup) (c : ℝ≥0∞),
    (∀ j, X j ^ b₀ = ∑ i, A j i * d.Φ i) ∧ c ≠ ⊤ ∧ bounded_value_group_property d.σ e c ∧
      ∀ O, 1 ≤ e O ∧ (∀ a, ValuationDivisibilityCondition O (d.Φ a) (e O)) ∧ ∀ a b, ValuationDivisibilityCondition O (A a b) (e O) := by
  classical
  obtain ⟨E, hE⟩ := d.tofield_structure_def.good_elements_form_subfield
  obtain ⟨M, q, -, hq⟩ := nullstellensatz_homogeneous d.Φ s d.hom d.lie_module_property
  obtain ⟨π, hπ⟩ := (Algebra.linearMap E d.σ.Q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  replace hπ : ∀ c : E, π c = c := LinearMap.congr_fun hπ
  obtain ⟨A, hA⟩ : ∃ A : Fin (ν + 1) → Fin (ν + 1) → embedding_data_multivariate_system_framework d.σ.Q ν, ∀ a b α, (A a b).coeff α = π ((q a b).coeff α) :=
    ⟨fun a b => ∑ α ∈ (q a b).support, monomial α (π ((q a b).coeff α) : d.σ.Q), fun a b α => by
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      exacts [rfl, by simp [notMem_support_iff.1 h]]⟩
  let P : Option (Fin (ν + 1) ⊕ Fin (ν + 1) × Fin (ν + 1)) → embedding_data_multivariate_system_framework d.σ.Q ν := fun o => o.elim 1 (Sum.elim d.Φ fun p => A p.1 p.2)
  let t : (Σ o, (P o).support) → d.σ.Q := fun x => (P x.1).coeff x.2
  have log2_color_count : ∀ O o, ValuationDivisibilityCondition O (P o) (value_group_of_family O t) := fun O o α => (em _).elim (fun h => ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O t ⟨o, α, h⟩) fun h => by
    rw [notMem_support_iff.1 h, map_zero]; exact zero_le
  refine ⟨M + s, A, fun O => value_group_of_family O t, _, fun j => MvPolynomial.ext _ _ fun α => ?_, d.tofield_structure_def.nonzero_family_not_top t ?_,
    ⟨_, inferInstance, t, fun e => ?_, fun _ => rfl, le_rfl⟩, fun O => ⟨by simpa [P] using log2_color_count O none 0,
      fun a => log2_color_count O (some (.inl a)), fun a b => log2_color_count O (some (.inr (a, b)))⟩⟩
  · have m : (X j ^ (M + s) : embedding_data_multivariate_system_framework d.σ.Q ν).coeff α ∈ E := by rw [coeff_X_pow]; split_ifs; exacts [one_mem _, zero_mem _]
    refine (congrArg Subtype.val (hπ ⟨_, m⟩)).symm.trans ?_
    simp only [← hq j, coeff_sum, coeff_mul, map_sum, AddSubmonoidClass.coe_finset_sum, hA]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl   fun x _ => ?_
    rw [mul_comm, mul_comm (π _ : d.σ.Q)]
    exact congrArg Subtype.val (π.map_smul ⟨_, (hE _).2 (d.coef   i x.2)⟩ _)
  · rintro ⟨_ | a | p, α, h⟩
    exacts [(hE _).1 (show (1 : embedding_data_multivariate_system_framework d.σ.Q ν).coeff α ∈ E by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]),
      d.coef a α, (hE _).1 (show (A p.1 p.2).coeff α ∈ E from hA _ _ _ ▸ (π _).2)]
  · simpa [t, P] using congrFun e ⟨none, 0, by simp [P]⟩
end matrix_step_function_data_structure
theorem coeff_in_subfield_from_pseudo_remainder {L : Type} [Field L] {E : Subfield L} {Φ : Fin (ν + 1) → embedding_data_multivariate_system_framework L ν} (h : ∀ a α, (Φ a).coeff α ∈ E) {a b : ℕ}
    {g : embedding_data_multivariate_system_framework L ν} (hg : factorization_through_basis Φ a b g) (α) : g.coeff α ∈ E := by
  choose Ψ hΨ using fun a => (mem_range_map_iff_coeffs_subset (f := E.subtype) (x := Φ a)).2 fun c e =>
    (mem_coeffs_iff.1 e).elim fun α e => ⟨⟨_, h a α⟩, e.2.symm⟩
  obtain ⟨p, q, rfl⟩ := hg
  rw [show (∏ i, Φ (p i)) * ∏ i, X (q i) = MvPolynomial.map E.subtype ((∏ i, Ψ (p i)) * ∏ i, X (q i)) by simp [hΨ], coeff_map]
  exact Subtype.prop _
theorem evaluation_matrix_determinant_nonzero {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] {n m : ℕ} (ε : ι ≃ Fin n)
    (g : Basis ι L (homogeneousSubmodule (Fin (ν + 1)) L m)) (E : ℕ → Subfield L) (z : ℕ → finsupp_zmod_p L ν)
    (hc : ∀ i a α, (g a : embedding_data_multivariate_system_framework L ν).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i) (h : ∀ i, no_vanishing_over_subfield (E i) (z i)) :
    (Matrix.of fun α i => eval (z (ε i)) (g α : embedding_data_multivariate_system_framework L ν)).det ≠ 0 := by
  have l : LinearIndependent L fun a => (g a : embedding_data_multivariate_system_framework L ν) := g.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have := eval_matrix_determinant_nonzero _ (l.comp _ ε.symm.injective) (fun i => (g _).2) (fun i => E i) (fun i => z i) (fun i a => hc i _)
    (fun i j => hz i j) fun i => h i
  rw [← Matrix.det_submatrix_equiv_self ε] at this
  simpa [Matrix.submatrix] using this

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
