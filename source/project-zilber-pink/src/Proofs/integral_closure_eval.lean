import Proofs.iterated_derivative_taylor
import Proofs.derivation_transcendence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
open Matrix MvPolynomial Function
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (aeval_eigenvalue_map)
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {s : ℕ}

section
variable (L : Set K)
def PerfectoidData : Subalgebra ℚ K := (aeval (Subtype.val : L → K)).range
def to_mvpolynomial (a : K) : MvPolynomial L ℚ := invFun (aeval (R := ℚ) (Subtype.val : L → K)) a
variable {L}
def ev (y : L → F) (a : K) : F := aeval y (to_mvpolynomial L a)
def triplet_structure (y : L → F) : Prop := ∀ P : MvPolynomial L ℚ, aeval (Subtype.val : L → K) P = 0 → aeval y P = 0
variable {y : L → F} {a b : K}
lemma to_mvpolynomial_eval (h : a ∈ PerfectoidData L) : aeval Subtype.val (to_mvpolynomial L a) = a := invFun_eq h
lemma mem_integral_closure (h : a ∈ L) : a ∈ PerfectoidData L := ⟨X ⟨a, h⟩, aeval_X _ _⟩
lemma triplet_structure.to_mvpolynomial (h : triplet_structure y) (P : MvPolynomial L ℚ) : ev y (aeval Subtype.val P) = aeval y P :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ (by rw [map_sub, to_mvpolynomial_eval (a := aeval Subtype.val P) ⟨P, rfl⟩, sub_self])))
lemma triplet_structure.val (h : triplet_structure y) (a : L) : ev y a.1 = y a := by simpa using h.to_mvpolynomial (X a)
lemma triplet_structure.comp (h : triplet_structure y) {σ : Type} {x : σ → K} (m : ∀ i, x i ∈ PerfectoidData L) (G : MvPolynomial σ ℚ) :
    ev y (aeval x G) = aeval (fun i => ev y (x i)) G := by
  have := aeval_eigenvalue_map (aeval (R := ℚ) (Subtype.val : L → K)) (fun i => geometric_nullstellensatz_condition.to_mvpolynomial L (x i)) G
  simp only [to_mvpolynomial_eval (m _)] at this
  rw [show aeval x G = _ from this, h.to_mvpolynomial]
  exact (aeval_eigenvalue_map (aeval y) _ G).symm
lemma triplet_structure.mul (h : triplet_structure y) (ha : a ∈ PerfectoidData L) (hb : b ∈ PerfectoidData L) : ev y (a * b) = ev y a * ev y b := by
  have := h.to_mvpolynomial (geometric_nullstellensatz_condition.to_mvpolynomial L a * geometric_nullstellensatz_condition.to_mvpolynomial L b)
  rwa [map_mul, map_mul, to_mvpolynomial_eval ha, to_mvpolynomial_eval hb] at this
lemma triplet_structure.dot_product (h : triplet_structure y) {σ : Type} [Fintype σ] {x x' : σ → K} (m : ∀ i, x i ∈ PerfectoidData L) (m' : ∀ i, x' i ∈ PerfectoidData L) :
    ev y (∑ i, x i * x' i) = ∑ i, ev y (x i) * ev y (x' i) := by
  have := h.to_mvpolynomial (∑ i, geometric_nullstellensatz_condition.to_mvpolynomial L (x i) * geometric_nullstellensatz_condition.to_mvpolynomial L (x' i))
  simp only [map_sum, map_mul, to_mvpolynomial_eval (m _), to_mvpolynomial_eval (m' _)] at this
  exact this
lemma triplet_structure.det (h : triplet_structure y) {M : Matrix (Fin s) (Fin s) K} (m : ∀ i j, M i j ∈ PerfectoidData L) :
    ev y M.det = (of fun i j => ev y (M i j)).det := by
  have := h.comp (x := fun p : Fin s × Fin s => M p.1 p.2) (fun p => m _ _) (mvPolynomialX _ _ ℚ).det
  rw [AlgHom.map_det, AlgHom.map_det, mvPolynomialX_mapMatrix_aeval] at this
  exact this.trans (congrArg Matrix.det (mvPolynomialX_mapMatrix_aeval ℚ (of fun i j => ev y (M i j))))
end

structure NonnegMulHom (R : Subalgebra ℚ K) (v : K → ℝ) : Prop where
  nn : ∀ a, 0 ≤ v a
  zero : v 0 = 0
  one : v 1 = 1
  neg : v (-1) = 1
  mul : ∀ a ∈ R, ∀ b ∈ R, v (a * b) = v a * v b
lemma triplet_structure.smul_linear_map {L : Set K} {y : L → F} (h : triplet_structure y) (u : AbsoluteValue F ℝ) : NonnegMulHom (PerfectoidData L) fun a => u (ev y a) :=
  ⟨fun _ => u.nonneg _, by simpa using h.to_mvpolynomial 0, by simpa using congrArg u (h.to_mvpolynomial 1), by simpa using congrArg u (h.to_mvpolynomial (-1)),
    fun a ha b hb => by rw [h.mul ha hb, map_mul]⟩
variable {R : Subalgebra ℚ K} {v : K → ℝ}
lemma NonnegMulHom.height_prod_le (V : NonnegMulHom R v) {ι : Type} (t : Finset ι) {x : ι → K} (m : ∀ i, x i ∈ R) : v (∏ i ∈ t, x i) = ∏ i ∈ t, v (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using V.one
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, V.mul _ (m i) _ (prod_mem fun i _ => m i), ih]
lemma NonnegMulHom.pow (V : NonnegMulHom R v) {a : K} (m : a ∈ R) (n : ℕ) : v (a ^ n) = v a ^ n := by
  simpa using V.height_prod_le (Finset.range n) fun _ => m
lemma NonnegMulHom.action_preserves_membership (V : NonnegMulHom R v) {a : K} (m : a ∈ R) (m' : a⁻¹ ∈ R) : v a⁻¹ = (v a)⁻¹ := by
  by_cases h : a = 0
  · simp [h, V.zero]
  exact eq_inv_of_mul_eq_one_right (by rw [← V.mul _ m _ m', mul_inv_cancel₀ h, V.one])

variable (δ : Fin s → Derivation ℚ K K)
def det_delta_matrix (x : Fin s → K) : K := (of fun a b => δ a (x b)).det
def prime_span_is_prime (x : Fin s → K) (b : Fin s) (q : K) : K := det_delta_matrix δ (update x b q) / det_delta_matrix δ x
def nat_poly_bound_growth_bound_predicates (x : Fin s → K) : List (Fin s) → K → K
  | [], q => q
  | b :: l, q => prime_span_is_prime δ x b (nat_poly_bound_growth_bound_predicates x l q)
def AuxiliaryDataStructure (L₀ : Set K) : ℕ → Set K
  | 0 => L₀
  | n + 1 => AuxiliaryDataStructure L₀ n ∪ Set.image2 (fun x x' => det_delta_matrix δ x / det_delta_matrix δ x') {x | ∀ a, x a ∈ AuxiliaryDataStructure L₀ n} {x | ∀ a, x a ∈ AuxiliaryDataStructure L₀ n}
structure good_tuple_structure_polynomial_representation_and_determinant_solvers (L₀ : Set K) (w : Fin s → K) : Prop where
  fin : L₀.Finite
  inv : ∀ a ∈ L₀, a⁻¹ ∈ L₀
  mem : ∀ a, w a ∈ L₀
  dual : (of fun a b => δ a (w b)) = 1
def Top (L₀ : Set K) (v : K → ℝ) (n : ℕ) (x : Fin s → K) : Prop := (∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n ∧ v (x a) ≤ 1) ∧
  ∀ x' : Fin s → K, (∀ a, x' a ∈ AuxiliaryDataStructure δ L₀ n) → v (det_delta_matrix δ x') ≤ v (det_delta_matrix δ x) * ∏ a, max 1 (v (x' a)) ^ 2
variable {δ} {L₀ : Set K} {w x x' : Fin s → K} {n : ℕ} {q : K}
lemma mono : Monotone (AuxiliaryDataStructure δ L₀) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
lemma quotient_in_local_ring (h : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n) (h' : ∀ a, x' a ∈ AuxiliaryDataStructure δ L₀ n) : det_delta_matrix δ x / det_delta_matrix δ x' ∈ AuxiliaryDataStructure δ L₀ (n + 1) :=
  .inr ⟨x, h, x', h', rfl⟩
lemma update_preserves_stage (h : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n) (hq : q ∈ AuxiliaryDataStructure δ L₀ n) (b a : Fin s) : update x b q a ∈ AuxiliaryDataStructure δ L₀ n := by
  rw [update_apply]; split_ifs; exacts [hq, h a]
lemma det_ratio_in_next_stage (h : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n) (hq : q ∈ AuxiliaryDataStructure δ L₀ n) (b : Fin s) : prime_span_is_prime δ x b q ∈ AuxiliaryDataStructure δ L₀ (n + 1) :=
  quotient_in_local_ring (update_preserves_stage h hq b) h
lemma power_in_span (h : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n) (hq : q ∈ AuxiliaryDataStructure δ L₀ n) : ∀ l, nat_poly_bound_growth_bound_predicates δ x l q ∈ AuxiliaryDataStructure δ L₀ (n + l.length)
  | [] => hq
  | b :: l => det_ratio_in_next_stage (fun a => mono (Nat.le_add_right _ _) (h a)) (power_in_span h hq l) b
lemma pderiv_equals (h : det_delta_matrix δ x ≠ 0) (b : Fin s) (q : K) : prime_span_is_prime δ x b q = ((of fun a b => δ a (x b))⁻¹ *ᵥ fun a => δ a q) b := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (of fun a b => δ a (x b)) (fun a => δ a q) h.isUnit) b
  rw [prime_span_is_prime, div_eq_iff h, mul_comm]
  refine Eq.trans (congrArg det ?_) this.symm
  ext a c
  rw [updateCol_apply, of_apply, update_apply]; split_ifs <;> rfl
lemma swap_parity_below_bound (p : Fin s → Prop) [DecidablePred p] (x : Fin s → K) :
    det_delta_matrix δ x = (∏ a, if p a then -1 * x a ^ 2 else 1) * det_delta_matrix δ fun a => if p a then (x a)⁻¹ else x a := by
  rw [det_delta_matrix, det_delta_matrix, ← det_mul_row]
  refine congrArg det (Matrix.ext fun a b => ?_)
  simp only [of_apply]
  split_ifs
  · simpa using (δ a).leibniz_inv (x b)⁻¹
  · rw [one_mul]
lemma Top.le (t : Top δ L₀ v n x) (h : ∀ a, x' a ∈ AuxiliaryDataStructure δ L₀ n ∧ v (x' a) ≤ 1) : v (det_delta_matrix δ x') ≤ v (det_delta_matrix δ x) := by
  simpa [max_eq_left (h _).2] using t.2 x' fun a => (h a).1

variable (S : good_tuple_structure_polynomial_representation_and_determinant_solvers δ L₀ w)
include S
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.iterate_set_finite : ∀ n, (AuxiliaryDataStructure δ L₀ n).Finite
  | 0 => S.fin
  | n + 1 => (good_tuple_structure_polynomial_representation_and_determinant_solvers.iterate_set_finite n).union ((Set.Finite.pi' fun _ => good_tuple_structure_polynomial_representation_and_determinant_solvers.iterate_set_finite n).image2 _ (Set.Finite.pi' fun _ => good_tuple_structure_polynomial_representation_and_determinant_solvers.iterate_set_finite n))
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.inv' : ∀ n, ∀ a ∈ AuxiliaryDataStructure δ L₀ n, a⁻¹ ∈ AuxiliaryDataStructure δ L₀ n
  | 0, a, h => S.inv a h
  | n + 1, a, .inl h => .inl (good_tuple_structure_polynomial_representation_and_determinant_solvers.inv' n a h)
  | _ + 1, _, .inr ⟨_, h, _, h', e⟩ => by rw [← e, inv_div]; exact quotient_in_local_ring h' h
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.mem' (n : ℕ) (a : Fin s) : w a ∈ AuxiliaryDataStructure δ L₀ n := mono n.zero_le (S.mem a)
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.one_2 : det_delta_matrix δ w = 1 := by rw [det_delta_matrix, S.dual, det_one]
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.D_in (h : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n) : det_delta_matrix δ x ∈ AuxiliaryDataStructure δ L₀ (n + 1) := by
  simpa [S.one_2] using quotient_in_local_ring h (S.mem' n)
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.d_in_unit_interval (hq : q ∈ AuxiliaryDataStructure δ L₀ n) (a : Fin s) : δ a q ∈ AuxiliaryDataStructure δ L₀ (n + 1) := by
  have := det_ratio_in_next_stage (S.mem' n) hq a
  rwa [pderiv_equals (S.one_2.trans_ne one_ne_zero), S.dual, inv_one, one_mulVec] at this
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.inverse_matrix_identity_polynomial_representation_and_determinant_solvers (h : det_delta_matrix δ x ≠ 0) : (of fun b a => prime_span_is_prime δ x b (w a)) = (of fun a b => δ a (x b))⁻¹ := by
  rw [← mul_one (of fun a b => δ a (x b))⁻¹, ← S.dual]
  ext b a
  exact pderiv_equals h b _
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.sum_congruence_posdef (h : det_delta_matrix δ x ≠ 0) (b : Fin s) (q : K) : prime_span_is_prime δ x b q = ∑ a, prime_span_is_prime δ x b (w a) * δ a q := by
  rw [pderiv_equals h, ← S.inverse_matrix_identity_polynomial_representation_and_determinant_solvers h]; rfl
variable (V : NonnegMulHom R v) (hR : ∀ a ∈ AuxiliaryDataStructure δ L₀ (n + 1), a ∈ R)
include V
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.to_nat_primrec (t : Top δ L₀ v n x) : 0 < v (det_delta_matrix δ x) := (V.nn _).lt_of_ne fun e => by
  have := t.2 w (S.mem' n)
  rw [← e, S.one_2, V.one, zero_mul] at this
  linarith
include hR
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.inversion_preserves_lattice_and_valuation_formula (p : Fin s → Prop) [DecidablePred p] (h : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n) :
    (∀ a, (if p a then (x a)⁻¹ else x a) ∈ AuxiliaryDataStructure δ L₀ n) ∧
    v (det_delta_matrix δ x) = (∏ a, if p a then v (x a) ^ 2 else 1) * v (det_delta_matrix δ fun a => if p a then (x a)⁻¹ else x a) := by
  have m : ∀ a, (if p a then (x a)⁻¹ else x a) ∈ AuxiliaryDataStructure δ L₀ n := fun a => by split_ifs; exacts [S.inv' n _ (h a), h a]
  have r := fun a => hR _ (.inl (h a))
  have m' : ∀ a, (if p a then -1 * x a ^ 2 else 1) ∈ R := fun a => by
    split_ifs; exacts [mul_mem (neg_mem (one_mem R)) (pow_mem (r a) 2), one_mem R]
  refine ⟨m, ?_⟩
  rw [swap_parity_below_bound p x, V.mul _ (prod_mem fun a _ => m' a) _ (hR _ (S.D_in m)), V.height_prod_le _ m']
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  split_ifs
  · rw [V.mul _ (neg_mem (one_mem R)) _ (pow_mem (r a) 2), V.neg, one_mul, V.pow (r a)]
  · exact V.one
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.small (hq : q ∈ AuxiliaryDataStructure δ L₀ n) : v (if 1 < v q then q⁻¹ else q) ≤ 1 := by
  split_ifs with c
  · rw [V.action_preserves_membership (hR _ (.inl hq)) (hR _ (.inl (S.inv' n _ hq)))]; exact inv_le_one_of_one_le₀ c.le
  · exact not_lt.1 c
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.top : ∃ x, Top δ L₀ v n x := by
  have f := fun (x : Fin s → K) (h : ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n) => S.inversion_preserves_lattice_and_valuation_formula V hR (fun a => 1 < v (x a)) h
  obtain ⟨x, hx, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.exists_max_image {x : Fin s → K | ∀ a, x a ∈ AuxiliaryDataStructure δ L₀ n ∧ v (x a) ≤ 1} (fun x => v (det_delta_matrix δ x))
    ((Set.Finite.pi' fun _ => S.iterate_set_finite n).subset fun x h a => (h a).1)
    ⟨_, fun a => ⟨(f w (S.mem' n)).1 a, S.small V hR (S.mem' n a)⟩⟩
  refine ⟨x, hx, fun x' h => ?_⟩
  rw [(f x' h).2, mul_comm]
  refine mul_le_mul (max_bound_bounded_arithmetic_instances_3_2 _ fun a => ⟨(f x' h).1 a, S.small V hR (h a)⟩) (Finset.prod_congr rfl fun a _ => ?_).le
    (Finset.prod_nonneg fun a _ => by split_ifs <;> positivity) (V.nn _)
  split_ifs with c
  exacts [by rw [max_eq_right c.le], by rw [max_eq_left (not_lt.1 c), one_pow]]
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.cons_vector {j : ℕ} (t : Top δ L₀ v j x) (t' : Top δ L₀ v n x') (hq : q ∈ AuxiliaryDataStructure δ L₀ j) (q_bracket_bound : v q ≤ 1) :
    ∀ l : List (Fin s), j + l.length ≤ n → v (nat_poly_bound_growth_bound_predicates δ x l q) ≤ (v (det_delta_matrix δ x') / v (det_delta_matrix δ x)) ^ 3 ^ l.length := by
  intro l hl
  have m := fun a => mono ((Nat.le_add_right _ _).trans hl) (t.1 a).1
  have p := S.to_nat_primrec V t
  have o : 1 ≤ v (det_delta_matrix δ x') / v (det_delta_matrix δ x) := (one_le_div p).2 (t'.le fun a => ⟨m a, (t.1 a).2⟩)
  induction l with
  | nil => exact (q_bracket_bound.trans o).trans_eq (pow_one _).symm
  | cons b l ih =>
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have u := update_preserves_stage m (mono hl' (power_in_span (fun a => (t.1 a).1) hq l)) b
    have := t'.2 _ u
    rw [Finset.prod_eq_single b (fun a _ c => by rw [update_of_ne c, max_eq_left (t.1 a).2, one_pow]) (by simp),
      update_self] at this
    rw [nat_poly_bound_growth_bound_predicates, prime_span_is_prime, div_eq_mul_inv, V.mul _ (hR _ (S.D_in u)) _ (hR _ (S.inv' _ _ (S.D_in m))),
      V.action_preserves_membership (hR _ (S.D_in m)) (hR _ (S.inv' _ _ (S.D_in m))), List.length_cons, pow_succ, pow_mul, pow_succ']
    refine (mul_le_mul_of_nonneg_right this (inv_pos.2 p).le).trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul (le_self_pow₀ o (by positivity)) (pow_le_pow_left₀ (by positivity) (max_le (one_le_pow₀ o) (ih hl')) 2)
      (by positivity) (by positivity)

end almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition
