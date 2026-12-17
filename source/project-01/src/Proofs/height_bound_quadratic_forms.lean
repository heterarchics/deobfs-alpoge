import Proofs.theta_series_quadratic_forms_3
import Proofs.symmetric_matrix_quadratic_forms
import Proofs.sym2_bilinear_summability
import Proofs.power_series_bounds

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations multivariable_power_series_bounds

variable {g M : ℕ}

private noncomputable def shifted_nat_abs_squared_finsupp (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fin_to_finsupp_degree_vector v) fun i => (v i + k).natAbs ^ 2)

private theorem natAbs_le_degree_of_shifted_finsupp (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (shifted_nat_abs_squared_finsupp k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem exponential_term_rewrite_identity (e : Bool) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * prepend_relation (scaled_y0 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
      (ex (2 * (prepend_relation (scaled_y0 b) l ⬝ᵥ if e then (construct_lattice_from_symmetric_data M ξ).2 else 0)) * term (construct_lattice_from_symmetric_data M ξ).1 (scaled_y0 b) l) =
      ex ((fun i => 2 * (l i : ℂ) + (scaled_y0 b).1 i) ⬝ᵥ cast_to_complex (scaled_y0 b).2) *
        multivariable_exponential_character (shifted_nat_abs_squared_finsupp (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, shifted_nat_abs_squared_finsupp k v s * ξ s =
      prepend_relation (scaled_y0 b) l ⬝ᵥ periodic_on M (ξ ∘ .inl) *ᵥ prepend_relation (scaled_y0 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, bilinear_form_identity_matrix_quadratic_forms h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : prepend_relation (scaled_y0 b) l ⬝ᵥ (construct_lattice_from_symmetric_data M ξ).1 *ᵥ prepend_relation (scaled_y0 b) l =
      prepend_relation (scaled_y0 b) l ⬝ᵥ periodic_on M (ξ ∘ .inl) *ᵥ prepend_relation (scaled_y0 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [construct_lattice_from_symmetric_data, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, multivariable_exponential_character, multivariable_exponential_character, h1]
  cases e with
  | false =>
    simp only [ex, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero, one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (prepend_relation (scaled_y0 b) l ⬝ᵥ (construct_lattice_from_symmetric_data M ξ).2) + ∑ s, sym2_finsupp_zero_or_m_sq g M s * ξ s := by
      simp only [Fintype.sum_sum_type, sym2_finsupp_zero_or_m_sq, construct_lattice_from_symmetric_data, dotProduct, ← h, Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ex, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem bounded_polynomial_coefficient_estimate (e : Bool) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (t : extended_index_type_matrix_quadratic_forms_3 g) {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * basis_expansion_function e x t = p v) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} (A + 2 * g) fun ξ =>
      (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
        (c * theta_series_term_matrix_quadratic_forms e (construct_lattice_from_symmetric_data M ξ).1 (if e then (construct_lattice_from_symmetric_data M ξ).2 else 0) (scaled_y0 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have ratio_le_sum_cross : ∀ l i, (M : ℂ) * prepend_relation (scaled_y0 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [prepend_relation, scaled_y0, v]
    push_cast
    field_simp
  have log_height_bound_2 : ∀ ξ l, p (v l) * ex ((fun i => 2 * (l i : ℂ) + (scaled_y0 b).1 i) ⬝ᵥ cast_to_complex (scaled_y0 b).2) *
      multivariable_exponential_character (shifted_nat_abs_squared_finsupp (if e then M else 0) (v l)) ξ =
      (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) * (c * (basis_expansion_function e (prepend_relation (scaled_y0 b) l) t *
        (ex (2 * (prepend_relation (scaled_y0 b) l ⬝ᵥ if e then (construct_lattice_from_symmetric_data M ξ).2 else 0)) *
          term (construct_lattice_from_symmetric_data M ξ).1 (scaled_y0 b) l))) := fun ξ l => by
    rw [mul_assoc, ← exponential_term_rewrite_identity e b (ratio_le_sum_cross l), ← hw _ _ (ratio_le_sum_cross l)]
    ring
  simp only [theta_series_term_matrix_quadratic_forms, ← tsum_mul_left, ← log_height_bound_2]
  refine summability_bound (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((is_sum_of_finite_order_roots.int_cast_mem (p (v l))).mul (.is_of_fin_order_one (finite_order_element b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (natAbs_le_degree_of_shifted_finsupp _ (v l)))
  · obtain ⟨s, hs, hl⟩ := bounded_integer_finiteness b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ natAbs_le_degree_of_shifted_finsupp _ (v l) i⟩
  · simp only [log_height_bound_2]
    exact ((theta_term_summable_matrix_quadratic_forms hξ.2 e _ (scaled_y0 b) t).of_norm.mul_left _).mul_left _

private theorem isogeny_structure.bounded_coefficient_with_isRight (hM : M ≠ 0) (s : isogeny_structure g M) (r : doubled_state_space g M)
    (t : extended_index_type_matrix_quadratic_forms_3 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * basis_expansion_function r.isRight x t = p v) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) * (c * s.row_at_label (construct_lattice_from_symmetric_data M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.root_of_unity_inner_product r⟩
  have h2 (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : IsOfFinOrder (bilinear_form_evaluation_matrix_quadratic_forms b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, root_of_unity_order_bound_matrix_quadratic_forms b⟩
  cases r with
  | inl b =>
    refine (((bounded_polynomial_coefficient_estimate false (s.left b) t hp hw).bounded_mul_const (h2 (s.left b))).bounded_mul_const h1).congr
      fun ξ hξ => ?_
    simp only [row_at_label, Sum.map_inl, theta_inl_evaluation hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((bounded_polynomial_coefficient_estimate true (s.right b) t hp hw).bounded_mul_const (h2 (s.right b))).bounded_mul_const h1).congr
      fun ξ hξ => ?_
    simp only [row_at_label, Sum.map_inr, theta_inr_evaluation hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true]
    ring

theorem isogeny_structure.height_bound_2g_base_case (hM : M ≠ 0) (s : isogeny_structure g M) (r : doubled_state_space g M) (e : Bool) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) * s.row_at_label (construct_lattice_from_symmetric_data M ξ) r (.inl (.inl e)) := by
  have key := s.bounded_coefficient_with_isRight hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ => if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [basis_expansion_function]
  simpa only [one_mul, zero_add] using key

private theorem isogeny_structure.height_bound_M_squared_plus (hM : M ≠ 0) (s : isogeny_structure g M) (r : doubled_state_space g M)
    (t : extended_index_type_matrix_quadratic_forms_3 g) : bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) * (M ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.bounded_coefficient_with_isRight hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [basis_expansion_function]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.bounded_coefficient_with_isRight hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [basis_expansion_function]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.bounded_coefficient_with_isRight hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [basis_expansion_function, Int.cast_mul, ← h]
      ring

theorem isogeny_structure.determinant_height_bound_matrix_quadratic_forms (hM : M ≠ 0) (s : isogeny_structure g M) {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : ι → doubled_state_space g M) (u : ι → extended_index_type_matrix_quadratic_forms_3 g) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j)).det ^ 4) := by
  have det_bound_divisibility := bounded_order_power_series_expansion.det (F := fun ξ => of fun i j => (if (f i).isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ
    else 1) * (M ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j))) fun i j => s.height_bound_M_squared_plus hM (f i) (u j)
  refine (det_bound_divisibility.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.row_at_label (construct_lattice_from_symmetric_data M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end matrix_quadratic_forms_2
