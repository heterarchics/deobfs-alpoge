import Proofs.sign_form_column_eval

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : integer_vector r} {s : Finset (integer_vector r)} {col I : Finset (Fin r)} {i : Fin r}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {X Z : algebraic_structure_data_centralizer_adjoin_approximation ι}
theorem comp {𝒟 : Set (ι → ℤ)} (h : ∀ d ∈ 𝒟, good_tuple_structure_polynomial_representation_and_determinant_solvers (digit_weighted_with_piecewise_gamma d) W) (m : Z ∈ W) (c : ι → ι → ℂ) (k : ∀ p q p' q', Z p q ≠ 0 → Z p' q' ≠ 0 →
    (∀ d ∈ 𝒟, d p - d q = d p' - d q') → c p q = c p' q') : (of fun p q => c p q * Z p q) ∈ W := by
  classical
  induction e : #{x : ι × ι | Z x.1 x.2 ≠ 0} using Nat.strong_induction_on generalizing Z with | _ n ih => ?_
  by_cases a : ∃ p q p' q', Z p q ≠ 0 ∧ Z p' q' ≠ 0 ∧ c p q ≠ c p' q'
  · obtain ⟨p, q, p', q', a, a', b⟩ := a
    obtain ⟨d, d1, d2⟩ : ∃ d ∈ 𝒟, d p - d q ≠ d p' - d q' := by simpa using mt (k p q p' q' a a') b
    have t : ∀ p q, Z p q ≠ 0 → (of fun x y => c x y * ((((d x - d y - (d p - d q) : ℤ) : ℂ)) * Z x y)) ∈ W := fun p q a =>
      ih _ (e ▸ card_lt_card ⟨fun x => by simp, fun l => by simpa [a] using @l (p, q)⟩)
        (Z := of fun x y => ((d x - d y - (d p - d q) : ℤ) : ℂ) * Z x y) (by
          convert sub_mem (h d d1 Z m) (W.smul_mem ((d p - d q : ℤ) : ℂ) m) using 1
          ext x y
          simp [digit_weighted_with_piecewise_gamma]; ring) (fun _ _ _ _ u v => k _ _ _ _ (right_ne_zero_of_mul u) (right_ne_zero_of_mul v)) rfl
    refine (W.smul_mem_iff (Int.cast_ne_zero.2 (sub_ne_zero.2 d2) : ((_ : ℤ) : ℂ) ≠ 0)).1 ?_
    convert sub_mem (t p' q' a') (t p q a) using 1
    ext x y
    simp; ring
  push Not at a
  by_cases z : ∃ p q, Z p q ≠ 0
  · obtain ⟨p, q, z⟩ := z
    convert W.smul_mem (c p q) m using 1
    ext x y
    by_cases u : Z x y = 0
    exacts [by simp [u], congrArg (· * Z x y) (a x y p q u z)]
  · push Not at z
    convert W.zero_mem using 1
    ext x y
    simp [z]
def top_level_sigma_equals_base (X : algebraic_structure_data_centralizer_adjoin_approximation ι) (W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)) : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι) := W.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X)
theorem mem_centralizer_iff_matrix_factorization_inductive : Z ∈ top_level_sigma_equals_base X W ↔ X * Z - Z * X ∈ W := Iff.rfl
omit [DecidableEq ι] in
theorem swap_flag (h : X * Z - Z * X ∈ W) : Z * X - X * Z ∈ W := neg_sub (X * Z) _ ▸ neg_mem h
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.commutator_x {Y : algebraic_structure_data_centralizer_adjoin_approximation ι} (a : good_tuple_structure_polynomial_representation_and_determinant_solvers X W) (b : good_tuple_structure_polynomial_representation_and_determinant_solvers Y W) : good_tuple_structure_polynomial_representation_and_determinant_solvers (X * Y - Y * X) W := fun Z m => by
  convert sub_mem (a _ (b Z m)) (b _ (a Z m)) using 1
  noncomm_ring
theorem indicator_vec (d d' : ι → ℂ) : diagonal d * diagonal d' = diagonal d' * diagonal d := by simp [mul_comm]
theorem support_constraint_from_commuting_diagonal {C : algebraic_structure_data_centralizer_adjoin_approximation ι} {d : ι → ℤ} (h : C * digit_weighted_with_piecewise_gamma d = digit_weighted_with_piecewise_gamma d * C) {p q : ι} (n : C p q ≠ 0) : d p = d q := by
  have := congrFun₂ h p q
  simp only [digit_weighted_with_piecewise_gamma, mul_diagonal, diagonal_mul, mul_comm (C p q)] at this
  exact_mod_cast (mul_right_cancel₀ n this).symm
theorem mt_implies {C : algebraic_structure_data_centralizer_adjoin_approximation ι} {d d' : ι → ℂ} (h : ∀ p q, C p q ≠ 0 → d q = d' p) : C * diagonal d = diagonal d' * C :=
  Matrix.ext fun p q => by
    rw [mul_diagonal, diagonal_mul]
    by_cases z : C p q = 0
    exacts [by simp [z], h p q z ▸ mul_comm _ _]
end

theorem commutator_decomposition_matrix_factorization_inductive {Y Z : algebraic_structure_data_centralizer_adjoin_approximation s} {W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation s)} (m : Z ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I)
    (a : ∀ v, triangular_group_structure A I v → Y * def_height_bounds_and_constructions_4 A ϖ s col v - def_height_bounds_and_constructions_4 A ϖ s col v * Y ∈ W)
    (b : ∀ i ∈ I, Y * col_dual_map A ϖ s (Pi.single i 1) - col_dual_map A ϖ s (Pi.single i 1) * Y ∈ W) : Y * Z - Z * Y ∈ W :=
  mem_centralizer_iff_matrix_factorization_inductive.1 (col_span_le_submodule (P := top_level_sigma_equals_base Y W) a b m)
theorem rep {Z : algebraic_structure_data_centralizer_adjoin_approximation s} (h : Z ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) : (∀ p q, Z p q ≠ 0 → q.1 - p.1 = 0 ∨ triangular_group_structure A I (q.1 - p.1)) ∧
    diagonal Z.diag ∈ Submodule.span ℂ ((fun i => col_dual_map A ϖ s (Pi.single i 1)) '' I) ∧
    ∀ v ≠ 0, ∃ c : ℂ, (of fun p q : s => (if q.1 - p.1 = v then 1 else 0) * Z p q) = c • def_height_bounds_and_constructions_4 A ϖ s col v := by
  induction h using Submodule.span_induction with
  | mem Z h =>
    rcases h with ⟨u, h, rfl⟩ | ⟨i, h, rfl⟩
    · have n : u ≠ 0 := fun z => by simpa [z] using h.1
      refine ⟨fun p q a => .inr ?_, ?_, fun v _ => ⟨if u = v then 1 else 0, Matrix.ext fun p q => ?_⟩⟩
      · rwa [(ite_ne_right_iff.1 a).1, add_sub_cancel_left]
      · rw [show (def_height_bounds_and_constructions_4 A ϖ s col u).diag = 0 from funext fun p => by simp [def_height_bounds_and_constructions_4, n], diagonal_zero']
        exact zero_mem _
      · simp only [def_height_bounds_and_constructions_4, of_apply, Matrix.smul_apply, ← sub_eq_iff_eq_add', smul_eq_mul]
        grind
    · refine ⟨fun p q a => .inl ?_, Submodule.subset_span ⟨i, h, by simp [col_dual_map_single]⟩, fun v n => ⟨0, Matrix.ext fun p q => ?_⟩⟩
      · rw [(ite_ne_right_iff.1 a).1, sub_self]
      · by_cases e : p = q <;> simp [e, n.symm]
  | zero => exact ⟨by simp, by simp, fun v _ => ⟨0, by ext; simp⟩⟩
  | add X Y _ _ a b =>
    refine ⟨fun p q n => (not_and_or.1 fun z => n (by simp [z])).elim (a.1 p q) (b.1 p q), ?_, fun v n => ?_⟩
    · exact Set.mem_of_eq_of_mem (diagonal_add _ _).symm (add_mem a.2.1 b.2.1)
    · obtain ⟨⟨c, e⟩, d, f⟩ := And.intro (a.2.2 v n) (b.2.2 v n)
      exact ⟨c + d, by rw [add_smul, ← e, ← f]; ext; exact mul_add _ _ _⟩
  | smul t X _ a =>
    refine ⟨fun p q n => a.1 p q (right_ne_zero_of_mul n), ?_, fun v n => ?_⟩
    · simpa [diagonal_smul] using Submodule.smul_mem _ t a.2.1
    · obtain ⟨c, e⟩ := a.2.2 v n
      exact ⟨t * c, by rw [mul_smul, ← e]; ext; exact mul_left_comm _ _ _⟩
theorem block_sign_matrix {Z : algebraic_structure_data_centralizer_adjoin_approximation s} {P : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation s)} (h : Z ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I)
    (a : ∀ p q, Z p q ≠ 0 → q.1 - p.1 ≠ 0 ∧ def_height_bounds_and_constructions_4 A ϖ s col (q.1 - p.1) ∈ P) : Z ∈ P := by
  classical
  rw [show Z = ∑ v ∈ image (fun x : s × s => x.2.1 - x.1.1) {x | Z x.1 x.2 ≠ 0}, of fun p q : s =>
    (if q.1 - p.1 = v then 1 else 0) * Z p q from Matrix.ext fun p q => by
      simp only [Matrix.sum_apply, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq]
      exact (ite_eq_left_iff.2 fun n => by_contra fun z => n (mem_image.2 ⟨(p, q), by simpa [eq_comm] using z, rfl⟩)).symm]
  refine sum_mem fun v m => ?_
  obtain ⟨x, b, rfl⟩ := mem_image.1 m
  obtain ⟨c, e⟩ := (rep h).2.2 _ (a _ _ (mem_filter.1 b).2).1
  exact e ▸ P.smul_mem c (a _ _ (mem_filter.1 b).2).2

namespace cartan_positive_definite_data
variable (w : cartan_positive_definite_data A ϖ s col)
include w
theorem injectivity_outside_I (a : ∀ i ∉ I, v i = 0) (b : ∀ i ∈ I, (A *ᵥ v) i = 0) : v = 0 := by_contra fun n => (w.pos v n).ne'
  (sum_eq_zero fun i _ => by by_cases e : i ∈ I <;> simp [a, b, e])
theorem log_ratio_expr (p q : s) : v ⬝ᵥ wt A ϖ p - v ⬝ᵥ wt A ϖ q = v ⬝ᵥ A *ᵥ (q.1 - p.1) := by
  rw [← add_sub_cancel p.1 q.1, w.weight_shift_formula_graded_module_commutators, dotProduct_sub, sub_sub_cancel, add_sub_cancel_left]
theorem transcendence_flatness_framework (u : integer_vector r) : good_tuple_structure_polynomial_representation_and_determinant_solvers (col_dual_map A ϖ s u) (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) := fun _ m => commutator_decomposition_matrix_factorization_inductive m
  (fun _ a => w.evaluation_structure_derivation_wronskian_galois_invariance ▸ Submodule.smul_mem _ _ (col_elem_in_span a)) fun _ _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 (indicator_vec _ _)) (zero_mem _)
theorem p_adic_span_submodule : ∀ X ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I, good_tuple_structure_polynomial_representation_and_determinant_solvers X (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) := fun X a Z b => commutator_decomposition_matrix_factorization_inductive b (fun v c => swap_flag
  (commutator_decomposition_matrix_factorization_inductive a (fun u d => (by
    by_cases e : -1 ≤ v ⬝ᵥ A *ᵥ u
    · rw [w.commutator_x c d e]
      split_ifs with k
      exacts [Submodule.smul_mem _ _ (col_elem_in_span ⟨by rw [w.e_is_idempotent, c.1, d.1, k]; rfl, fun i n => by simp [c.2 i n, d.2 i n]⟩), by simp]
    obtain rfl : u = -v := eq_neg_of_add_eq_zero_right (by_contra fun n => by
      have := w.pos _ n
      rw [w.e_is_idempotent, c.1, d.1] at this
      omega)
    have := w.col_vector_norm_identity c ▸ col_dual_map_support (col := col) c.2
    rwa [w.transfer_data_e7_padic_matrix_and_dense_action, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Submodule.smul_mem_iff _ (left_ne_zero_of_mul_eq_one sign_form_sq_eq_one)] at this))
    fun _ _ => swap_flag (w.transcendence_flatness_framework _ _ (col_elem_in_span c)))) fun _ _ => swap_flag (w.transcendence_flatness_framework _ _ a)
open scoped ComplexOrder in
theorem submatrix_2 (c : mask_deterministic A I) : theta_function_properties_trace_identities_and_valuation_bounds (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) := by
  classical
  refine ⟨w.p_adic_span_submodule, ?_, fun W le st => or_iff_not_imp_left.2 fun n => le_antisymm le ?_⟩
  · obtain ⟨i, a⟩ := card_pos.1 (two_pos.trans_le c.1)
    refine ⟨_, col_dual_map_support (w.basis_vector_is_reduced a).2, fun k => smul_ne_zero ?_ (w.col_vector_single_nonzero i) (w.evaluation_structure_derivation_wronskian_galois_invariance.symm.trans (sub_eq_zero.2 (k _ (col_elem_in_span (w.basis_vector_is_reduced a)))))⟩
    simp [w.two]
  have matrix_right_inverse : ∀ v, triangular_group_structure A I v → def_height_bounds_and_constructions_4 A ϖ s col v ∈ W → col_dual_map A ϖ s v ∈ W := fun v a b => w.col_vector_norm_identity a ▸ swap_flag (st _ (w.transpose_col_vector_membership a) _ b)
  have matrix_left_inverse : ∀ u v, triangular_group_structure A I v → col_dual_map A ϖ s u ∈ W → u ⬝ᵥ A *ᵥ v ≠ 0 → def_height_bounds_and_constructions_4 A ϖ s col v ∈ W := fun u v a b e =>
    (W.smul_mem_iff (Int.cast_ne_zero.2 e : ((_ : ℤ) : ℂ) ≠ 0)).1 (w.evaluation_structure_derivation_wronskian_galois_invariance ▸ swap_flag (st _ (col_elem_in_span a) _ b))
  have unit_shift_lemma : ∀ Z ∈ W, ∀ p q, Z p q ≠ 0 → triangular_group_structure A I (q.1 - p.1) → ∃ i ∈ I, def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) ∈ W := fun Z m p q z a => by
    obtain ⟨bound_iterated, -, k_leq_R_bound⟩ := rep (le m)
    obtain ⟨t, e⟩ := k_leq_R_bound (q.1 - p.1) fun z => by simpa [z] using a.1
    have sp : ∀ p q, Z p q ≠ 0 → ∀ i ∉ I, (q.1 - p.1) i = 0 := fun p q z i n => (bound_iterated p q z).elim (congrFun · i) (·.2 i n)
    have := comp (𝒟 := (fun i (p : s) => Pi.single i 1 ⬝ᵥ wt A ϖ p.1) '' I) (Set.forall_mem_image.2 fun i b =>
      st _ (col_dual_map_support (w.basis_vector_is_reduced b).2)) m (fun x y => if y.1 - x.1 = q.1 - p.1 then 1 else 0) fun x y x' y' u u' k => by
        rw [sub_eq_zero.1 (w.injectivity_outside_I (v := y.1 - x.1 - (y'.1 - x'.1)) (fun i n => by rw [Pi.sub_apply, sp _ _ u i n, sp _ _ u' i n]; rfl)
          fun i b => by
            have := k _ ⟨i, b, rfl⟩
            simp only [w.log_ratio_expr] at this
            simpa [mulVec_sub _ (y.1 - x.1), sub_eq_zero] using this)]
    rw [e] at this
    obtain ⟨i, b, d⟩ := a.ex
    exact ⟨i, b, matrix_left_inverse _ _ (w.basis_vector_is_reduced b) (matrix_right_inverse _ a ((W.smul_mem_iff fun t0 => z (by simpa [t0] using congrFun₂ e p q)).1 this))
      (by rw [w.derivation_as_end, one_mul]; exact right_ne_zero_of_mul d.ne')⟩
  have pair_four_eq_neg_2 := (c.2 {i ∈ I | def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) ∈ W} (filter_subset _ _) ?_ fun i a j b z => mem_filter.2
    ⟨b, matrix_left_inverse _ _ (w.basis_vector_is_reduced b) (matrix_right_inverse _ (w.basis_vector_is_reduced (mem_filter.1 a).1) (mem_filter.1 a).2) (by simpa using z)⟩).ge
  · have K_difference_in_span := fun i a => matrix_right_inverse _ (w.basis_vector_is_reduced a) (mem_filter.1 (@pair_four_eq_neg_2 i a)).2
    exact col_span_le_submodule (fun v a => let ⟨i, b, d⟩ := a.ex; matrix_left_inverse _ _ a (K_difference_in_span i b) (by simpa using right_ne_zero_of_mul d.ne')) K_difference_in_span
  obtain ⟨Z, m, z⟩ := (Submodule.ne_bot_iff _).1 n
  by_contra ne
  replace unit_shift_lemma := fun Z m p q a b => ne ((unit_shift_lemma Z m p q a b).imp fun _ => mem_filter.2)
  have mk_derivative_from_leibniz : ∀ Z ∈ W, Z = diagonal Z.diag := fun Z m => Matrix.ext fun p q => by
    by_cases e : p = q
    · simp [e]
    · exact (by_contra fun a => ((rep (le m)).1 p q a).elim (fun b => e (Subtype.ext (sub_eq_zero.1 b).symm))
        (unit_shift_lemma Z m p q a) : Z p q = 0).trans (diagonal_apply_ne _ e).symm
  refine z (trace_conjTranspose_mul_self_eq_zero_iff.1 (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ
    LinearMap.mulLeft ℂ Zᴴ)).2 (Set.forall_mem_image.2 fun i a => ?_) (Set.mem_of_eq_of_mem (mk_derivative_from_leibniz Z m) (rep (le m)).2.1)))
  have e : def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) * Z = Z * def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) := sub_eq_zero.1 ((mk_derivative_from_leibniz _ (st _ (col_elem_in_span (w.basis_vector_is_reduced a)) Z m)).trans
    (by rw [mk_derivative_from_leibniz Z m]; ext p q; simp [diagonal_apply, mul_comm]))
  have t : (col_dual_map A ϖ s (Pi.single i 1) * Z).trace = 0 := by
    rw [← w.col_vector_norm_identity (w.basis_vector_is_reduced a), sub_mul, trace_sub, mul_assoc _ᵀ, e, mul_assoc, trace_mul_comm, mul_assoc, sub_self]
  simpa [← trace_conjTranspose, col_dual_map_single, Pi.star_def] using congrArg star t
theorem orbit_is_least_element : IsLeast {W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation s) | (∀ X ∈ W, good_tuple_structure_polynomial_representation_and_determinant_solvers X W) ∧ ∀ i ∈ I, def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) ∈ W ∧
    (def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1))ᵀ ∈ W} (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) := by
  refine ⟨⟨w.p_adic_span_submodule, fun i a => ⟨col_elem_in_span (w.basis_vector_is_reduced a), w.transpose_col_vector_membership (w.basis_vector_is_reduced a)⟩⟩, fun W ⟨a, b⟩ => ?_⟩
  have n : ∀ u v, sign_form A col u v ≠ 0 := fun _ _ => left_ne_zero_of_mul_eq_one sign_form_sq_eq_one
  have z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i c) ∈ W ∧ triangular_group_structure A I (Pi.single i c) := by
    rintro i m _ (rfl | rfl)
    · exact ⟨(b i m).1, w.basis_vector_is_reduced m⟩
    · rw [Pi.single_neg]
      exact ⟨(W.smul_mem_iff (n _ _)).1 (w.transfer_data_e7_padic_matrix_and_dense_action ▸ (b i m).2), (w.basis_vector_is_reduced m).neg_2⟩
  refine col_span_le_submodule (fun v => w.induction_2 (P := fun v => def_height_bounds_and_constructions_4 A ϖ s col v ∈ W) (fun i m c e => (z i m c e).1) fun i m c e v h k ih => ?_)
    fun i m => w.col_vector_norm_identity (w.basis_vector_is_reduced m) ▸ a _ (b i m).1 _ (b i m).2
  have := a _ ih _ (z i m c e).1
  rwa [w.commutator_x h (z i m c e).2 (by rw [w.derivation_as_end, k]), w.derivation_as_end, if_pos k, W.smul_mem_iff (n _ _)] at this
end cartan_positive_definite_data

end almost_complex_lattice_automorphic.matrix_factorization_inductive
