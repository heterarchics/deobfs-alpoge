import Proofs.height_bound_nullstellensatz
set_option autoImplicit false

namespace parametrization_bound_main_framework.compatible_ring_hom_pair
end parametrization_bound_main_framework.compatible_ring_hom_pair
namespace effective_nullstellensatz_2.compatible_ring_hom_pair
open parametrization_bound_main_framework parametrization_bound_main_framework.compatible_ring_hom_pair
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 Matrix transcendence_bounded_freeness hilbert_function_degree_bounds
open Fintype (card)
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
theorem cons_le_sum_pairs {n : ℕ} (u : Fin n → dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (Fin.cons 1 u : Fin (n + 1) → dual_algebraic_closure_Q) ≤ ∑ i, weighted_sum_sieve_parameters_and_approximation ![1, u i] := by
  induction n with
  | zero => exact ((congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext (Fin.cases rfl (·.elim0)) : (Fin.cons 1 u : Fin 1 → dual_algebraic_closure_Q) = _)).trans (height_const_zero 1)).le
  | succ n ih =>
    have := embedding_data_multivariate_system_framework.composition_height_bound_birational_change (fun p : Fin 2 × Fin (n + 1) => ![1, u 0] p.1 * (Fin.cons 1 (Fin.tail u) : Fin (n + 1) → dual_algebraic_closure_Q) p.2)
      (Fin.cons (0, 0) (Fin.cons (1, 0) fun i : Fin n => (0, i.succ)) : Fin (n + 2) → _)
    rw [height_mul_additive (fun e => one_ne_zero (congrFun e 0)) fun e => one_ne_zero (congrFun e 0)] at this
    rw [Fin.sum_univ_succ]
    exact ((congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext (Fin.cases (one_mul _).symm (Fin.cases (mul_one _).symm fun _ =>
      (one_mul _).symm)))).trans_le this).trans (add_le_add_right (ih _) _)
theorem ratio_le_sum_cross {n : ℕ} {u v : Fin n → dual_algebraic_closure_Q} (p : ∀ i, u i ≠ 0) (q : ∀ i, v i ≠ 0) :
    weighted_sum_sieve_parameters_and_approximation (fun i => (u i)⁻¹ * v i) ≤ ∑ j, ∑ i, weighted_sum_sieve_parameters_and_approximation ![v j * u i, u j * v i] := by
  cases n with
  | zero => exact ((congrArg weighted_sum_sieve_parameters_and_approximation (Subsingleton.elim _ _)).trans (height_const_zero 1)).le
  | succ n =>
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => abs_log_height_nonneg _) (Finset.mem_univ 0))
    rw [← height_smul_invariant_reduction_valuation_roth _ (div_ne_zero (p 0) (q 0))]
    refine ((embedding_data_multivariate_system_framework.composition_height_bound_birational_change (Fin.cons 1 _ : Fin (n + 2) → dual_algebraic_closure_Q) Fin.succ).trans (cons_le_sum_pairs _)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← height_smul_invariant_reduction_valuation_roth _ (mul_ne_zero (q 0) (p i))]
    have := p i
    have := q 0
    exact congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext (Fin.forall_fin_two.2 ⟨mul_one _, by simp; field_simp⟩))
variable {M κ δ k g g' e r : ℕ} {D : diagonal_structure M κ δ} {H H' : tangent_space_structure M dual_algebraic_closure_Q} {Y : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower M)}
theorem homogeneous_independent_count_bound {m : Fin r → tangent_space_structure M dual_algebraic_closure_Q} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin r → dual_algebraic_closure_Q, ∑ l, C (a l) * m l ∈ D.I → a = 0) :
    r ≤ (e + 1) ^ (M + 1) := by
  simpa using (Fintype.linearIndependent_iff.2 fun a z => congrFun (i a (by
    rw [MvPolynomial.ext (∑ l, C (a l) * m l) 0 fun α => ?_]
    · exact zero_mem _
    by_cases d : α.degree = e
    · simpa [coeff_sum] using congrFun z fun i => ⟨α i, Nat.lt_succ_of_le (d ▸ α.le_degree i)⟩
    · exact (IsHomogeneous.sum _ _ _ fun l _ => (h l).C_mul _).coeff_eq_zero d)) : LinearIndependent dual_algebraic_closure_Q fun l
      (μ : Fin (M + 1) → Fin (e + 1)) => (m l).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i)).fintype_card_le_finrank
theorem monotone_in_first_arg_homogeneous_approximation_4 (h : D.exists_nonvanishing_homogeneous g H) (l : g ≤ g') : D.exists_nonvanishing_homogeneous g' H := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem add_mul_homogeneous_approximation_4 (h : D.exists_nonvanishing_homogeneous g H) (h' : D.exists_nonvanishing_homogeneous g' H') : D.exists_nonvanishing_homogeneous (g + g') (H * H') :=
  let ⟨_, a, b⟩ := h.2; let ⟨_, c, d⟩ := h'.2
  ⟨fun m => (D.prime.mem_or_mem m).elim h.1 h'.1, _, add_le_add a c, b.mul d⟩
theorem finite_product_homogeneous_approximation_4 {ι : Type} [Fintype ι] {H : ι → tangent_space_structure M dual_algebraic_closure_Q} (h : ∀ i, D.exists_nonvanishing_homogeneous g (H i)) : D.exists_nonvanishing_homogeneous (card ι * g) (∏ i, H i) := by
  choose e a b using fun i => (h i).2
  have := D.prime
  exact ⟨fun m => let ⟨i, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; (h i).1 m, _, Finset.sum_le_card_nsmul _ _ _ fun i _ => a i,
    .prod _ _ _ fun i _ => b i⟩
theorem delta_mul_preserves_relation (h : D.exists_nonvanishing_homogeneous g H) : D.exists_nonvanishing_homogeneous (δ * g) (bind₁ D.F H) :=
  let ⟨_, a, b⟩ := h.2
  ⟨fun m => h.1 (weighted_family.affine_set D.prime D.hom D.map_field_element (by have := D.two; omega) D.maps D.nd m), _, Nat.mul_le_mul_left _ a, b.aeval _ D.map_field_element⟩
theorem eval_bind_one_eq_compose (x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) : eval x (bind₁ D.F H) = eval (primrec_fst_of_tuple D.F x) H := aeval_bind₁ (R := dual_algebraic_closure_Q) x D.F H
theorem extend_derivations_to_adjoin {p : Fin r → tangent_space_structure M dual_algebraic_closure_Q} (h : ∀ l, (p l).IsHomogeneous e) (i : ∀ a : Fin r → dual_algebraic_closure_Q, ∑ l, C (a l) * p l ∈ D.I → a = 0)
    (d : D.dense_predicate k Y) (o : D.exists_nonvanishing_homogeneous g H) (l : e + g ≤ k) :
    ∃ y : Fin r → affine_space_over_algebraic_closure_polynomial_degree_height_tower M, (∀ i, y i ∈ Y ∧ eval (y i) H ≠ 0) ∧ (of fun i l => eval (y i) (p l)).det ≠ 0 := by
  obtain ⟨f, m, -, n⟩ := Submodule.exists_fun_fin_finrank_span_eq dual_algebraic_closure_Q ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0})
  have t : Submodule.span dual_algebraic_closure_Q ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0}) = ⊤ := by_contra fun t => by
    obtain ⟨φ, z, u⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
    obtain ⟨x, a, b⟩ := d _ (monotone_in_first_arg_homogeneous_approximation_4 (add_mul_homogeneous_approximation_4 (g := e) ⟨fun q => z (LinearMap.pi_ext' fun l => LinearMap.ext_ring (congrFun
      (i (fun l => φ (Pi.single l 1)) q) l)), e, le_rfl, .sum _ _ _ fun l _ => (h l).C_mul _⟩ o) l)
    rw [map_mul, mul_ne_zero_iff] at b
    refine b.1 (Eq.trans ?_ ((congrArg φ (pi_eq_sum_univ' fun l => eval x (p l)).symm).trans (u (Submodule.subset_span ⟨x, ⟨a, b.2⟩, rfl⟩))))
    simp only [map_sum, map_mul, eval_C, map_smul, smul_eq_mul, mul_comm]
  have c := (congrArg (fun V : Submodule dual_algebraic_closure_Q _ => Module.finrank dual_algebraic_closure_Q V) t).trans ((finrank_top _ _).trans (Module.finrank_fin_fun _))
  choose y a b using fun i => m (Fin.cast c.symm i)
  exact ⟨y, a, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ((_root_.funext b).symm ▸
    n.comp _ (Fin.cast_injective c.symm) : LinearIndependent dual_algebraic_closure_Q fun i l => eval (y i) (p l)))).ne_zero⟩
variable (A : auxiliary_data_transcendence_bounded_freeness D.I) {N : ℕ}
abbrev matrix_block_diagonal_support (N : ℕ) := (Σ a, Fin (A.r a)) ⊕ Option (Bool × Fin N)
def ψ (a : Fin 2) (z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) (l : Fin (A.r a)) : dual_algebraic_closure_Q := eval z (A.P a l)
variable {A}
def adjugate_matrix_from_b (b : matrix_block_diagonal_support A N → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) (a : Fin 2) : Matrix (Fin (A.r a)) (Fin (A.r a)) dual_algebraic_closure_Q := of fun i => ψ A a (b (.inl ⟨a, i⟩))
def adjugate_times_eval (b : matrix_block_diagonal_support A N → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) (a : Fin 2) (t : Option (Bool × Fin N)) : Fin (A.r a) → dual_algebraic_closure_Q := (adjugate_matrix_from_b b a)ᵀ.adjugate *ᵥ ψ A a (b (.inr t))
theorem det_equals_adjugate_entry (b : matrix_block_diagonal_support A N → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) (a i t) : (of fun l => ψ A a (b (if l = i then .inr t else .inl ⟨a, l⟩))).det = adjugate_times_eval b a t i := by
  rw [adjugate_times_eval, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
  exact congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [adjugate_matrix_from_b, updateRow_apply, e])
structure good_data_structure_homogeneous_approximation_4 (m : Fin N → tangent_space_structure M dual_algebraic_closure_Q) (b : matrix_block_diagonal_support A N → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) : Prop where
  fr : ∀ a, (adjugate_matrix_from_b b a)ᵀ.adjugate.det ≠ 0
  adjugate_times_eval : ∀ a t i, adjugate_times_eval b a t i ≠ 0
  im : ∀ s, b (.inr (some (true, s))) = primrec_fst_of_tuple D.F (b (.inr (some (false, s)))) ∧ D.I ≤ witt_ideal dual_algebraic_closure_Q (b (.inr (some (false, s))))
  eval_composed_with_w_nonzero : (of fun s l => eval (b (.inr (some (false, s)))) (m l)).det ≠ 0
theorem main_existence_theorem_homogeneous_approximation_4 {G G' j : ℕ} {m : Fin N → tangent_space_structure M dual_algebraic_closure_Q} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin N → dual_algebraic_closure_Q, ∑ l, C (a l) * m l ∈ D.I → a = 0)
    (ok : D.density_condition_good_points_density k G) (le : A.e + A.r 0 + A.r 1 ≤ j) (o : D.exists_nonvanishing_homogeneous g H) (l : e + (g + j * (j + 2) + δ * (g + j * (j + 2))) ≤ G)
    (l' : δ * G' ≤ G) :
    ∃ b : matrix_block_diagonal_support A N → affine_space_over_algebraic_closure_polynomial_degree_height_tower M, good_data_structure_homogeneous_approximation_4 m b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : dual_algebraic_closure_Q, c • b t ∈ D.P G' := by
  have and_of_pred := D.P_monotone_decreasing ((Nat.le_mul_of_pos_left G' (two_pos.trans_le D.two)).trans l')
  have iA : ∀ a (c : Fin (A.r a) → dual_algebraic_closure_Q), ∑ l, C (c l) * A.P a l ∈ D.I → c = 0 := fun a c q => _root_.funext
    (Fintype.linearIndependent_iff.1 (A.ind a) c (Eq.trans (by
      simp only [C_mul', ← Ideal.Quotient.mkₐ_eq_mk dual_algebraic_closure_Q, map_sum, map_smul]) (Ideal.Quotient.eq_zero_iff_mem.2 q)))
  have := A.ne
  have := Nat.le_mul_of_pos_left (j + 2) (show 0 < j by omega)
  choose y parameter_y_at_least_one y2 using fun a => extend_derivations_to_adjoin (A.hom a) (iA a) ok.dense o (by omega)
  have f : ∀ a, (of fun i => ψ A a (y a i))ᵀ.adjugate.det ≠ 0 := fun a => by
    rw [det_adjugate, det_transpose]; exact pow_ne_zero _ (y2 a)
  have one_le_I1 := monotone_in_first_arg_homogeneous_approximation_4 (add_mul_homogeneous_approximation_4 o (finite_product_homogeneous_approximation_4 (g := j + 2) (H := fun t : Σ a, Fin (A.r a) =>
    ∑ l, C ((of fun i => ψ A t.1 (y t.1 i))ᵀ.adjugate t.2 l) * A.P t.1 l) fun t => ⟨fun q => f t.1 (det_eq_zero_of_row_eq_zero t.2
      (congrFun (iA _ _ q))), _, by omega, .sum _ _ _ fun l _ => (A.hom t.1 l).C_mul _⟩)) (g' := g + j * (j + 2))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp; omega)) _)
  obtain ⟨x, x1, C0prime_lower_bound⟩ := ok.dense _ (monotone_in_first_arg_homogeneous_approximation_4 one_le_I1 (by omega))
  obtain ⟨z, term_one_x, total_scale⟩ := extend_derivations_to_adjoin h i ok.dense (add_mul_homogeneous_approximation_4 one_le_I1 (delta_mul_preserves_relation one_le_I1)) l
  let w : Option (Bool × Fin N) → affine_space_over_algebraic_closure_polynomial_degree_height_tower M := fun t => t.elim x fun t => cond t.1 (primrec_fst_of_tuple D.F (z t.2)) (z t.2)
  have period_matrix_col0 : ∀ t, eval (w t) _ ≠ 0 ∧ ∃ c : dual_algebraic_closure_Q, c • w t ∈ D.P G' := Option.forall.2 ⟨⟨C0prime_lower_bound, 1, (one_smul dual_algebraic_closure_Q x).symm ▸ and_of_pred x1⟩, Prod.forall.2
    (Bool.forall_bool.2 ⟨fun s => ⟨left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (term_one_x s).2), 1, (one_smul dual_algebraic_closure_Q (z s)).symm ▸ and_of_pred (term_one_x s).1⟩,
      fun s => ⟨(eval_bind_one_eq_compose _).symm.trans_ne (right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (term_one_x s).2)), ok.next (D.P_monotone_decreasing l' (term_one_x s).1)⟩⟩)⟩
  simp only [map_mul, map_prod, map_sum, eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at period_matrix_col0
  exact ⟨Sum.elim (fun t => y t.1 t.2) w, ⟨f, fun a t i => (period_matrix_col0 t).1.2 ⟨a, i⟩ (Finset.mem_univ _), fun s => ⟨rfl, (term_one_x s).1.2.1⟩, total_scale⟩,
    Sum.forall.2 ⟨fun t => ⟨(parameter_y_at_least_one _ _).2, 1, (one_smul dual_algebraic_closure_Q (y t.1 t.2)).symm ▸ and_of_pred (parameter_y_at_least_one _ _).1⟩, fun t => ⟨(period_matrix_col0 t).1.1, (period_matrix_col0 t).2⟩⟩⟩
theorem parametrized_family_existence {j n G' : ℕ} {Θ : ℝ} (K : bounded_matrix_structure D j n G' Θ) {B : Type} [Fintype B] [Nonempty B] {Q : (B → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) → Prop}
    (h : ∀ H, D.exists_nonvanishing_homogeneous (card B ^ n * G') H → ∃ b, Q b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : dual_algebraic_closure_Q, c • b t ∈ D.P G') (l : ℕ) (u : l ≤ n) :
    ∃ b : Fin l → B → affine_space_over_algebraic_closure_polynomial_degree_height_tower M, (∀ i, Q (b i)) ∧ ∀ s : Fin l → B, K.full_data_transcendence_bounded_freeness l fun i => b i (s i) := by
  classical
  induction l with
  | zero => exact ⟨Fin.elim0, (·.elim0), fun s => (congrArg (K.full_data_transcendence_bounded_freeness 0) (Subsingleton.elim _ _)).mp K.nil⟩
  | succ l ih =>
    obtain ⟨b, q, p⟩ := ih (Nat.le_of_succ_le u)
    choose H o v using fun s => K.snoc l u _ (p s)
    obtain ⟨b', q', p'⟩ := h _ (monotone_in_first_arg_homogeneous_approximation_4 (finite_product_homogeneous_approximation_4 o) (Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_succ_le u))))
    refine ⟨Fin.snoc b b', Fin.lastCases (by simpa using q') (by simpa using q), fun s => ?_⟩
    obtain ⟨z, c, m⟩ := p' (s (.last l))
    have c0 : c ≠ 0 := fun t => m.1 (by rw [t, zero_smul])
    obtain ⟨e, -, d⟩ := (o (Fin.init s)).2
    rw [map_prod] at z
    convert K.smul _ _ (Fin.snoc 1 c⁻¹) (Fin.lastCases (by simpa using c0) (by simp)) (v _ _ m ((small_height_approximation.eval_homogeneous_scaling_integral_nullstellensatz d c _).trans_ne
      (mul_ne_zero (pow_ne_zero _ c0) (Finset.prod_ne_zero_iff.1 z _ (Finset.mem_univ _))))) using 2 with i
    induction i using Fin.lastCases <;> simp [c0, Fin.init]
theorem sum_adjugate_product_bound (det : hypothesis_a) {j n G' : ℕ} {Θ : ℝ} (K : bounded_matrix_structure D j n G' Θ) (t0 : 0 ≤ Θ) {m : Fin N → tangent_space_structure M dual_algebraic_closure_Q} {b : Fin n → matrix_block_diagonal_support K.A N → affine_space_over_algebraic_closure_polynomial_degree_height_tower M}
    (q : ∀ l, good_data_structure_homogeneous_approximation_4 m (b l)) (p : ∀ s : Fin n → _, K.full_data_transcendence_bounded_freeness n fun l => b l (s l)) (a t i i') :
    ∑ l, weighted_sum_sieve_parameters_and_approximation ![adjugate_times_eval (b l) a t i * adjugate_times_eval (b l) a none i', adjugate_times_eval (b l) a none i * adjugate_times_eval (b l) a t i'] ≤ 2 * j * (Θ + n * j) := by
  let ν : Fin 2 × Fin (K.A.r a) → matrix_block_diagonal_support K.A N := fun u => if u = (0, i) then .inr t else if u = (1, i') then .inr none else .inl ⟨a, u.2⟩
  have e : ∀ k, ν (0, k) = (if k = i then .inr t else .inl ⟨a, k⟩) ∧ ν (1, k) = (if k = i' then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (0, k)) = (if k = i then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (1, k)) = if k = i' then .inr t else .inl ⟨a, k⟩ := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i' <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det _ n (K.C a) (fun l u => ψ K.A a (b l (ν u))) (fun _ => Equiv.swap (0, i) (1, i')) Θ (K.det a) (fun l => by
    simp only [Fin.forall_fin_two, e, det_equals_adjugate_entry]
    exact ⟨⟨(q l).adjugate_times_eval _ _ _, (q l).adjugate_times_eval _ _ _⟩, (q l).adjugate_times_eval _ _ _, (q l).adjugate_times_eval _ _ _⟩) t0 fun u => K.ht _ (p fun l => ν (u l)) a
  simp only [Fin.prod_univ_two, e, det_equals_adjugate_entry] at this
  have r : (K.A.r a : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by have := K.le; omega) a)
  exact this.trans (by gcongr)
theorem approximation_from_matrix_structure_homogeneous_approximation_4 (det : hypothesis_a) : compatible_complex_real_algebra_structure := fun M κ δ D k G ok j n G' Θ mul_decompose_succ n0 hG t0 K => by
  classical
  obtain ⟨N, m, m1, rho_inv_mul_eq_one, implication_chain_14⟩ := small_height_approximation.integrality_gluing D.I (T 10 j)
  have := ok.le
  have le := K.le
  have hN : N ≤ T 13 j := (homogeneous_independent_count_bound m1 rho_inv_mul_eq_one).trans (T_inequality_via_sum_indices 3 10 (((Le.le_of_le_R le_rfl).add Le.le_of_le_default).pow ((Le.le_of_le_R (T_lower_bound_via_x 10)).add Le.le_of_le_default)))
  obtain ⟨b, q, p⟩ := parametrized_family_existence K (B := matrix_block_diagonal_support K.A N) (fun H o => main_existence_theorem_homogeneous_approximation_4 m1 rho_inv_mul_eq_one ok le o (le_trans (by
    have c : Le 7 (T 13 (j + n + G')) (card (matrix_block_diagonal_support K.A N) ^ n * G' + j * (j + 2)) := ((((Le.le_of_le_R (T_lower_bound_via_x 13 (a := j))).add ((Le.mul Le.le_of_le_default
      (Le.le_of_le_R (T_monotone_in_both_args hN))).add Le.le_of_le_default)).Le_antitone (b := j + (2 * N + 1)) (by simp; omega)).pow (.le_of_le_R (T_lower_bound_via_x 13))).mul (.le_of_le_R (T_lower_bound_via_x 13))
        |>.add ((Le.le_of_le_R (T_lower_bound_via_x 13)).mul ((Le.le_of_le_R (T_lower_bound_via_x 13)).add Le.le_of_le_default))
    exact T_inequality_via_sum_indices 10 13 ((Le.le_of_le_R (T_monotone_in_both_args le_rfl)).add ((c.mono (k := 8)).add ((Le.le_of_le_R (T_lower_bound_via_x 13)).mul c)))) hG)
      (le_trans (T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (T_lower_bound_via_x 0)).mul (Le.le_of_le_R (T_lower_bound_via_x 0)))) hG)) n le_rfl
  let S := fun l (u : Fin 2 × Bool × Fin N) => ∑ i, ∑ i', weighted_sum_sieve_parameters_and_approximation ![adjugate_times_eval (b l) u.1 (some u.2) i * adjugate_times_eval (b l) u.1 none i',
    adjugate_times_eval (b l) u.1 none i * adjugate_times_eval (b l) u.1 (some u.2) i']
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨l, -, s⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun l => ∑ u, S l u)
      (g := fun _ => (T 20 j : ℕ) * (Θ / n + 1)) (by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (j * (j * (2 * j * (Θ + n * j)))) fun u _ => ?_).trans ?_
    · have r : (K.A.r u.1 : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by omega) _)
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_comm.trans_le (Finset.sum_le_card_nsmul _ _ _ fun i' _ =>
        sum_adjugate_product_bound det K t0 q p _ _ i i')).trans ?_
      simp only [Finset.card_fin, nsmul_eq_mul]
      gcongr
    · have a : Le 0 (T 13 j) j := .le_of_le_R (T_lower_bound_via_x 13)
      have c : ((4 * N * (j * (j * (2 * j * (j + 1)))) : ℕ) : ℝ) ≤ (T 20 j : ℕ) := Nat.cast_le.2 (T_inequality_via_sum_indices 5 13 ((Le.mul Le.le_of_le_default (.le_of_le_R hN)).mul
        ((a.mono (k := 3)).mul ((a.mono (k := 2)).mul ((Le.mul Le.le_of_le_default a).mul (a.add Le.le_of_le_default))))))
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm (n : ℝ), mul_add (n : ℝ), mul_div_cancel₀ _ n1.ne']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c (by positivity))
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      have : 0 ≤ (N : ℝ) * j * j * j * (j * Θ + n) := by positivity
      nlinarith)
  refine ⟨K.A, fun a => diagonal (fun i => (adjugate_times_eval (b l) a none i)⁻¹) * (adjugate_matrix_from_b (b l) a)ᵀ.adjugate, Finset.univ.image fun s =>
    b l (.inr (some (false, s))), le, Finset.card_image_le.trans ((Finset.card_fin N).trans_le (T_monotone_in_both_args hN)), fun a => ?_, fun H o => ?_,
      Finset.forall_mem_image.2 fun t _ => ⟨((q l).im t).2, fun a z h => ?_⟩⟩
  · rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((q l).adjugate_times_eval _ _ _)) ((q l).fr a)
  · by_contra! c
    obtain ⟨x, x1, -⟩ := ok.dense H (monotone_in_first_arg_homogeneous_approximation_4 o ((T_monotone_in_both_args le_rfl).trans hG))
    obtain ⟨i, C0prime_lower_bound⟩ := Function.ne_iff.1 x1.1
    obtain ⟨e, e1, e2⟩ := o.2
    obtain ⟨a, w⟩ := implication_chain_14 _ (Nat.sub_add_cancel e1 ▸ (isHomogeneous_X_pow i (T 10 j - e)).mul e2)
    obtain rfl := eq_zero_of_mulVec_eq_zero (q l).eval_composed_with_w_nonzero (v := a) (_root_.funext fun t => by
      simpa [c _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)), witt_ideal, mulVec, dotProduct, mul_comm, aeval_eq_eval] using ((q l).im t).2 w)
    refine (D.prime.mem_or_mem (by simpa using w)).elim (fun h => C0prime_lower_bound ?_) o.1
    simpa [witt_ideal] using x1.2.1 (D.prime.mem_of_pow_mem _ h)
  · obtain ⟨β, rfl⟩ : ∃ β, z = b l (.inr (some (β, t))) := h.elim (⟨false, ·⟩) fun h => ⟨true, h.trans ((q l).im t).1.symm⟩
    rw [← mulVec_mulVec]
    exact ((congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext (mulVec_diagonal _ _))).trans_le (ratio_le_sum_cross ((q l).adjugate_times_eval a none) ((q l).adjugate_times_eval a (some (β, t))))).trans
      ((Finset.single_le_sum (f := S l) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_log_height_nonneg _)
        (Finset.mem_univ (a, β, t))).trans s)
end
end effective_nullstellensatz_2.compatible_ring_hom_pair
