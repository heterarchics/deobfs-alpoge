import Proofs.homogeneous_linear_forms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
open Projectivization (mk)
theorem split {G : hermitian_complex_structure dual_algebraic_closure_Q 1} {d : ℕ} (h : G.IsHomogeneous (1 + d)) :
    ∃ t ≠ 0, ∃ G' : hermitian_complex_structure dual_algebraic_closure_Q 1, G'.IsHomogeneous d ∧ G = linear_map_preserves_reduction t * G' := by
  have e := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have l := aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) fun i => by fin_cases i <;> simp
  generalize aeval (![Polynomial.X, 1] : Fin 2 → Polynomial dual_algebraic_closure_Q) G = p at e l
  by_cases k : p.natDegree ≤ d
  · refine ⟨![-1, 0], by simp, _, p.isHomogeneous_homogenize, ?_⟩
    rw [← e, ← one_mul p, Polynomial.homogenize_mul _ _ (by simp) k, one_mul]; simp [linear_map_preserves_reduction]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q0 : q ≠ 0 := by rintro rfl; simp at k
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' q0, Polynomial.natDegree_X_sub_C] at l
    refine ⟨![r, 1], by simp, _, q.isHomogeneous_homogenize, ?_⟩
    rw [← e, Polynomial.homogenize_mul _ _ (by simp) (by omega)]; simp [linear_map_preserves_reduction]
theorem int_matrix_to_real_approximation_roots_threshold (d : ℕ) : ∀ {G : hermitian_complex_structure dual_algebraic_closure_Q 1}, G.IsHomogeneous d → G ≠ 0 → ∃ T : Finset poly_q, (∀ a, a ∈ T ↔ eval a.rep G = 0) ∧
    T.card ≤ d ∧ (0 < d → T.Nonempty) ∧ ((∀ a ∈ T, ¬ singular_point_of_G G a.rep) → T.card = d) := by
  induction d with
  | zero =>
    intro G h n
    obtain ⟨c, rfl⟩ : ∃ c, G = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (h.totalDegree n)⟩
    exact ⟨∅, fun a => by simpa using n, le_rfl, fun h => h.false.elim, fun _ => rfl⟩
  | succ d ih =>
    intro G h n
    obtain ⟨t, t0, G', h', rfl⟩ := split (add_comm d 1 ▸ h)
    obtain ⟨T, a, b, -, c⟩ := ih h' (right_ne_zero_of_mul n)
    have e : ∀ x : poly_q, eval x.rep (linear_map_preserves_reduction t) = 0 ↔ x = mk dual_algebraic_closure_Q t t0 := fun x => by rw [int_matrix_intertwining_iff t0 x.rep_nonzero, x.mk_rep]
    refine ⟨insert (mk dual_algebraic_closure_Q t t0) T, fun x => by rw [Finset.mem_insert, map_mul, mul_eq_zero, a, e],
      (Finset.card_insert_le _ _).trans (by omega), fun _ => Finset.insert_nonempty _ _, fun k => ?_⟩
    rw [Finset.card_insert_of_notMem fun m => k _ (Finset.mem_insert_self _ _) (from_blocks_mul.2 (.inr (.inr ⟨(e _).2 rfl, (a _).1 m⟩))),
      c fun x m y => k x (Finset.mem_insert_of_mem m) (from_blocks_mul.2 (.inr (.inl y)))]
variable {e : ℕ} (Ψ : height_chain_conjectures.homogeneous_injective_system dual_algebraic_closure_Q 1 e)
def map_subst_x (a : poly_q) : poly_q := mk dual_algebraic_closure_Q _ (Ψ.eval_map_nonzero a.rep_nonzero)
theorem inverse_map_scalar_relation (a : poly_q) : ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ (map_subst_x Ψ a).rep = c • Ψ.H_det_one a.rep :=
  let ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep dual_algebraic_closure_Q _ (Ψ.eval_map_nonzero a.rep_nonzero)
  ⟨c, c.ne_zero, h.symm⟩
structure fiber_structure (g : poly_q → poly_q) (e : ℕ) (small_height_approximation : Finset poly_q) (finite_cover_structure : poly_q → Finset poly_q) : Prop where
  cr : small_height_approximation.card ≤ 2 * e
  mem : ∀ a b, a ∈ finite_cover_structure b ↔ g a = b
  le : ∀ b, (finite_cover_structure b).card ≤ e
  ne : ∀ b, (finite_cover_structure b).Nonempty
  eq : ∀ b ∉ small_height_approximation.image g, (finite_cover_structure b).card = e
theorem span_single (e0 : 0 < e) : ∃ small_height_approximation finite_cover_structure, fiber_structure (map_subst_x Ψ) e small_height_approximation finite_cover_structure ∧ ∀ (G : hermitian_complex_structure dual_algebraic_closure_Q 1) d, G.IsHomogeneous d → ∀ a,
    (singular_point_of_G G (map_subst_x Ψ a).rep → singular_point_of_G (bind₁ Ψ.F G) a.rep) ∧ (a ∉ small_height_approximation → singular_point_of_G (bind₁ Ψ.F G) a.rep → singular_point_of_G G (map_subst_x Ψ a).rep) := by
  obtain ⟨small_height_approximation, c1, c2, -⟩ := int_matrix_to_real_approximation_roots_threshold _ (toD Ψ e0).jacobian_is_homogeneous (toD Ψ e0).nonzero_charzero
  have k : ∀ (G : hermitian_complex_structure dual_algebraic_closure_Q 1) d, G.IsHomogeneous d → ∀ a,
      (singular_point_of_G G (map_subst_x Ψ a).rep → singular_point_of_G (bind₁ Ψ.F G) a.rep) ∧ (a ∉ small_height_approximation → singular_point_of_G (bind₁ Ψ.F G) a.rep → singular_point_of_G G (map_subst_x Ψ a).rep) := by
    intro G d h a
    obtain ⟨c, c0, e⟩ := inverse_map_scalar_relation Ψ a
    have p : ∀ j, eval a.rep (pderiv j (bind₁ Ψ.F G)) =
        ∑ i, eval (Ψ.H_det_one a.rep) (pderiv i G) * eval a.rep (pderiv j (Ψ.F i)) := fun j => by
      refine (congrArg _ ((toD Ψ e0).pderiv_pull G j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (Ψ.eval_bind_composition_homogeneous_system_evaluation _ _))
    rw [e, vanishing_invariant_under_scaling h c0]
    simp only [singular_point_of_G, p, Ψ.eval_bind_composition_homogeneous_system_evaluation]
    refine ⟨fun x => ⟨x.1, fun j => by simp [x.2]⟩, fun n x => ⟨x.1, congrFun (eq_zero_of_vecMul_eq_zero
      (M := of fun i j => eval a.rep (pderiv j (Ψ.F i))) (fun z => n ((c1 a).2 (.trans ?_ z))) (funext x.2))⟩⟩
    exact RingHom.map_det _ _
  choose finite_cover_structure f1 f2 pair_three_eq_not pair_four_eq_and using fun b : poly_q => int_matrix_to_real_approximation_roots_threshold _ ((linear_form_is_homogeneous_one_hilbert_function_linear_forms b.rep).aeval _ Ψ.hom) (Ψ.bind_nonzero e0 fun z =>
    linear_form_no_common_nonzero_root (u := 0) b.rep_nonzero (by simp [z, singular_point_of_G]))
  have m : ∀ a b, a ∈ finite_cover_structure b ↔ map_subst_x Ψ a = b := fun a b => (f1 b a).trans (by
    rw [show eval a.rep (aeval Ψ.F (linear_map_preserves_reduction b.rep)) = _ from Ψ.eval_bind_composition_homogeneous_system_evaluation _ _, int_matrix_intertwining_iff b.rep_nonzero (Ψ.eval_map_nonzero a.rep_nonzero), b.mk_rep]; rfl)
  exact ⟨small_height_approximation, finite_cover_structure, ⟨c2.trans (by simp [toD]), m, fun b => (f2 b).trans_eq (mul_one e), fun b => pair_three_eq_not b (by omega),
    fun b n => (pair_four_eq_and b fun a x y => linear_form_no_common_nonzero_root b.rep_nonzero ((k _ _ (linear_form_is_homogeneous_one_hilbert_function_linear_forms _) a).2
      (fun z => n (Finset.mem_image.2 ⟨a, z, (m a b).1 x⟩)) y)).trans (mul_one e)⟩, k⟩
theorem fiber_structure.N_j_criterion {g e small_height_approximation finite_cover_structure} (h : fiber_structure g e small_height_approximation finite_cover_structure) (T : Finset poly_q) : ∃ T' : Finset poly_q, e * T'.card ≤ T.card + e * (2 * e) ∧
    ∀ b, (∀ a, g a = b → a ∈ T) → b ∈ T' := by
  refine ⟨(T.image g).filter (fun b => b ∉ small_height_approximation.image g ∧ finite_cover_structure b ⊆ T) ∪ small_height_approximation.image g, (Nat.mul_le_mul_left _
    (Finset.card_union_le _ _)).trans ((mul_add _ _ _).trans_le (add_le_add ?_
      (Nat.mul_le_mul_left _ (Finset.card_image_le.trans h.cr)))), fun b k => ?_⟩
  · refine le_trans ?_ (Finset.card_le_card (s := ((T.image g).filter fun b => b ∉ small_height_approximation.image g ∧ finite_cover_structure b ⊆ T).biUnion finite_cover_structure)
      (Finset.biUnion_subset.2 fun b m => (Finset.mem_filter.1 m).2.2))
    rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun x y z => n (((h.mem _ _).1 y).symm.trans ((h.mem _ _).1 z)),
      Finset.sum_const_nat fun b m => h.eq b (Finset.mem_filter.1 m).2.1, mul_comm]
  · obtain ⟨a, m⟩ := h.ne b
    rw [h.mem] at m
    exact Finset.mem_union.2 (or_iff_not_imp_right.2 fun n => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, k a m, m⟩, n, fun x y => k x ((h.mem _ _).1 y)⟩)

end height_chain_conjectures.approximation_germ_main.U
