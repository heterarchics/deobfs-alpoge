import Mathlib
import Proofs.transcendence_degree_derivations
import Proofs.transcendence_degree_bound_3
import Proofs.complex_transcendence_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

open abc_analytic_foundation MvPolynomial Finset

noncomputable section

namespace R

theorem relation_order_uniqueness {N N' : ℕ} {x y : ℂ} (h : j_related_by_hecke N x y) (h' : j_related_by_hecke N' x y) (c : ¬ is_algebraic_conjugate x) : N ≤ N' := by
  have hN := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.quadratic_form_N_positive h
  obtain ⟨τ, τ', e, rfl, rfl⟩ := h
  obtain ⟨g, -, d, p, m⟩ := abc_analytic_foundation.J.smith_normal_form_main_result_c N' τ τ' τ.im_pos τ'.im_pos (by simpa [abc_analytic_foundation.upper_half_part] using h')
  rw [e] at m
  have a : g 1 0 = 0 := by_contra fun a => c ⟨τ, N * g 1 0, N * g 1 1 - g 0 0, -g 0 1,
    mul_ne_zero (by exact_mod_cast hN.ne') a, by push_cast; linear_combination -m, rfl⟩
  rw [a, Int.cast_zero] at m
  have b : g 0 0 = N * g 1 1 := by_contra fun b => c ⟨τ, g 0 0 - N * g 1 1, g 0 1, 0, sub_ne_zero.2 b,
    by push_cast; linear_combination (τ : ℂ) * m, rfl⟩
  rw [Matrix.det_fin_two, a, b] at d p
  have : 0 < g 1 1 * g 1 1 := mul_self_pos.2 fun z => by simp [z] at p
  zify
  nlinarith

theorem relation_preserves_algebraicity {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {N : ℕ} {x y : ℂ} (h : j_related_by_hecke N x y)
    (a : IsAlgebraic L x) : IsAlgebraic L y :=
  (ideal_geometry_conjectures.Z.height_bound_implication_chain.is_algebraic_of_subfield _ (algebraicClosure L ℂ) (fun _ hz =>
    (Subfield.closure_le (t := (algebraicClosure L ℂ).toSubfield)).2 (Set.union_subset (by
      rintro _ ⟨c, rfl⟩
      exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).tower_top L))
      (Set.singleton_subset_iff.2 (mem_algebraicClosure_iff.2 a))) hz) (ideal_geometry_conjectures.Z.complex_endomorphism_extension.hecke_relation_implies_algebraicity_instance N x y h)).restrictScalars L

theorem derivation_kernel_is_alg_closed {k : Type} [Field k] [Algebra k ℂ] (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), (∀ z, z ∈ C ↔ D z = 0) ∧ ⇑D' = ⇑D ∧
      (∀ z : ℂ, IsAlgebraic C z → z ∈ C) ∧ IsAlgClosed C := by
  let S : Subfield ℂ :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      add_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      one_mem' := D.map_one_eq_zero
      zero_mem' := D.map_zero
      neg_mem' := fun {a} (x : D a = 0) => show D _ = 0 by simp [x]
      inv_mem' := fun a (x : D a = 0) => show D _ = 0 by simp [D.leibniz_inv, x] }
  obtain ⟨C, hC⟩ : ∃ C : IntermediateField ℚ ℂ, ∀ z, z ∈ C ↔ D z = 0 :=
    ⟨S.toIntermediateField fun q => SubfieldClass.ratCast_mem S q, fun _ => Iff.rfl⟩
  let D' : Derivation C ℂ ℂ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by simp [(hC _).1 c.2]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have cl : ∀ z : ℂ, IsAlgebraic C z → z ∈ C := fun z h => by
    have := D'.comp_aeval_eq z (minpoly C z)
    rw [minpoly.aeval, map_zero] at this
    exact (hC z).2 ((smul_eq_zero.1 this.symm).resolve_left
      ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval C z)))
  refine ⟨C, D', hC, rfl, cl, .of_exists_root _ fun p _ i => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p i.degree_pos.ne'
  refine ⟨⟨z, cl z ⟨p, i.ne_zero, hz⟩⟩, (map_eq_zero (algebraMap C ℂ)).1 ?_⟩
  exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ p).symm.trans hz

theorem aeval_inclusion_invariant {K L : IntermediateField ℚ ℂ} (h : K ≤ L) {σ : Type} (y : σ → ℂ) (G : MvPolynomial σ K) :
    aeval y (map (IntermediateField.inclusion h).toRingHom G) = aeval y G := by
  rw [aeval_def, eval₂_map]
  rfl

theorem algebraic_closure_restricted (K : IntermediateField ℚ ℂ) [Countable K] : ∃ k : IntermediateField ℚ ℂ, Countable k ∧ K ≤ k ∧
    algebraicClosure ℚ ℂ ≤ k ∧ (∀ z : ℂ, z ∈ k ↔ IsAlgebraic K z) ∧ ∀ z : ℂ, IsAlgebraic k z → IsAlgebraic K z :=
  ⟨(algebraicClosure K ℂ).restrictScalars ℚ, Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (algebraicClosure K ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl)),
    fun z h => (algebraicClosure K ℂ).algebraMap_mem ⟨z, h⟩,
    fun _ h => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).tower_top K), fun _ => mem_algebraicClosure_iff,
    fun z (h : IsAlgebraic (algebraicClosure K ℂ) z) => h.restrictScalars K⟩

theorem uniform_degree_two {C : Type} [Field C] [Algebra C ℂ] {t : Fin 2 → ℂ} (w : ℂ) (h : ∀ i, t i ∈ transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.algebraic_closure_adjoin C {w}) :
    ¬ AlgebraicIndependent C t := fun a => by
  simpa using (transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.independent_subset_lower_bound_trans_degree t id a).trans (transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.trans_degree_bound_by_spanning t (fun _ : Unit => w) (by simpa using h))

theorem tag_of (rat : homomorphism_height_bound) (log : godel_class_exists) (phi : pairwise_relation_polynomial) (K : IntermediateField ℚ ℂ) [Countable K] {x : Fin 2 → ℂ}
    (tr : Transcendental K (x 0)) {N : ℕ} (h : j_related_by_hecke N (x 0) (x 1)) {G : MvPolynomial (Fin 2) K} (germ_at_zero : G ≠ 0)
    (z : aeval x G = 0) : N ≤ G.totalDegree := by
  obtain ⟨k, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_five_eq_inv, pair_four_eq_neg⟩ := algebraic_closure_restricted K
  have sc_inv_lam_pow_c : ∀ i, ∃ N, j_related_by_hecke N (x i) (x 0) := Fin.forall_fin_two.2
    ⟨⟨1, ideal_geometry_conjectures.Z.height_bound_implication_chain.hecke_j_relation_base_case _⟩, N, abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ h⟩
  obtain ⟨D, t, P, Q, R, w, a, g, e, hD⟩ := log 2 k x ∅ {0} {0} ⟨nat_index_eq, pair_three_eq_mul,
    fun i => iff_of_false (notMem_empty i) fun b => (sc_inv_lam_pow_c i).elim fun _ c => tr (relation_preserves_algebraicity c (pair_four_eq_neg _ b)), subset_rfl,
    singleton_nonempty _, algebraicIndependent_unique_type_iff.2 (mt (pair_four_eq_neg _) tr),
    fun i => (sc_inv_lam_pow_c i).elim fun _ c => relation_preserves_algebraicity (abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ c)
      (isAlgebraic_algebraMap (⟨x 0, IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem x (by simp))⟩ :
        IntermediateField.adjoin k (x '' (({0} : Finset (Fin 2)) : Set (Fin 2))))),
    fun i _ => ⟨0, mem_singleton_self _, sc_inv_lam_pow_c i⟩⟩
  obtain ⟨C, D', c1, c2, -⟩ := derivation_kernel_is_alg_closed D
  have W_c1_eq_M1_c : k ≤ C := fun u hu => (c1 u).2 (D.map_algebraMap ⟨u, hu⟩)
  obtain ⟨H, H1, H0⟩ : ∃ H : MvPolynomial (Fin 2) C, aeval t H = 0 ∧ H ≠ 0 := by
    have := mt algebraicIndependent_iff.2 (uniform_degree_two (C := C) (t := t) (w none) fun i => by
      obtain ⟨-, -, b, c⟩ := hD i
      obtain ⟨c, d, f⟩ := c (notMem_empty i)
      rw [show a i = none from Option.eq_none_iff_forall_ne_some.2 fun b u => by simpa using c b u] at d f
      have u : ∀ e, g i e ∈ transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.algebraic_closure_adjoin C {w none} := fun e => IntermediateField.algebraMap_mem _ (⟨g i e, (c1 _).2 (b e)⟩ : C)
      have v : w none ∈ transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.algebraic_closure_adjoin C {w none} := transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.subset_algebraic_closure_adjoin _ rfl
      exact transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.division_closure_in_K (add_mem (mul_mem (u 0) v) (u 1)) (add_mem (mul_mem (u 2) v) (u 3)) d f)
    push Not at this
    exact this
  obtain ⟨N', n1, real_combined_power_bound⟩ := rat C D' t P Q R H (map (IntermediateField.inclusion (pair_two_eq_add.trans W_c1_eq_M1_c)).toRingHom G)
    (fun i => c2 ▸ ⟨mt (hD i).2.1.1 (notMem_empty i), (hD i).1⟩) H0
    ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 germ_at_zero) H1
    ((aeval_inclusion_invariant _ _ G).trans ((aeval_inclusion_invariant pair_two_eq_add _ G).symm.trans ((e _).2 ((aeval_inclusion_invariant pair_two_eq_add _ G).trans z))))
  obtain ⟨Φ, -, f⟩ := phi N' (abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.quadratic_form_N_positive real_combined_power_bound)
  have v : ∀ y : Fin 2 → ℂ, aeval y (map (algebraMap ℚ k) Φ) = 0 ↔ j_related_by_hecke N' (y 0) (y 1) := fun y => by
    rw [aeval_map_algebraMap, ← f, show ![y 0, y 1] = y from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  exact (relation_order_uniqueness h ((v x).1 ((e _).1 ((v _).2 real_combined_power_bound))) fun c => tr ((pair_five_eq_inv _).1 (pair_three_eq_mul (ideal_geometry_conjectures.Z.height_bound_implication_chain.transcendental_implies_not_algebraic c)))).trans
    (n1.trans (Finset.sup_mono (support_map_subset _ _)))

theorem relation_degree_bound_general (rat : homomorphism_height_bound) (log : godel_class_exists) (phi : pairwise_relation_polynomial) (K : IntermediateField ℚ ℂ) [Countable K] {ι : Type} {δ : ℕ} {ξ : ι → ℂ}
    (h1 : 1 ≤ δ) (c : ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ clifford_algebra_relations K δ ξ S) {i a : ι}
    (tr : Transcendental K (ξ i)) {N : ℕ} (h : j_related_by_hecke N (ξ i) (ξ a)) : N ≤ δ := by
  classical
  obtain rfl | ne := eq_or_ne i a
  · exact (relation_order_uniqueness h (ideal_geometry_conjectures.Z.height_bound_implication_chain.hecke_j_relation_base_case _) fun c => tr
      ((mem_algebraicClosure_iff.1 (ideal_geometry_conjectures.Z.height_bound_implication_chain.transcendental_implies_not_algebraic c)).tower_top K)).trans h1
  have hf : Function.Injective ![i, a] := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [ne, ne.symm]
  have v : ξ i ∈ transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.algebraic_closure_adjoin K {ξ i} := transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.subset_algebraic_closure_adjoin _ rfl
  obtain ⟨G, g1, g2, -, eta2_over_eta3_cubed⟩ := (predicate_reindex_iff hf).1 ((c (univ.image ![i, a])).resolve_left fun b =>
    uniform_degree_two (t := ξ ∘ ![i, a]) (ξ i) (Fin.forall_fin_two.2 ⟨v, transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.mem_algebraic_closure_adjoin_iff.2 (relation_preserves_algebraicity h (transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds.mem_algebraic_closure_adjoin_iff.1 v))⟩)
      (b.comp (fun j => ⟨_, mem_image_of_mem _ (mem_univ j)⟩) fun _ _ e => hf (congrArg (·.1) e)))
  exact (tag_of rat log phi K (x := ξ ∘ ![i, a]) tr h g1 eta2_over_eta3_cubed).trans g2

end R

end

end transcendence_approximation_main
