import Proofs.lie_algebra_killing_ring_hom

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.W
open Matrix Module almost_complex_lattice_automorphic.L
open Lie (Sub)
variable {n : ℕ} {L : structure_alt_jac n} {K F : Type} [Field K] [Field F] [CharZero K] {O : ValuationSubring K} {J : vec_2 n ℝ}

variable (L) in
abbrev perm_cond_apply (v : vec_2 n K) : theta_function_properties_trace_identities_and_valuation_bounds n K := LinearMap.ker ((dotProductBilin K K).flip (transpose_relation L K *ᵥ v))
theorem trivial_kernel_implies_zero_killing_form_and_lie_extension (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {v : vec_2 n K} (h : ⊤ ≤ perm_cond_apply L v) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (M_nonsingular left_kernel_of_one_minus_eps) (funext fun i => (single_one_dotProduct i _).symm.trans (h trivial))
omit [CharZero K] in
theorem dot_product_symmetry (x y : vec_2 n K) : x ⬝ᵥ transpose_relation L K *ᵥ y = y ⬝ᵥ transpose_relation L K *ᵥ x := by rw [ad_trace_bilinear_form, ad_trace_bilinear_form, trace_mul_comm]

theorem local_constancy_of_coordinates (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {U : theta_function_properties_trace_identities_and_valuation_bounds n K} (s : Sub L U) (u : ∀ x ∈ U, IsNilpotent (ad L K x)) {A : Set (vec_2 n K)}
    (hA : ∀ z ∈ A, ∀ x ∈ U, ad L K z *ᵥ x ∈ U) (f : ∀ h (N : theta_function_properties_trace_identities_and_valuation_bounds n K), (∀ z ∈ A, ∀ w ∈ (K ∙ h) ⊔ N, ad L K z *ᵥ w ∈ N) →
      ∃ h', h - h' ∈ N ∧ ∀ x ∈ U, ad L K h' *ᵥ x = 0) : U ≤ ⊥ := by
  obtain ⟨N, ⟨n1, shift_two, degree_triple, square_cubic_bound⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := (wellFounded_gt (α := theta_function_properties_trace_identities_and_valuation_bounds n K)).has_min {N | U ≤ N ∧ Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z ∈ A, ∀ x ∈ N, ad L K z *ᵥ x ∈ N} ⟨U, le_rfl, s, u, hA⟩
  obtain ⟨m, e⟩ := nilpotent_ad_implies_engel_range shift_two degree_triple
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := K) left_kernel_of_one_minus_eps
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := exists_normalizer_submodule L N
  have l1 : N ≤ Q := fun x a => (pm_identity x).2 (shift_two x a)
  have choice_q_H_pi_bound : N ≤ o Q := fun x a => (one_le_I_one _ x).2 fun z b => (ad_trace_bilinear_form _ _).trans (trace_zero_from_flag (fun k => (ad_action_span L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact ad_preserves_iterate ((pm_identity z).1 b) (fun _ _ => Submodule.mem_top) _ _ (ad_iterate_step_membership k x a v c))
  have m_divisible_by_three : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (one_le_I_one _ _).2 fun w c =>
    neg_eq_zero.1 ((ad_skew_orthogonality z w x).symm.trans ((one_le_I_one _ x).1 b _ (q_bracket_bound z a w c)))
  have choice_cp_log_q_bound : Q ⊓ o Q = N := ((le_inf l1 choice_q_H_pi_bound).eq_of_not_lt (max_bound_bounded_arithmetic_instances_3_2 _ ⟨n1.trans (le_inf l1 choice_q_H_pi_bound), fun x a z b =>
    ⟨q_bracket_bound x a.1 z b.1, m_divisible_by_three x a.1 z b.2⟩, fun x a => ad_nilpotent_from_orthogonality left_kernel_of_one_minus_eps ((pm_identity x).1 a.1) fun w c => (one_le_I_one _ x).1 a.2 w ((pm_identity w).2 c),
    fun z a x b => ⟨q_bracket_bound z ((pm_identity z).2 (square_cubic_bound z a)) x b.1, m_divisible_by_three z ((pm_identity z).2 (square_cubic_bound z a)) x b.2⟩⟩)).symm
  have le_H_plus_one_times_pi : ∀ k, (ad_action_span L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => choice_cp_log_q_bound.le ⟨(pm_identity v).2 fun x b => ad_antisymmetric_simultaneous_diagonalization_lie v x ▸ neg_mem (c (ad_iterate_step_membership k x b v a)),
        ad_iterate_antitone (fun x b => m_divisible_by_three x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := nilpotent_eigenspace_decomposition_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps (e N) (fun x a z b => (one_le_I_one _ z).1 (choice_q_H_pi_bound b) x (l1 a)) fun z c =>
    (pm_identity z).1 ((one_le_two_pow_nat Q).le ((one_le_I_one _ z).2 fun x a => c x (le_H_plus_one_times_pi m ((e _).trans_le bot_le) a)))
  have weight_equiv_negation : ∀ {i j : K} {y}, i + j ≠ 0 → ad L K h *ᵥ y = j • y → End.eigenspace (ad L K h).mulVecLin i ≤ perm_cond_apply L y :=
    fun {i j y} d b x a => by
      have := ad_skew_orthogonality (L := L) h x y
      rw [b, show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 a, mulVec_smul, dotProduct_smul, smul_dotProduct,
        eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero_iff_right d] at this
      exact this
  have up : ∀ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k ≤ N := fun k p => h2 ▸ le_iSup₂_of_le k p le_rfl
  have hN : N ≤ N.comap (ad L K h).mulVecLin := h2.trans_le (iSup₂_le fun k p x a =>
    (congrArg (· ∈ N) (End.mem_eigenspace_iff.1 a)).mpr (N.smul_mem _ (up k p a)))
  have hQ : Q ≤ N.comap (ad L K h).mulVecLin := (Q.eq_iSup_inf_genEigenspace (f := (ad L K h).mulVecLin) 1
    (q_bracket_bound h ((pm_identity h).2 hN)) (top_le_iff.1 (h1.ge.trans (iSup_le fun k => le_iSup_of_le (k : K) le_rfl)))).trans_le
      (iSup_le fun μ x a => by
        have b := End.mem_eigenspace_iff.1 a.2
        refine (congrArg (· ∈ N) b).mpr (by_contra fun d => d (trivial_kernel_implies_zero_killing_form_and_lie_extension left_kernel_of_one_minus_eps (v := x) (h1.ge.trans (iSup_le fun k => ?_)) ▸ by simp))
        obtain p | p := lt_or_ge 0 k
        · exact fun y c => (dot_product_symmetry y x).trans ((one_le_I_one _ y).1 (choice_q_H_pi_bound (up k p c)) x a.1)
        refine weight_equiv_negation (fun z => d ?_) b
        obtain rfl := neg_eq_of_add_eq_zero_right z
        exact p.eq_or_lt.elim (by simp [·]) fun p => N.smul_mem _ (up (-k) (neg_pos.2 p) (Int.cast_neg (R := K) k ▸ a.2)))
  have inj : ∀ x ∈ N, ad L K h *ᵥ x = 0 → x = 0 := fun x a b => trivial_kernel_implies_zero_killing_form_and_lie_extension left_kernel_of_one_minus_eps (h1.ge.trans (iSup_le fun k =>
    (eq_or_ne k 0).elim (fun z y c => (dot_product_symmetry y x).trans (h2.trans_le (iSup₂_le fun j p => weight_equiv_negation (by simpa [z] using p.ne')
      (End.mem_eigenspace_iff.1 c)) a)) fun z => weight_equiv_negation (j := 0) (by simpa using z) (b.trans (zero_smul K x).symm)))
  obtain ⟨h', a, b⟩ := f h N fun z a => show _ ≤ N.comap (ad L K z).mulVecLin from sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((congrArg (· ∈ N) (ad_antisymmetric_simultaneous_diagonalization_lie z h)).mpr (neg_mem (hQ ((pm_identity z).2 (square_cubic_bound z a))))))
      (square_cubic_bound z a)
  refine fun x p => e N ▸ m.rec (n1 p) fun k ih => ?_
  have le := ad_iterate_antitone shift_two (k + 1).zero_le
  obtain ⟨y, t⟩ := LinearMap.surjective_of_injective (f := (ad L K h).mulVecLin.restrict (ad_preserves_iterate hN hN (k + 1)))
    ((injective_iff_map_eq_zero _).2 fun y t => Subtype.ext (inj _ (le y.2) (congrArg Subtype.val t))) ⟨_, ad_iterate_step_membership k _ a x ih⟩
  refine sub_eq_zero.1 (inj _ (sub_mem (le y.2) (n1 p)) ?_) ▸ y.2
  rw [mulVec_sub, show ad L K h *ᵥ y.1 = _ from congrArg Subtype.val t]
  simp [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, b x p]

variable [CharZero F] {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O) {Z S U : theta_function_properties_trace_identities_and_valuation_bounds n K}
  (s : Sub L S) (h : is_killing_subalgebra L (truncated_composition_in_kernel φ hs S)) (it : Z ≤ Submodule.span K {z ∈ Z | monotone_predicate_le O z ∧ ∃ c, bounded_representation_data c (ad L K z)})
include hQ s h it
theorem volume_bound_measure (cast_vec_int_to_rat : ∀ a ∈ Z, commutes_with_all_tovs L a (Z ⊔ S)) {P Q : theta_function_properties_trace_identities_and_valuation_bounds n F} (l : Q ≤ P)
    (p : ∀ x ∈ (truncated_composition_in_kernel φ hs Z ∪ truncated_composition_in_kernel φ hs S : Set _), ∀ w ∈ P, ad L F x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ c : vec_2 n O, m - φ ∘ c ∈ Q ∧ commutes_with_all_tovs L (O.subtype ∘ c) (Z ⊔ S) := by
  obtain ⟨T, ⟨t1, t2, c, g⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := (wellFounded_gt (α := theta_function_properties_trace_identities_and_valuation_bounds n K)).has_min {T | S ≤ T ∧ T ≤ Z ⊔ S ∧ ∃ c : vec_2 n O,
      m - φ ∘ c ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ c) = 0} ⟨S, le_rfl, le_sup_right, by
    obtain ⟨z, integer_matrix_one, total_scale⟩ := h.killing_adjoint_decomposition l (fun x a => p x (.inr a)) a
    obtain ⟨c, rfl, e⟩ := lift s h integer_matrix_one
    exact ⟨c, total_scale, e⟩⟩
  refine ⟨c, g.1, fun b q => (ad_antisymmetric_simultaneous_diagonalization_lie _ b).trans (neg_eq_zero.2 (g.2 b (sup_le (it.trans (Submodule.span_le.2
    fun z ⟨integer_matrix_one, total_scale, k, power_p_minus_one_in_closure⟩ => ?_)) t1 q)))⟩
  obtain ⟨b, rfl⟩ : ∃ b : vec_2 n O, z = O.subtype ∘ b := ⟨fun i => ⟨_, total_scale i⟩, rfl⟩
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d : vec_2 n O, (m - φ ∘ d ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ d) = 0) ∧ ∃ u : K,
      O.subtype ∘ d = u • Polynomial.aeval (ad L K (O.subtype ∘ b)) (∏ i ∈ t, (Polynomial.X - Polynomial.C i)) *ᵥ
        (O.subtype ∘ c) := Finset.induction (fun _ => ⟨c, g, 1, by simp⟩) fun i t upper_triangular_forces_zero_column ih i0 => by
    obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
    have r : O.subtype ∘ (d - (⟨_, hQ (i : ℚ)⁻¹⟩ : O) • ad L O b *ᵥ d) =
        O.subtype ∘ d - (i : K)⁻¹ • ad L K (O.subtype ∘ b) *ᵥ (O.subtype ∘ d) := by
      rw [← ad_L_mul_map_ring_hom]; ext; simp
    refine ⟨_, ⟨?_, fun x a => ?_⟩, -(i : K)⁻¹ * u, r.trans ?_⟩
    · convert add_mem d1 (Q.smul_mem (φ ⟨_, hQ (i : ℚ)⁻¹⟩) (p _ (.inl ⟨b, integer_matrix_one, rfl⟩) (φ ∘ d) (by simpa using sub_mem a (l d1))))
        using 1
      rw [← ad_L_mul_map_ring_hom]; ext; simp [sub_add]
    · rw [r, mulVec_sub, mulVec_smul, twisted_discriminant, d2 x a, ad_antisymmetric_simultaneous_diagonalization_lie x, show ad L K _ *ᵥ x = 0 from cast_vec_int_to_rat _ integer_matrix_one x (t2 a)]
      simp [ad_zero_simultaneous_diagonalization_lie]
    · rw [Finset.prod_insert upper_triangular_forces_zero_column, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← mulVec_mulVec, mul_smul,
        ← mulVec_smul _ u, ← e, sub_mulVec, eq_intCast, intCast_mulVec, neg_smul, smul_sub, neg_sub,
        inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t))]
  obtain ⟨d, g', u, e⟩ := key _ ((Finset.Icc (-k : ℤ) k).notMem_erase 0)
  refine (le_sup_left.eq_of_not_lt (max_bound_bounded_arithmetic_instances_3_2 (T ⊔ K ∙ _) ⟨le_sup_of_le_left t1, sup_le t2 ((Submodule.span_singleton_le_iff_mem
    _ _).2 (Submodule.mem_sup_left integer_matrix_one)), d, g'.1, show _ ≤ LinearMap.ker ((mulVecBilin K K).flip _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K) from sup_le
      g'.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [bounded_representation_data, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, Polynomial.aeval_X] at power_p_minus_one_in_closure
  change ad L K _ *ᵥ _ = 0
  rw [e, mulVec_smul, mulVec_mulVec, power_p_minus_one_in_closure, zero_mulVec, smul_zero]

theorem lift_preserves_property_probabilistic_independence_bounds (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (hU : is_killing_subalgebra L U) (l : S ≤ U) (cast_vec_int_to_rat : ∀ a ∈ Z, commutes_with_all_tovs L a (Z ⊔ U))
    (fx : ∀ a, commutes_with_all_tovs L a (Z ⊔ S) → commutes_with_all_tovs L a U) : good_action_structure L O 1 U := nondegenerate_form_lifted (φ := φ) (hs := hs) fun x m a => by
  obtain ⟨o, one_le_I_one, -⟩ := exists_orthogonal_complement_involution (K := F) left_kernel_of_one_minus_eps
  have u := ad_action_preserved_under_extension (φ := φ) (hs := hs) hU.1
  have le : truncated_composition_in_kernel φ hs S ≤ truncated_composition_in_kernel φ hs U := fun _ a => a.imp fun _ b => ⟨l b.1, b.2⟩
  have z : ∀ a ∈ truncated_composition_in_kernel φ hs Z, ∀ b ∈ truncated_composition_in_kernel φ hs U, ad L F a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact projection_preserves_zero (cast_vec_int_to_rat _ p _ (Submodule.mem_sup_right q))
  have v := @volume_bound_measure _ _ _ _ _ _ _ _ _ _ _ hQ _ _ s h it fun a p b q => cast_vec_int_to_rat a p b (sup_le_sup_left l Z q)
  have r : ∀ a ∈ truncated_composition_in_kernel φ hs U, ∀ b ∈ truncated_composition_in_kernel φ hs U ⊓ o (truncated_composition_in_kernel φ hs U), ad L F a *ᵥ b ∈ truncated_composition_in_kernel φ hs U ⊓ o (truncated_composition_in_kernel φ hs U) :=
    fun a p b q => ⟨u a p b q.1, (one_le_I_one _ _).2 fun w c =>
      neg_eq_zero.1 ((ad_skew_orthogonality a w b).symm.trans ((one_le_I_one _ b).1 q.2 _ (u a p w c)))⟩
  have r1 := fun a p => (ad_mul_vec_mem_iff.2 r (x := a) p).1
  have r2 := fun a p => ad_preserves_iterate (u a p) (r a p) 1
  have c := ad_mul_vec_mem_iff.1 (local_constancy_of_coordinates left_kernel_of_one_minus_eps (fun a p => r2 a (r1 a p)) (fun a p => ad_nilpotent_from_orthogonality left_kernel_of_one_minus_eps (u a (r1 a p)) fun w t =>
    (dot_product_symmetry _ _).trans ((ad_mul_vec_mem_iff (V := truncated_composition_in_kernel φ hs U ⊓ o (truncated_composition_in_kernel φ hs U)) (Q := perm_cond_apply L w)).2 (fun a p b q => (ad_skew_orthogonality a b w).trans (neg_eq_zero.2 ((dot_product_symmetry _ _).trans
      ((one_le_I_one _ b).1 q.2 _ (ad_antisymmetric_simultaneous_diagonalization_lie a w ▸ neg_mem (t a p)))))) p)) (A := truncated_composition_in_kernel φ hs Z ∪ truncated_composition_in_kernel φ hs S)
    (fun a p b q => p.elim (fun p => z a p b (r1 b q) ▸ zero_mem _) fun p => r2 a (le p) b q) fun g N p => by
      obtain ⟨c, c1, c2⟩ := v le_sup_right p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g))
      exact ⟨_, c1, fun y q => (r1 y q).elim fun b t => t.2 ▸ projection_preserves_zero (fx _ c2 _ t.1)⟩)
  refine trivial_kernel_implies_zero_killing_form_and_lie_extension left_kernel_of_one_minus_eps fun y _ => ?_
  obtain ⟨d, d1, d2⟩ := v (Q := perm_cond_apply L x) le_top (fun b p w _ => (ad_skew_orthogonality b w x).trans (by
    rw [p.elim (z b · x m) fun p => c b (le p) x ⟨m, (one_le_I_one _ x).2 fun w t => (dot_product_symmetry _ _).trans (a w t)⟩, mulVec_zero,
      dotProduct_zero, neg_zero])) (m := y) trivial
  obtain ⟨x, m, rfl⟩ := m
  have k : x ⬝ᵥ transpose_relation L O *ᵥ d = 0 := Subtype.ext ((ring_hom_map_identity_matrix O.subtype x d).trans (hU.lift_uniqueness_mod_p (Q := perm_cond_apply L (O.subtype ∘ d))
    (fun a p b _ => (ad_skew_orthogonality a b _).trans (by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie a, show ad L K _ *ᵥ a = 0 from fx _ d2 a p, neg_zero, mulVec_zero, dotProduct_zero, neg_zero])) m :))
  exact (Submodule.sub_mem_iff_left _ (show φ ∘ d ∈ perm_cond_apply L (φ ∘ x) from (dot_product_symmetry _ _).trans
    ((ring_hom_map_identity_matrix φ x d).symm.trans (k ▸ map_zero φ)))).1 d1

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.W
