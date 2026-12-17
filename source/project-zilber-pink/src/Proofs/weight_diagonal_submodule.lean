import Proofs.q_submodule_adjoint_action
import Proofs.frobenius_stabilizing_elements
import Proofs.eigenvalue_ring_hom

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix Complex almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
section
variable {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : Std H) {V W : Submodule ℂ (vec_2 n ℂ)} {a : vec_2 n ℂ} {i j : Fin n}
theorem weight_zero_single_vector (h : H.wt i = 0) : cartan_involution_structure H (Pi.single i 1 : vec_2 n ℂ) := fun _ e =>
  Pi.single_eq_of_ne (fun c => e (by rw [c, h])) _
theorem ad_orthogonal_to_weight_vector {z : vec_2 n ℂ} (h : cartan_involution_structure H a) (k : cartan_involution_structure H z) : ad H.L ℂ a *ᵥ z = 0 := funext fun i =>
  show ∑ j, ad H.L ℂ a i j * z j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun e => by
    obtain ⟨c, -, f⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((filtration_structure_filtration_weight_decomposition.ad_formula_weight_support_and_adic_conditions a i j).symm.trans_ne (left_ne_zero_of_mul e))
    obtain ⟨rfl, g⟩ := wt_zero_entry_forces_equal_nonzero (by_contra fun g => left_ne_zero_of_mul f (h c g)) (Int.cast_ne_zero.1 (right_ne_zero_of_mul f))
    exact right_ne_zero_of_mul e (k _ g)
include σ
theorem exists_weight_diagonal_element (k : Fin l) : ∃ h, cartan_involution_structure H h ∧ ad H.L ℂ h = diagonal fun a => (H.wt a k : ℂ) := by
  obtain ⟨h, e⟩ := (existence_bound_constant σ ℂ).ad_surjective (ad_commutes_with_diag (Pi.single k 1))
  exact ⟨h, fun i c => (existence_bound_constant σ ℂ).support_function_set (e ▸ diag_in_weight_zero_space _) c, e.symm.trans (by simp [digit_weighted_with_piecewise_gamma])⟩
theorem restrict_upper (st : ∀ h, cartan_involution_structure H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (i : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j, H.wt j ≠ H.wt i → b j = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j ∈ s, H.wt j ≠ H.wt i → b j = 0 from
    (this Finset.univ).imp fun _ => And.imp_right (Exists.imp fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j (Finset.mem_univ j)⟩)
  refine Finset.induction ⟨1, one_ne_zero, a, m, (one_mul _).symm, fun _ h => (Finset.notMem_empty _ h).elim⟩
    fun j s _ ⟨c, c0, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ?_
  by_cases e : H.wt j = H.wt i
  · exact ⟨c, c0, b, bound_iterated, k_leq_R_bound, (Finset.forall_mem_insert _ _ _).2 ⟨fun f => (f e).elim, card_le_two_pow_T⟩⟩
  obtain ⟨k, e⟩ := Function.ne_iff.1 e
  obtain ⟨h, h1, h2⟩ := exists_weight_diagonal_element σ k
  refine ⟨((H.wt i k : ℂ) - H.wt j k) * c, mul_ne_zero (sub_ne_zero.2 (Int.cast_injective.ne e.symm)) c0, _,
    sub_mem (st h h1 b bound_iterated) (V.smul_mem (H.wt j k : ℂ) bound_iterated), ?_, (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => ?_, fun r p q => ?_⟩⟩ <;>
    simp only [h2, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  exacts [by rw [k_leq_R_bound]; ring, sub_self _, by rw [card_le_two_pow_T r p q]; ring]
theorem single_vector_in_submodule (st : ∀ h, cartan_involution_structure H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (e : a i ≠ 0) (w : H.wt i ≠ 0) :
    Pi.single i 1 ∈ V := by
  obtain ⟨c, c0, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := restrict_upper σ st m i
  refine (V.smul_mem_iff (k_leq_R_bound ▸ mul_ne_zero c0 e : b i ≠ 0)).1 ((congrArg (· ∈ V) (funext fun j => ?_)).mp bound_iterated)
  obtain rfl | d := eq_or_ne j i
  · simp
  · simp [d, card_le_two_pow_T j fun f => d (H.one i j f.symm w).symm]
theorem lift_equiv (co : ∀ a ∈ V, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ V) (k : ℕ) : ∀ M : Multiset (Fin n), M.card = k →
    (∀ j ∈ M, ∀ a ∈ V, ad H.L ℂ (Pi.single j 1) *ᵥ a ∈ V) → ∀ i, Pi.single i 1 ∈ V → H.wt i + (M.map H.wt).sum ≠ 0 := by
  induction k with
  | zero => intro M c _ i m; simpa [Multiset.card_eq_zero.1 c] using (co _ m i (by simp)).1
  | succ k ih =>
    intro M c st i m e
    obtain ⟨j, o⟩ := weight_inverse_exists σ i
    obtain ⟨μ, ν, r⟩ := σ.matrix_block_embedding (co _ m i (by simp)).1 o
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ : ∃ b ∈ M, H.wt b ⬝ᵥ ν < 0 := by
      by_contra! p
      have := Multiset.sum_induction (0 ≤ · ⬝ᵥ ν) (M.map H.wt) (fun a b p q => add_dotProduct a b ν ▸ add_nonneg p q)
        (by simp) (Multiset.forall_mem_map_iff.2 p)
      simp only [eq_neg_of_add_eq_zero_right e, neg_dotProduct, r.two] at this
      omega
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem bound_iterated
    obtain ⟨d, f⟩ := Function.ne_iff.1 (show ad H.L ℂ (Pi.single b 1) *ᵥ Pi.single i 1 ≠ 0 from fun z => by
      have := r.commutator_span (existence_bound_constant σ ℂ) (mul_div_cancel₀ (μ : ℂ) two_ne_zero) (single_in_weight_submodule_algebraic_group_decomposition b)
      rw [r.z (weight_submodule_ad_shift (single_in_weight_submodule_algebraic_group_decomposition b) r.delta_eq_difference) (.inl (by omega)), ad_antisymmetric_simultaneous_diagonalization_lie _ (Pi.single b 1), z] at this
      simpa [k_leq_R_bound.ne, r.ne] using congrFun this b)
    refine ih M (by simpa using c) (fun j p => st j (Multiset.mem_cons_of_mem p)) d (co _ (st b bound_iterated _ m) d f).2 ?_
    rw [H.to_onnf_abbrev b i d (by simpa [ad_single_basis_image] using f), ← e, Multiset.map_cons, Multiset.sum_cons, add_comm (H.wt b), add_assoc]
theorem energy_vector (block_extract_lower_right : ∀ a ∈ W, ∀ b ∈ W, ad H.L ℂ a *ᵥ b ∈ W) (action_preserves_C : ∀ h, cartan_involution_structure H h → h ∈ W) (ce : ∀ z, cartan_involution_structure H z →
    (∀ a ∈ W, ∀ b ∈ W, a ⬝ᵥ transpose_relation H.L ℂ *ᵥ ad H.L ℂ b *ᵥ z = 0) → ∀ a ∈ W, ad H.L ℂ z *ᵥ a = 0) :
    ∃ Λ : lie_algebra_basis_structure l, ∀ a, a ∈ W ↔ ∀ i, a i ≠ 0 → H.wt i ∈ Λ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ (vec_2 n ℂ), ∀ v, v ∈ P ↔ ∀ a ∈ W, a ⬝ᵥ transpose_relation H.L ℂ *ᵥ v = 0 :=
    ⟨(toBilin' (transpose_relation H.L ℂ)).orthogonal W, fun v => by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, toBilin'_apply']⟩
  have right_block_submatrix : ∀ a ∈ W, ∀ v ∈ P, ad H.L ℂ a *ᵥ v ∈ P := fun a m v p => (hP _).2 fun b q => by
    rw [← neg_eq_zero, ← ad_skew_orthogonality, (hP v).1 p _ (block_extract_lower_right a m b q)]
  have W_divisibility_four : ∀ a ∈ W, ∀ i, a i ≠ 0 → Pi.single i 1 ∈ W := fun a m i e => (eq_or_ne (H.wt i) 0).elim
    (fun w => action_preserves_C _ (weight_zero_single_vector w)) (single_vector_in_submodule σ (fun h c => block_extract_lower_right h (action_preserves_C h c)) m e)
  have kw : ∀ (R : Type) [CommRing R] i j, H.wt i + H.wt j ≠ 0 → transpose_relation H.L R i j = 0 := fun R _ i j e => by
    have := ad_trace_bilinear_form (L := H.L) (R := R) (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at this
    exact this.trans (Finset.sum_eq_zero fun a _ => weight_support_mul (S'' := {H.wt i + H.wt j}) (ad_single_in_weight_support (S := {H.wt i}) rfl)
      (ad_single_in_weight_support (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))
  have countable_polynomial : ∀ a ∈ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ P := fun a m i e => by
    refine (and_iff_left_of_imp (single_vector_in_submodule σ (fun h c => right_block_submatrix h (action_preserves_C h c)) m e)).2 fun w => ?_
    obtain ⟨c, c0, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := restrict_upper σ (fun h c => right_block_submatrix h (action_preserves_C h c)) m i
    refine mul_ne_zero c0 e (k_leq_R_bound.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero (v := b) (existence_bound_constant σ ℂ).transpose_relation.ne_zero
      (funext fun j => ?_)) i))
    exact (eq_or_ne (H.wt j) 0).elim (fun q => (single_one_dotProduct j _).symm.trans ((hP b).1 bound_iterated _ (action_preserves_C _ (weight_zero_single_vector q))))
      fun q => show ∑ r, transpose_relation H.L ℂ j r * b r = 0 from Finset.sum_eq_zero fun r _ => (eq_or_ne (H.wt r) (H.wt i)).elim (fun u => mul_eq_zero_of_left
        (kw ℂ j r (by rwa [u, w, add_zero])) _) fun u => mul_eq_zero_of_right _ (card_le_two_pow_T r u)
  have op : ∀ i j, H.wt i + H.wt j = 0 → Pi.single i 1 ∉ W → Pi.single j 1 ∈ P := fun i j o e => (hP _).2 fun a m => by
    rw [mulVec_single_one]
    exact Finset.sum_eq_zero fun r _ => by_contra fun u => e (H.one i r (add_right_cancel (o.trans (by_contra fun z =>
      right_ne_zero_of_mul u (kw ℂ r j (Ne.symm z))))) (fun w => e (action_preserves_C _ (weight_zero_single_vector w))) ▸ W_divisibility_four a m r (left_ne_zero_of_mul u))
  have em : ∀ i, Pi.single i 1 ∈ W → Pi.single i 1 ∉ P := fun i m p => by
    obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ i, i ∈ R ↔ Pi.single i 1 ∈ W ⊓ P := ⟨Finset.univ.filter
      (Pi.single · 1 ∈ W ⊓ P), fun _ => Finset.mem_filter_univ _⟩
    have c2 : ∀ a ∈ W ⊓ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ W ⊓ P := fun a m i e =>
      ⟨(countable_polynomial a m.2 i e).1, W_divisibility_four a m.1 i e, (countable_polynomial a m.2 i e).2⟩
    have s2 : ∀ a ∈ W, ∀ v ∈ W ⊓ P, ad H.L ℂ a *ᵥ v ∈ W ⊓ P := fun a m v p => ⟨block_extract_lower_right a m v p.1, right_block_submatrix a m v p.2⟩
    obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.std_implies_real_structure.transpose_relation) fun j => ∑ r ∈ R, (H.L.c j r r : ℝ)
    have integer_matrix_one : ∀ u, u ⬝ᵥ transpose_relation H.L ℂ *ᵥ unit_conjugate z = ∑ r ∈ R, ad H.L ℂ u r r := fun u => by
      rw [show transpose_relation H.L ℂ = (transpose_relation H.L ℝ).map ofReal from (filtration_structure_filtration_weight_decomposition.ring_hom_map_identity_matrix ofRealHom).symm, ← mat_vec_mul_commutes_real_embedding, hz]
      simp only [filtration_structure_filtration_weight_decomposition.ad_formula_weight_support_and_adic_conditions, dotProduct, unit_conjugate, ofReal_sum, ofReal_intCast, Finset.mul_sum]
      exact Finset.sum_comm
    have total_scale : cartan_involution_structure H z := fun j w => by
      have := congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.std_implies_real_structure.transpose_relation) (a₁ := good_pair_structure_good_pair_approximation H ℝ 0 *ᵥ z) (a₂ := z) (by
        rw [mulVec_mulVec, commutation_with_embedding, ← mulVec_mulVec, hz]
        refine funext fun r => (mulVec_diagonal _ _ r).trans ?_
        split_ifs with q
        exacts [one_mul _, (zero_mul _).trans (Finset.sum_eq_zero fun u _ => Int.cast_eq_zero.2 (by_contra fun f =>
          q (by simpa using H.to_onnf_abbrev _ _ _ f))).symm])) j
      rwa [good_pair_structure_good_pair_approximation, mulVec_diagonal, if_neg w, zero_mul, eq_comm] at this
    have power_p_minus_one_in_closure := ce (unit_conjugate z) (fun j w => ofReal_eq_zero.2 (total_scale j w)) fun a p b q => by
      have k : ∀ a, ∀ b ∈ W, ∀ r ∈ R, (ad H.L ℂ a * ad H.L ℂ b) r r = ∑ u ∈ R, ad H.L ℂ a r u * ad H.L ℂ b u r :=
        fun a b q r o => (Finset.sum_subset R.subset_univ fun u _ f => mul_eq_zero_of_right _ (by_contra fun g =>
          f ((hR u).2 (c2 _ (s2 b q _ ((hR r).1 o)) u (by rwa [mulVec_single_one])).2))).symm
      rw [← neg_eq_zero, ← ad_skew_orthogonality, integer_matrix_one, ad_antisymmetry_lie_algebra_adjoint_properties]
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_congr rfl (k a b q), Finset.sum_congr rfl (k b a p)]
      rw [Finset.sum_comm]
      simp only [mul_comm, sub_self]
    obtain ⟨τ, e⟩ := σ.linear_combination_of_evaluations total_scale
    have four_vector_interleave := (integer_matrix_one (unit_conjugate z)).trans (Finset.sum_eq_zero fun r o =>
      congrFun ((mulVec_single_one _ r).symm.trans (power_p_minus_one_in_closure _ ((hR r).1 o).1)) r)
    rw [ad_trace_bilinear_form, ad_complex_lifts_real, e, digit_weighted_with_piecewise_gamma, diagonal_map ofReal_zero, diagonal_mul_diagonal, trace_diagonal] at four_vector_interleave
    norm_cast at four_vector_interleave
    obtain rfl : z = 0 := σ.std_implies_real_structure.inj (e.trans ((congrArg diagonal (funext fun a =>
      (Finset.sum_mul_self_eq_zero_iff _ _).1 four_vector_interleave a (Finset.mem_univ a))).trans diagonal_zero))
    refine lift_equiv σ c2 _ (R.erase i).1 rfl (fun j o => s2 _ ((hR j).1 (Finset.mem_of_mem_erase o)).1) i ⟨m, p⟩
      ((Finset.add_sum_erase R H.wt ((hR i).2 ⟨m, p⟩)).trans (funext fun k => ?_))
    obtain ⟨h, -, f⟩ := exists_weight_diagonal_element σ k
    have := integer_matrix_one h
    simp only [f, diagonal_apply_eq, show unit_conjugate (0 : vec_2 n ℝ) = 0 from rfl, mulVec_zero, dotProduct_zero] at this
    rw [Finset.sum_apply]
    exact_mod_cast this.symm
  refine ⟨.closure (H.wt '' {i | Pi.single i 1 ∈ W}), fun a => ⟨fun m i e => AddSubgroup.subset_closure ⟨i, W_divisibility_four a m i e, rfl⟩,
    fun h => ?_⟩⟩
  rw [pi_eq_sum_univ' a]
  refine sum_mem fun i _ => (eq_or_ne (a i) 0).elim (fun e => by rw [e, zero_smul]; exact zero_mem _) fun e =>
    W.smul_mem _ (by_contra fun u => ?_)
  obtain ⟨M, m1, double_poly_map⟩ : ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧ (M.map H.wt).sum = H.wt i := by
    refine AddSubgroup.closure_induction_left (p := fun v _ => ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧
      (M.map H.wt).sum = v) ⟨0, by simp, rfl⟩ ?_ ?_ (h i e) <;> rintro _ ⟨j, o, rfl⟩ _ - ⟨M, m, rfl⟩
    · exact ⟨j ::ₘ M, Multiset.forall_mem_cons.2 ⟨o, m⟩, by simp⟩
    · obtain ⟨r, q⟩ := weight_inverse_exists σ j
      exact ⟨r ::ₘ M, Multiset.forall_mem_cons.2 ⟨by_contra fun f => em j o (op r j ((add_comm _ _).trans q) f), m⟩, by
        simp [eq_neg_of_add_eq_zero_right q]⟩
  obtain ⟨j, o⟩ := weight_inverse_exists σ i
  exact lift_equiv σ countable_polynomial _ M rfl (fun r q => right_block_submatrix _ (m1 r q)) j (op i j o u) (by rw [double_poly_map, add_comm, o])
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {y b : vec_2 D.n ℝ}
theorem poly_degree_bound_structure.at_5 (h : poly_degree_bound_structure E S) (m : y ∈ D.X) (e : ad D.L ℝ y *ᵥ b = 0) :
    Module.End.IsSemisimple (toLin' (ad s.H.L ℂ (E *ᵥ unit_conjugate b))) := by
  classical
  generalize hf : toLin' (ad s.H.L ℂ (E *ᵥ unit_conjugate b)) = f
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ((Polynomial.separable_prod_X_sub_C_iff'
    (s := (minpoly ℂ f).roots.toFinset) (f := id)).2 fun _ _ _ _ => id).squarefree (LinearMap.ext fun z => ?_)
  generalize hg : Polynomial.aeval (R := ℂ) f _ = g
  have c : ad D.L ℝ y * ad D.L ℝ b = ad D.L ℝ b * ad D.L ℝ y := sub_eq_zero.1 ((ad_antisymmetry_lie_algebra_adjoint_properties y b).symm.trans (by rw [e, ad_zero_simultaneous_diagonalization_lie]))
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (transfer_structure_congruence.eigenvalue_polynomial_evaluation.ad_L_anticommutes_with (connectedComponentIn_subset _ _ m).2 (A := ad D.L ℝ b)
    (M := S * LinearMap.toMatrix' g * E) (M' := 0) (by
      linear_combination (norm := (simp only [two_smul]; noncomm_ring)) -(ad_transpose_anti_commute (L := D.L) b * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) -
        (2 : ℝ) • (transpose_relation D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c))) fun μ v q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    obtain o | o := eq_or_ne (E *ᵥ v) 0
    · rw [o, map_zero, mulVec_zero]
    have u : Module.End.HasEigenvector f μ (E *ᵥ v) := ⟨Module.End.mem_eigenspace_iff.2 (by
      rw [← hf, toLin'_apply, ← h.idempotent_commutes_with_a, ad_complex_lifts_real, q, mulVec_smul]), o⟩
    rw [← hg, Module.End.aeval_apply_of_hasEigenvector u, Polynomial.eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (minpoly.ne_zero_of_finite ℂ f)).2 (Module.End.isRoot_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector u)))) (by simp), zero_smul, mulVec_zero])
  simpa only [← mulVec_mulVec, h.twisted_eval_hom, LinearMap.toMatrix'_mulVec, zero_mulVec, mulVec_zero, LinearMap.zero_apply] using this
theorem tor (at_5 : algebraic_group_decomposition.separable_element) {z : vec_2 s.s.N ℂ} (a : Module.End.IsSemisimple (toLin' (ad s.H.L ℂ z)))
    (c : ∀ v, ad s.H.L ℂ z *ᵥ v = 0 → ad s.H.L ℂ (c_i_nonzero s) *ᵥ v = 0) : ∃ q ∈ G s.H ⊤ (⊤ : Subring ℂ), strict_weight_vanishing s.H s.μ q ∧
      ∀ v, cartan_involution_structure s.H (q *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := by
  obtain ⟨n, -, at_5⟩ := at_5 _ _ s.H s.hH.1
  obtain ⟨-, s2, cancellation_mod_three⟩ := at_5 ⊤ ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)⟩
  obtain ⟨n, γ⟩ := graded_hopp_exists_for_large_factorial s.hH.1
  replace γ := γ n le_rfl ℂ (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  obtain ⟨h, h1, h2⟩ := s2 z a
  rw [K_equals_G_when_two_is_unit γ.two] at h1
  obtain ⟨-, i, i'⟩ := inverse_in_group s.hH.1 h1
  have hm : parabolic_automorphism_structure _ h := (q_in_of_G_membership h1).1.2
  have k : ∀ v, cartan_involution_structure s.H (h *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := fun v d => by
    rw [← one_mulVec (_ *ᵥ v), ← i', ← mulVec_mulVec, hm.commutator_x, ad_orthogonal_to_weight_vector h2 d, mulVec_zero]
  have u := (hm.mul (group_element_property_algebraic_group_decomposition s.μ γ.two.unit)).mul (hm.action_preserves_membership i)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := cancellation_mod_three _ (unit_action_in_T s.μ trivial trivial) _ (γ.tor u (product_of_inverses (product_of_inverses i ((group_element_mul _ _ _).trans (by
    rw [mul_inv_cancel, one_in_span]))) i') (γ.span_implies u (ext_iff_mulVec.2 fun v => by
      have d := c _ (k (h⁻¹ *ᵥ good_pair_structure_good_pair_approximation s.H ℂ 0 *ᵥ v) (by
        rw [mulVec_mulVec, i, one_mulVec]; exact fun j e => (mulVec_diagonal _ _ j).trans (by rw [if_neg e, zero_mul])))
      rw [c_i_nonzero, ad_smul_linear_bilinear_symplectic_bounds, filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights.ad_h_maps_to_mu, smul_mulVec, smul_eq_zero_iff_right I_ne_zero] at d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show s.H.nat_poly_bound_growth_bound_predicates s.μ γ.two.unit *ᵥ h⁻¹ *ᵥ good_pair_structure_good_pair_approximation s.H ℂ 0 *ᵥ v =
        h⁻¹ *ᵥ good_pair_structure_good_pair_approximation s.H ℂ 0 *ᵥ v from funext fun j => (mulVec_diagonal _ _ j).trans ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans
          (congrFun d j))).elim (fun e => by rw [Int.cast_eq_zero.1 e, _root_.zpow_zero, Units.val_one, one_mul])
            fun e => by rw [e, mul_zero]), mulVec_mulVec, i, one_mulVec])) fun _ => trivial) h h1 (by
    rw [mul_assoc, i', mul_one])
  obtain ⟨W_cubed_zero, j, j'⟩ := inverse_in_group s.hH.1 w_of_EE_identity.1
  obtain ⟨-, ω, o, -⟩ := γ.normal_subgroup_in_torus w_of_EE_identity
  refine ⟨w⁻¹ * h, mul_mem W_cubed_zero h1, fun a b d => ?_, fun v d => k v fun a e => ?_⟩
  · have := Matrix.ext_iff.2 (show w⁻¹ * h * s.H.nat_poly_bound_growth_bound_predicates s.μ γ.two.unit = s.H.nat_poly_bound_growth_bound_predicates s.μ γ.two.unit * (w⁻¹ * h) by
      rw [← one_mul (_ * (_ * h)), ← j', mul_assoc _ w, ← mul_assoc w, w_of_WEx_identity, mul_assoc _ w, ← mul_assoc w, j, one_mul,
        mul_assoc _ _ h, i', mul_one, mul_assoc]) a b
    rw [frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun f => d.ne' (zpow_right_injective₀ (a := (2 : ℝ)) two_pos
      (by norm_num) (by simpa using congrArg norm f))
  · rw [← one_mul h, ← j, mul_assoc, ← mulVec_mulVec]
    exact show ∑ b, w a b * ((w⁻¹ * h) *ᵥ v) b = 0 from Finset.sum_eq_zero fun b _ => (eq_or_ne (s.H.wt b) 0).elim (fun f => mul_eq_zero_of_left
      (o a b (by rwa [f, map_zero])) _) fun f => mul_eq_zero_of_right _ (d b f)
theorem uniform_existence_from_semisimple_squarefree_root (at_5 : algebraic_group_decomposition.separable_element) : uniform_existence_over_group := fun D s E y p U t g => by
  obtain ⟨n, l, f, e, -⟩ := M_of p
  have a := (h_mu_property s).neg_2.ex_mul_vec_eq_id l
  have k : ex s.H n ∈ G s.H ⊤ (⊤ : Subring ℂ) := differential_order.mem_G_of_mem_G_prime ((graded_piece_characterization (ν := s.μ) (existence_bound_constant s.hH.1 ℂ)).2 ⟨a.1.2, by
    have : ad s.H.L ℂ n ∈ algebraic_group_decomposition.approx_condition_A s.H ℂ (tower_10_pow_100 (⊤ : lie_algebra_basis_structure s.l) s.μ 0) := ad_vanishing_in_weight_support fun i c => by_contra fun d => c ⟨trivial, by
      have := (l i d).1; rw [dotProduct_neg] at this; omega⟩
    rw [ex, add_assoc, add_sub_cancel_left, pow_two]
    exact add_mem this (Submodule.smul_mem _ _ (weight_support_mul this this fun v c w d => ⟨trivial, by
      rw [add_dotProduct]; exact add_pos c.2 d.2⟩))⟩)
  have f' := filtration_structure_filtration_weight_decomposition.product_inverse_in_S f (filtration_structure_filtration_weight_decomposition.bounded_det_F a)
  have p₁ := Lie_mul_stability p (filtration_structure_filtration_weight_decomposition.action_inverse_id a).1 f'
  obtain ⟨m, ⟨S, h⟩, -⟩ := frame_at_zero_iff.1 p₁
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := lift_preserves_property_probabilistic_independence_bounds g
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := tor at_5 (h.at_5 m k_leq_R_bound) fun v c => by
    rw [← one_mulVec (c_i_nonzero s), ← nonsing_inv_mul _ (filtration_structure_filtration_weight_decomposition.bounded_det_F a), ← mulVec_mulVec, e, mulVec_mulVec, ← h.twisted_eval_hom v, ← h.idempotent_commutes_with_a]
    exact (congrArg _ (card_le_two_pow_T _ (by rw [h.as, c, mulVec_zero])).2).trans (mulVec_zero _)
  have i := (inverse_in_group s.hH.1 q_bracket_bound).2.1
  have h' := h.gamma_in_level3_implies_L_property (q_in_of_G_membership q_bracket_bound).1.2 i
  have c : ∀ z, cartan_involution_structure s.H z → (S * q⁻¹) *ᵥ z ∈ cons_bit U := fun z c => (card_le_two_pow_T _ (by
    rw [← mulVec_mulVec, h.as, ev_negation_identity _ (by rwa [mulVec_mulVec, i, one_mulVec]), mulVec_zero])).1
  have p₂ := Lie_mul_stability p₁ (q_in_of_G_membership q_bracket_bound).1 pm_identity
  rw [← Matrix.mul_assoc] at h' p₂
  refine ⟨_, mul_mem q_bracket_bound (inverse_in_group s.hH.1 k).1, filtration_structure_filtration_weight_decomposition.relation_mul_limit_integral_valuation pm_identity f', (fun (F : period_domain_seminorm_axiom_bundle s D) T (h' : poly_degree_bound_structure F T) (p₂ : analytic_path_structure s F 0 y)
    (c : ∀ z, cartan_involution_structure s.H z → T *ᵥ z ∈ cons_bit U) => show ∃ Λ, cone_image_property s U t y Λ F from ?_) _ _ h' p₂ c⟩
  have u : ∀ v ∈ cons_bit U, F *ᵥ v ∈ (valuation_height_framework U t y).map F.mulVecLin := fun v c => ⟨v, q_submodule_eq_alt.2 (mem_set_implies_mem_target g c), rfl⟩
  obtain ⟨Λ, hΛ⟩ := energy_vector s.hH.1 (W := (valuation_height_framework U t y).map F.mulVecLin) (by
    rintro _ ⟨a, c, rfl⟩ _ ⟨b, d, rfl⟩; exact ⟨_, ad_mul_mem_q_submodule_both g c d, h'.idempotent_commutes_with_a a b⟩) (fun z d => h'.twisted_eval_hom z ▸ u _ (c z d)) (by
      rintro z d o _ ⟨a, r, rfl⟩
      rw [mulVecLin_apply, ← h'.twisted_eval_hom z, ← h'.idempotent_commutes_with_a, annihilator_extension_q_submodule_and_formal_series g (c z d) (fun v w => nondegeneracy_of_centralizer_pairing (strong_implies_weak_condition g.1) (span_le_iff (mulVecLin _) (fun x j =>
        (congrArg (· ∈ cons_bit U) (group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded _ x)).mpr (maps_into_submodule (sub_implies_lie_sub g.1.2.1 _ (coe_mem_real_span w) x j))) (c z d)) fun v' w' => ?_)
          (q_submodule_mem_iff.1 r).1, mulVec_zero]
      rw [h'.as, ← o _ (u _ (maps_into_submodule (coe_mem_real_span w'))) _ (u _ (maps_into_submodule (coe_mem_real_span w))), ad_trace_bilinear_form, ad_trace_bilinear_form, (ext_iff_mulVec.2 fun x => by
        rw [h'.property_B_monotone_in_R, ← mulVec_mulVec, ← mulVec_mulVec] : ad D.L ℂ (T *ᵥ _) = T * ad s.H.L ℂ _ * F), ← Matrix.mul_assoc,
        trace_mul_comm]
      exact congrArg trace (ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, h'.idempotent_commutes_with_a, h'.twisted_eval_hom]))
  exact ⟨Λ, g, p₂, Set.ext fun z => Iff.trans (exists_congr fun _ => and_congr_left' q_submodule_eq_alt.symm) (hΛ z)⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
