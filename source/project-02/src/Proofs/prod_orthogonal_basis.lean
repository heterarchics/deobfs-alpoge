import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.product_orthogonal_basis_lattice

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {r s : ℕ}

def prod_basis_append (e : Fin r → V) (e' : Fin s → V') : Fin (r + s) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun j => (0, e' j))

theorem prod_basis_linear_combination (e : Fin r → V) (e' : Fin s → V') (a : Fin (r + s) → Ω) :
    ∑ k, a k • prod_basis_append e e' k =
      (∑ i, a (Fin.castAdd s i) • e i, ∑ j, a (Fin.natAdd r j) • e' j) := by
  rw [Fin.sum_univ_add]
  simp [prod_basis_append, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem fin_sup_split (f : Fin (r + s) → ℝ≥0) :
    Finset.univ.sup f = (Finset.univ.sup fun i => f (Fin.castAdd s i)) ⊔
      Finset.univ.sup fun j => f (Fin.natAdd r j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (Fin.castAdd s i)) (Finset.mem_univ i))
    | right j => exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (Fin.natAdd r j)) (Finset.mem_univ j))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))

theorem orthogonal_basis_prod {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {e : Fin r → V}
    {e' : Fin s → V'} (he : orthogonal_basis b ν e) (coroot_commutes_with_other_e : orthogonal_basis b ν' e') :
    orthogonal_basis b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (prod_basis_append e e') := by
  intro a
  rw [prod_basis_linear_combination, fin_sup_split]
  exact congrArg₂ (· ⊔ ·) (he _) (coroot_commutes_with_other_e _)

theorem linear_independent_prod_append {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e)
    (coroot_commutes_with_other_e : LinearIndependent Ω e') : LinearIndependent Ω (prod_basis_append e e') := by
  rw [Fintype.linearIndependent_iff] at he coroot_commutes_with_other_e ⊢
  intro g hg k
  rw [prod_basis_linear_combination, Prod.mk_eq_zero] at hg
  induction k using Fin.addCases with
  | left i => exact he _ hg.1 i
  | right j => exact coroot_commutes_with_other_e _ hg.2 j

theorem span_prod_append {e : Fin r → V} {e' : Fin s → V'} {W : Submodule Ω V} {W' : Submodule Ω V'}
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    Submodule.span Ω (Set.range (prod_basis_append e e')) = W.prod W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod]
    induction k using Fin.addCases with
    | left i =>
      rw [prod_basis_append, Fin.append_left, ← hs]
      exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem _⟩
    | right j =>
      rw [prod_basis_append, Fin.append_right, ← hs']
      exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_range_self j)⟩
  · rintro ⟨x, y⟩ hp
    rw [Submodule.mem_prod, ← hs, ← hs'] at hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.2
    have h := prod_basis_linear_combination e e' (Fin.append a a')
    simp only [Fin.append_left, Fin.append_right, ha, ha'] at h
    rw [← h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem exists_generator_2 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : has_orthogonal_basis b ν W)
    {n : ℕ} {e : Fin n → V} (he : LinearIndependent Ω e) (hs : Submodule.span Ω (Set.range e) = W) :
    ∃ (f : Fin n → V) (g : Matrix (Fin n) (Fin n) Ω), orthogonal_basis b ν f ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • f j := by
  obtain ⟨m, f, hf, h_witness_3⟩ := hW
  have hm : m = n := by
    rw [← has_orthogonal_basis.finrank_eq_span_dim h_witness_3 hf, ← hs, finrank_span_eq_card he, Fintype.card_fin]
  subst hm
  have hmem : ∀ i, ∃ c : Fin m → Ω, e i = ∑ j, c j • f j := fun i => by
    have hi : e i ∈ Submodule.span Ω (Set.range f) := by
      rw [hf, ← hs]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hi
    exact ⟨c, hc.symm⟩
  choose g hg using hmem
  refine ⟨f, Matrix.of g, h_witness_3, fun h0 => ?_, funext hg⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc0
  have hsum : ∑ i, c i • e i = ∑ j, (Matrix.vecMul c (Matrix.of g)) j • f j := by
    simp only [hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hc] at hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
  exact funext (Fintype.linearIndependent_iff.mp he c hsum)

theorem lattice_invariant_additive (hN : valuation_lattice_structure_implication) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    {W : Submodule Ω V} {W' : Submodule Ω V'} (hW : has_orthogonal_basis b ν W) (hW' : has_orthogonal_basis b ν' W')
    {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e) (coroot_commutes_with_other_e : LinearIndependent Ω e')
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    neg_log (atom_2 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) (prod_basis_append e e')) =
      neg_log (atom_2 Ω ν e) + neg_log (atom_2 Ω ν' e') := by
  obtain ⟨f, g, hf, hg, rfl⟩ := exists_generator_2 hW he hs
  obtain ⟨f', g', hf', hg', rfl⟩ := exists_generator_2 hW' coroot_commutes_with_other_e hs'
  set G : Matrix (Fin (r + s)) (Fin (r + s)) Ω :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g') with h_zero
  have hG : prod_basis_append (fun i => ∑ j, g i j • f j) (fun i => ∑ j, g' i j • f' j) =
      fun k => ∑ l, G k l • prod_basis_append f f' l := by
    funext k
    rw [prod_basis_linear_combination]
    induction k using Fin.addCases with
    | left i => simp [h_zero, prod_basis_append]
    | right j => simp [h_zero, prod_basis_append]
  rw [hG, (hN Ω (V × V') V b).det_divided_formula _ _ _ G (orthogonal_basis_prod hf hf'),
    (hN Ω V V b).det_divided_formula _ _ _ g hf, (hN Ω V' V' b).det_divided_formula _ _ _ g' hf', h_zero,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, map_mul,
    log_mul_nonneg ((Valuation.ne_zero_iff b).mpr hg) ((Valuation.ne_zero_iff b).mpr hg')]

end Local

section uniform_derivation_witness

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {r s : ℕ}

theorem orthogonality_monotone_in_N {N N' : finite_intermediate_fields L t} (h : N.1 ≤ N'.1) {ν : ring_hom_data L t → V → ℝ≥0} {e : Fin r → V}
    (hr : number_field_p_adic_transfer N ν e) : number_field_p_adic_transfer N' ν e := by
  intro γ b b' hm a
  exact hr (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, h x.2⟩) b b' hm a

theorem orthogonality_prod {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {ν' : ring_hom_data L t → V' → ℝ≥0}
    {e : Fin r → V} {e' : Fin s → V'} (h : number_field_p_adic_transfer N ν e) (h' : number_field_p_adic_transfer N ν' e') :
    number_field_p_adic_transfer N (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (prod_basis_append e e') := by
  intro γ b b' hm a
  rw [prod_basis_linear_combination, prod_basis_linear_combination]
  exact congrArg₂ (· ⊔ ·) (h γ b b' hm _) (h' γ b b' hm _)

end uniform_derivation_witness

end product_orthogonal_basis_lattice

open product_orthogonal_basis_lattice in
theorem prop_k_holds_reduced_basis_valuation : prop_k_reduced_basis_valuation := by
  intro hN hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W W' hν hν'
  have hML := hM L Ω t hb
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have : FiniteDimensional Ω W' := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_submodule_as_span⟩ := basis_linear_independent_and_spans W
  obtain ⟨hi', lin_indep_bound⟩ := basis_linear_independent_and_spans W'
  obtain ⟨hs1, moller_column_decomposition, ⟨N₁, hr1⟩, h_eq_image⟩ :=
    hB L Ω t hb V V' V'' ν _ (lift_to_extended_index W) (by rw [homogeneous_submodule_as_span]; exact hν) hi
  obtain ⟨pfaffian_as_determinant_of_submatrix, modular_difference_expression_derivative, ⟨N₂, norm_inv_two_real_le_one⟩, surj_witness_2⟩ :=
    hB L Ω t hb V' V' V'' ν' _ (lift_to_extended_index W') (by rw [lin_indep_bound]; exact hν') hi'
  rw [homogeneous_submodule_as_span] at moller_column_decomposition
  rw [lin_indep_bound] at modular_difference_expression_derivative
  have h_deformation := span_prod_append homogeneous_submodule_as_span lin_indep_bound
  have hA : admissible_norm (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') := by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨r, e, hs, he⟩ := hν.1 b
      obtain ⟨r', e', hs', coroot_commutes_with_other_e⟩ := hν'.1 b
      exact ⟨r + r', prod_basis_append e e', span_prod_append hs hs', orthogonal_basis_prod he coroot_commutes_with_other_e⟩
    · have := N₁.2
      have := N₂.2
      let N : finite_intermediate_fields L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      refine ⟨N, _, prod_basis_append (lift_to_extended_index W) (lift_to_extended_index W'), h_deformation,
        orthogonality_prod (orthogonality_monotone_in_N (N' := N) le_sup_left hr1)
          (orthogonality_monotone_in_N (N' := N) le_sup_right norm_inv_two_real_le_one), ?_⟩
      obtain ⟨a, ha, hp⟩ := hML.both _ _ h_eq_image surj_witness_2
      exact ⟨a, ha, fun b hb => orthogonal_basis_prod (hp b hb).1 (hp b hb).2⟩
  refine ⟨hA, ?_⟩
  obtain ⟨-, h_poly_expr, -, -⟩ := hB L Ω t hb (V × V') V' V'' _ _ (prod_basis_append (lift_to_extended_index W) (lift_to_extended_index W'))
    (by rw [h_deformation]; exact hA) (linear_independent_prod_append hi hi')
  rw [h_deformation] at h_poly_expr
  rw [h_poly_expr, moller_column_decomposition, modular_difference_expression_derivative, ← hML.integral_axioms_2.add _ _ hs1 pfaffian_as_determinant_of_submatrix]
  congr 1
  funext b
  exact lattice_invariant_additive hN (hν.1 b) (hν'.1 b) hi hi' homogeneous_submodule_as_span lin_indep_bound

end bounded_height_framework.reduced_basis_valuation
