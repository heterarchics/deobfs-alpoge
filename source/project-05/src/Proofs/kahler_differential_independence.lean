module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point
public import Proofs.derivation_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace implication_to_covering

private theorem kaehler_independent_implies_algebraically_independent {k K : Type} [Field k] [CharZero k]
    [Field K] [CharZero K] [Algebra k K] {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent K fun l ↦ KaehlerDifferential.D k K (x l)) :
    AlgebraicIndependent ℚ x := by
  classical
  set v : Fin n → Ω[K⁄k] := fun l ↦ KaehlerDifferential.D k K (x l)
  have hs := hx.linearIndepOn_id
  let b := Basis.extend hs
  have hmem : ∀ l, v l ∈ hs.extend (Set.subset_univ _) := fun l ↦ Basis.subset_extend hs ⟨l, rfl⟩
  let E : Fin n → Derivation k K K := fun l ↦
    (b.coord ⟨v l, hmem l⟩).compDer (KaehlerDifferential.D k K)
  refine bounded_height_framework.V.chart_data_matrix_quadratic_forms.algebraic_independent_via_derivations_height_bound_specialization x
    (fun l ↦ (E l).restrictScalars ℚ) fun j i ↦ ?_
  have hb : b ⟨v j, hmem j⟩ = v j := Basis.extend_apply_self hs _
  change b.coord ⟨v i, hmem i⟩ (v j) = _
  rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  simp only [Subtype.mk.injEq, hx.injective.eq_iff]

private theorem adjoin_subset_intermediate_field {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    (L : IntermediateField ℚ K) (hk : ∀ a : k, algebraMap k K a ∈ L) {S : Set K}
    (hS : S ⊆ L) {f : K} (hf : f ∈ Algebra.adjoin k S) : f ∈ L :=
  Algebra.adjoin_induction (fun _ h ↦ hS h) hk (fun _ _ _ _ ↦ L.add_mem)
    (fun _ _ _ _ ↦ L.mul_mem) hf

private theorem divisor_local_nonvanishing {k : Type} [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) {ι : Type} [Finite ι]
    (D : ι → V.divisor_data) (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 ∧ ∀ a, (D a).ratio_regular_on_affine U ((D a).eqn x) := by
  choose O h_x_ne_zero hO using fun a ↦ (D a).locally x
  have hopen : IsOpen (⋂ a, (O a : Set V.X)) := isOpen_iInter_of_finite fun a ↦ (O a).isOpen
  have hx : x ∈ ⋂ a, (O a : Set V.X) := Set.mem_iInter.2 h_x_ne_zero
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, alg_map_in_oval⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open hx hopen
  exact ⟨⟨W, hW⟩, hxW, fun a y hy ↦ hO a y (Set.mem_iInter.1 (alg_map_in_oval hy) a)⟩

end implication_to_covering

open implication_to_covering in
theorem primitive_element_and_kahler_differential_chain : implication_to_covering := by
  intro hprim hypothesis_name fraction_surj hbasis k _ _ V ι _ D
  classical
  obtain ⟨θ, h_siegel_exists, hθ⟩ := hprim k
  have h_mul_le_pow : (θ : k) ≠ 0 := fun h ↦ h_siegel_exists (by exact_mod_cast h)
  set c : V.K := algebraMap k V.K (θ : k) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (map_ne_zero_iff _ (algebraMap k V.K).injective).2 h_mul_le_pow
  choose W hxW h_t_prop using divisor_local_nonvanishing V D
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ ((W x).1 : Set V.X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxW x⟩)
  set q := T.card
  let pt : Fin (q + 1) → V.X := Fin.cons (genericPoint V.X) fun i ↦ (T.equivFin.symm i : V.X)
  let U : Fin (q + 1) → V.X.affineOpens := fun i ↦ W (pt i)
  have kernel_nonzero : ∀ i, ∃ x, x ∈ (U i).1 := fun i ↦ ⟨pt i, hxW _⟩
  choose h_proj_onto_lie binary_op_e_definable h_is_integral_6 using fun i ↦ hypothesis_name k V (U i) (kernel_nonzero i)
  set S := Finset.univ.sup h_proj_onto_lie
  have h_sym_in_implies : ∀ i, h_proj_onto_lie i ≤ S := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let t : Fin (q + 1) → Fin (S + 1) → V.K := fun i j ↦
    if h : (j : ℕ) < h_proj_onto_lie i then (if binary_op_e_definable i ⟨j, h⟩ = 0 then 1 else binary_op_e_definable i ⟨j, h⟩) else c
  have hadj : ∀ i, Algebra.adjoin k (Set.range (t i)) = Algebra.adjoin k (Set.range (binary_op_e_definable i)) := by
    intro i
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      simp only [t]
      split_ifs
      · exact one_mem _
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact Subalgebra.algebraMap_mem _ _
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      by_cases h0 : binary_op_e_definable i j = 0
      · rw [h0]
        exact zero_mem _
      · have hj : (j : ℕ) < S + 1 := Nat.lt_succ_of_le ((Nat.le_of_lt j.2).trans (h_sym_in_implies i))
        refine Algebra.subset_adjoin ⟨⟨j, hj⟩, ?_⟩
        simp [t, j.2, h0]
  have h_analytic_at_2 : ∀ i, valuation_structure_polynomial_separation_degree (U i) (t i) := fun i f ↦ (h_is_integral_6 i f).trans (by rw [hadj])
  obtain ⟨I, hI, -⟩ := hbasis k V (U 0) (S + 1) (t 0) (pt 0) (h_analytic_at_2 0) (hxW _)
  refine ⟨q, S + 1,
    { U := U, t := t, base := I, covers := ?_, psi_eval_dense_set_cover_map := h_analytic_at_2, ne_zero := ?_,
      unit_ratio_nonvanishing := ?_, independent := kaehler_independent_implies_algebraically_independent _ hI },
    kernel_nonzero, fun a i ↦ ⟨(D a).eqn (pt i), h_t_prop _ a⟩⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    refine ⟨(T.equivFin ⟨y, hy⟩).succ, ?_⟩
    simpa [U, pt] using hxy
  · intro i j
    simp only [t]
    split_ifs with h1 h2
    · exact one_ne_zero
    · exact h2
    · exact hc0
  · set L := IntermediateField.adjoin ℚ (Set.range (t 0))
    have supported_by_k : c ∈ L := by
      refine IntermediateField.subset_adjoin ℚ _ ⟨⟨S, Nat.lt_succ_self S⟩, ?_⟩
      have : ¬ S < h_proj_onto_lie 0 := not_lt.2 (h_sym_in_implies 0)
      simp [t, this]
    have algebra_map_mem_2 : ∀ a : k, algebraMap k V.K a ∈ L := by
      let φ : k →ₐ[ℚ] V.K := IsScalarTower.toAlgHom ℚ k V.K
      have hle : IntermediateField.adjoin ℚ {(θ : k)} ≤ L.comap φ :=
        IntermediateField.adjoin_simple_le_iff.2 supported_by_k
      intro a
      exact hle (hθ ▸ IntermediateField.mem_top)
    change L = ⊤
    refine eq_top_iff.2 fun f _ ↦ ?_
    obtain ⟨a, b, hab, hb, hbf⟩ := fraction_surj k V (U 0) (genericPoint V.X) f
      (generic_point_in_nonempty_open (hxW (pt 0))) (generic_point_defined_everywhere f)
    have hmem : ∀ g : V.K, (∀ y ∈ (U 0).1, formally_rational_at_point y g) → g ∈ L := fun g hg ↦
      adjoin_subset_intermediate_field L algebra_map_mem_2
        (by rintro _ ⟨j, rfl⟩; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
        ((h_analytic_at_2 0 g).1 hg)
    have hfab : f = a / b := eq_div_of_mul_eq hb.1 (by rw [mul_comm]; exact hbf)
    rw [hfab]
    exact L.div_mem (hmem a fun y hy ↦ (hab y hy).1) (hmem b fun y hy ↦ (hab y hy).2)

end bounded_height_framework.distance_completeness
