module
public import Proofs.conj_derivation_linear_map
public import Proofs.alg_equiv_ring_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem linear_dependence_decomposition_galois_descent_and_iterated_approximation {E L : Type} [Field E] [Field L] [Algebra E L] {g p : ℕ}
    (lam : Fin p → Fin g → E) (x : Fin g → L) (hx : ∀ b, ∑ a, lam b a • x a = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (y : ι → Fin g → E), (∀ j b, ∑ a, lam b a * y j a = 0) ∧
      x = ∑ j, c j • fun a => algebraMap E L (y j a) := by
  classical
  let B := Module.Basis.ofVectorSpace E L
  let s := Finset.univ.biUnion fun a => (B.repr (x a)).support
  refine ⟨s, inferInstance, fun j => B j, fun j a => B.repr (x a) j, fun j b => ?_, ?_⟩
  · have h := congrArg (fun u => B.repr u j) (hx b)
    simpa [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] using h
  · funext a
    have hs : (B.repr (x a)).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun a => (B.repr (x a)).support) (Finset.mem_univ a)
    conv_lhs => rw [← B.linearCombination_repr (x a), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs (fun i c => c • B i) (fun i _ => zero_smul E (B i))]
    rw [Finset.sum_apply, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def, mul_comm]

theorem algebraicity_via_derivations (h_transfer_10 : derivation_lie_algebra_galois) (S : number_field_setup) {Ω₁ : Type} [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {n p : ℕ} (hn : 0 < n)
    (lam : Fin p → Fin S.ω.g → S.E) (tree_truncation_data : Fin n → S.G.pointed_stalk_hom Ω₁)
    (hframe : ∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, lam b a * v a = 0) ↔
      ∃ D : Derivation S.E Ω₁ Ω₁, S.derivation_component D (tree_truncation_data ⟨0, hn⟩) = fun a => algebraMap S.E Ω₁ (v a))
    {q : ℕ} (e : Fin q → Fin n × Fin p → Ω₁) (h_partition_block : Fin q → Fin n × Fin p)
    (h_intro_62 : ∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1) a))
    (h_deformation : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1) a), v = ∑ t, v (h_partition_block t) • e t)
    (z : Ω₁) (hz : ∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, lam b a • S.derivation_component D (tree_truncation_data ⟨0, hn⟩) a = 0) → D z = 0) :
    IsAlgebraic (gen fun pair_index : Fin q × (Fin n × Fin p) => e pair_index.1 pair_index.2) z := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin n × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [prop_main_implication_group2.extended_derivation_additive, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [prop_main_implication_group2.derivation_smul_eq_smul_map, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have hW : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
      ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1) a), ∃ D, W D = v := by
    intro v boolean_component_weight
    change v ∈ Submodule.span Ω₁ (Set.range W) at boolean_component_weight
    rw [← LinearMap.coe_range, Submodule.span_eq] at boolean_component_weight
    exact boolean_component_weight
  obtain ⟨Y, h_r_bound_le_qy, h_bound_plus_kappa⟩ := h_transfer_10 S Ω₁ n p tree_truncation_data lam
  have h_y_algebraic : ∀ y ∈ Y, IsAlgebraic (gen fun pair_index : Fin q × (Fin n × Fin p) => e pair_index.1 pair_index.2) y := by
    intro y hy
    refine fixed_field_implies_algebraic _ y fun s hs => h_r_bound_le_qy s (fun D => ?_) y hy
    have hsum := h_deformation (W D) (Submodule.subset_span ⟨D, rfl⟩)
    obtain ⟨D', hD'⟩ := hW (∑ t, s (W D (h_partition_block t)) • e t)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_intro_62 t))
    refine ⟨D', ?_⟩
    funext i
    change s (W D i) = W D' i
    rw [hD']
    conv_lhs => rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [hs (t, i)]
  have h_claim : ∀ (D : Derivation S.E Ω₁ Ω₁) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.derivation_component D (tree_truncation_data i0) a = algebraMap S.E Ω₁ (v b)) → ∀ b, v b = 0 := by
    intro D v boolean_component_weight b
    obtain ⟨u', hu'⟩ := prop_main_implication_group2.solution_descent_field_extension lam v (S.derivation_component D (tree_truncation_data i0)) boolean_component_weight
    have hk : ∀ b, ∑ a, lam b a • (S.derivation_component D (tree_truncation_data i0) a - algebraMap S.E Ω₁ (u' a)) = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E Ω₁ (u' a) = algebraMap S.E Ω₁ (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, boolean_component_weight b, h1, sub_self]
    obtain ⟨ι, _, c, y, hy, hxy⟩ :=
      linear_dependence_decomposition_galois_descent_and_iterated_approximation lam (fun a => S.derivation_component D (tree_truncation_data i0) a - algebraMap S.E Ω₁ (u' a)) hk
    choose degree_bound_with_growth h_deriv_bound_4 using fun j => (hframe (y j)).1 (hy j)
    have hconst : S.derivation_component (D - ∑ j, c j • degree_bound_with_growth j) (tree_truncation_data i0) = fun a => algebraMap S.E Ω₁ (u' a) := by
      change prop_main_implication_group2.derivation_to_linear_map_ultrafilter_companion_and_periodicity S (tree_truncation_data i0) (D - ∑ j, c j • degree_bound_with_growth j) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.derivation_component D (tree_truncation_data i0) - ∑ j, c j • S.derivation_component (degree_bound_with_growth j) (tree_truncation_data i0) = _
      simp only [h_deriv_bound_4]
      funext a
      have h := congrFun hxy a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h ⊢
      linear_combination h
    rw [← hu' b]
    exact (hframe u').2 ⟨_, hconst⟩ b
  have hμ : ∀ b, ∀ v : Fin n × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E Ω₁ (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h_claim D (fun b' => v (i0, b')) (fun b' => congrFun hD (i0, b')) b
  choose N tb yb halg hrep using fun b => h_bound_plus_kappa _ (hμ b)
  set expression_valuation_geometric_conditions_7 := fun pair_index : Fin q × (Fin n × Fin p) => e pair_index.1 pair_index.2
  have : CharZero (gen expression_valuation_geometric_conditions_7) := charZero_of_injective_algebraMap (algebraMap ℚ (gen expression_valuation_geometric_conditions_7)).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish fun D => ?_
  have hE : ∀ c : S.E, D (algebraMap S.E Ω₁ c) = 0 := fun c =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D
      (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := Ω₁)).tower_top (gen expression_valuation_geometric_conditions_7))
  let D' : Derivation S.E Ω₁ Ω₁ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hE, smul_zero, add_zero,
          smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have log_height_nonneg_4 : ∀ y ∈ (Y : Set Ω₁), D' y = 0 := fun y hy => derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D (h_y_algebraic y hy)
  have hy0 : ∀ b j, D' (yb b j) = 0 := fun b j =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D' log_height_nonneg_4 (halg b j).2
  refine hz D' fun b => ?_
  have h := hrep b D'
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  simp [hy0]

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
