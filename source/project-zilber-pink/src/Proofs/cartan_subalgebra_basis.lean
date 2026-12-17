import Mathlib

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.M
open Matrix LieAlgebra LieModule LieSubalgebra Set
open AddSubgroup renaming closure → cl, subset_closure → sc, closure_le → limit_height_le_a
variable {K 𝔤 ι : Type} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] {H : LieSubalgebra K 𝔤} [Fintype ι] (b : Basis ι H) {x : 𝔤}

inductive monic_weighted_homogeneous_structure (e : ι → 𝔤) : 𝔤 → Prop
  | g (i : ι) : monic_weighted_homogeneous_structure e (e i)
  | s (i : ι) {x : 𝔤} : monic_weighted_homogeneous_structure e x → monic_weighted_homogeneous_structure e ⁅e i, x⁆
theorem bracket_eigenvalue_on_generated (m : monic_weighted_homogeneous_structure b.e x) (j : ι) : ∃ c : ℤ, ⁅b.h j, x⁆ = c • x := by
  induction m with
  | g i => exact ⟨_, b.lie_h_e i j⟩
  | s i _ ih => exact ih.elim fun c e => ⟨b.A i j + c, by rw [leibniz_lie, b.lie_h_e, e, zsmul_lie, lie_zsmul, add_smul]⟩
omit [Fintype ι] in
theorem eigenvalue_of_commuting_elements {e : ι → 𝔤} {ρ : 𝔤} (a : ∀ i, ⁅ρ, e i⁆ = e i) (m : monic_weighted_homogeneous_structure e x) : ∃ k : ℕ, ⁅ρ, x⁆ = (k + 1 : K) • x := by
  induction m with
  | g i => exact ⟨0, by simp [a]⟩
  | s i _ ih => exact ih.elim fun k e => ⟨k + 1, by rw [leibniz_lie, a, e, lie_smul]; push_cast; module⟩
theorem bracket_closure_in_subgroup {s : Set 𝔤} {T : AddSubgroup 𝔤} (h : ∀ y ∈ s, ⁅x, y⁆ ∈ T) : ∀ y ∈ cl s, ⁅x, y⁆ ∈ T :=
  (limit_height_le_a (T.comap (LieAlgebra.ad ℤ 𝔤 x).toAddMonoidHom)).2 h
theorem bracket_generator_in_subgroup {T : AddSubgroup 𝔤} (a : ∀ j, b.h j ∈ T) (a' : ∀ x, monic_weighted_homogeneous_structure b.e x → x ∈ T) (m : monic_weighted_homogeneous_structure b.e x) (j : ι) : ⁅b.f j, x⁆ ∈ T := by
  refine (limit_height_le_a (k := range b.h ∪ {x | monic_weighted_homogeneous_structure b.e x}) T).2 (union_subset (range_subset_iff.2 a) a') ?_
  have k : ∀ i, ⁅b.f j, b.e i⁆ = 0 ∨ ⁅b.f j, b.e i⁆ = -b.h j := fun i => (em' (j = i)).imp (b.symm.lie_e_f_ne j i)
    fun e : j = i => e ▸ (b.sl2 j).symm.lie_e_f
  induction m with
  | g i => exact (k i).elim (· ▸ zero_mem _) (· ▸ neg_mem (sc (.inl ⟨j, rfl⟩)))
  | s i m ih =>
    rw [leibniz_lie]
    refine add_mem ?_ (bracket_closure_in_subgroup ?_ _ ih)
    · obtain ⟨c, e⟩ := bracket_eigenvalue_on_generated b m j
      rcases k i with k | k <;> rw [k]
      exacts [by rw [zero_lie]; exact zero_mem _, by rw [neg_lie, e]; exact neg_mem (zsmul_mem (sc (.inr m)) c)]
    · rintro _ (⟨l, rfl⟩ | m)
      exacts [by rw [← lie_skew, b.lie_h_e]; exact neg_mem (zsmul_mem (sc (.inr (.g i))) _),
        sc (.inr (m.s i))]
theorem torus_is_cartan_subalgebra (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) : H.IsCartanSubalgebra :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  ⟨inferInstance, le_antisymm (fun y m => a' y fun x k => a x k _ ((mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
variable [CharZero K] [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
include b in
theorem rational_basis_with_special_structure {n : ℕ} (d : Module.finrank K 𝔤 = n) : ∃ B : Module.Basis (Fin n) K 𝔤, (∀ i j k, ∃ q : ℚ, B.repr ⁅B i, B j⁆ k = q) ∧
    ∃ S : Set (Fin n), (∀ i ∈ S, B i ∈ H) ∧ (∀ i ∈ S, ∀ j, ∃ c : ℤ, ⁅B i, B j⁆ = c • B j) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, ⁅B i, B j⁆ = 0 := by
  classical
  obtain ⟨s, s1, s2, cancellation_mod_three, cs⟩ : ∃ s : Set 𝔤, range b.h ⊆ s ∧ (∀ x, monic_weighted_homogeneous_structure b.e x → x ∈ s) ∧ (∀ x, monic_weighted_homogeneous_structure b.f x → x ∈ s) ∧
    ∀ x ∈ s, (∃ i, b.h i = x) ∨ monic_weighted_homogeneous_structure b.e x ∨ monic_weighted_homogeneous_structure b.f x := ⟨_, fun _ => .inl, fun _ m => .inr (.inl m), fun _ m => .inr (.inr m),
      fun _ => id⟩
  have t1 := fun j => sc (s1 ⟨j, rfl⟩)
  have t2 := fun x m => sc (s2 x m)
  have sum_bounded_by_next_growth := fun x m => sc (cancellation_mod_three x m)
  have w : ∀ x ∈ s, ∀ j, ∃ c : ℤ, ⁅b.h j, x⁆ = c • x := fun x m j => by
    obtain ⟨i, rfl⟩ | m | m := cs x m
    exacts [⟨0, by rw [b.lie_h_h, zero_smul]⟩, bracket_eigenvalue_on_generated b m j, (bracket_eigenvalue_on_generated b.symm m j).elim fun c e => ⟨-c, by
      rw [neg_smul, ← e]; exact ((congrArg _ (neg_lie _ _)).trans (neg_neg _)).symm⟩]
  have modular_j_invariant_p_integrality_derivatives : ∀ x ∈ s, ∀ j, ⁅x, b.h j⁆ ∈ cl s := fun x m j => (w x m j).elim fun c e => by
    rw [← lie_skew, e]; exact neg_mem (zsmul_mem (sc m) c)
  have monomial_to_poly : ∀ e : ι → 𝔤, (∀ i, ∀ y ∈ cl s, ⁅e i, y⁆ ∈ cl s) → ∀ x, monic_weighted_homogeneous_structure e x → ∀ y ∈ cl s, ⁅x, y⁆ ∈ cl s :=
    fun e a x m => by
    induction m with
    | g i => exact a i
    | s i _ ih => exact fun y k => lie_lie (e i) _ y ▸ sub_mem (a i _ (ih y k)) (ih _ (a i y k))
  have commutator_x : ∀ x ∈ s, ∀ y ∈ cl s, ⁅x, y⁆ ∈ cl s := fun x m => by
    obtain ⟨i, rfl⟩ | m | m := cs x m
    · exact bracket_closure_in_subgroup fun y m => lie_skew (b.h i) y ▸ neg_mem (modular_j_invariant_p_integrality_derivatives y m i)
    all_goals refine monomial_to_poly _ (fun i => bracket_closure_in_subgroup fun y k => ?_) x m; obtain ⟨j, rfl⟩ | k | k := cs y k
    exacts [modular_j_invariant_p_integrality_derivatives _ (s2 _ (.g i)) j, t2 _ (k.s i), bracket_generator_in_subgroup b.symm (fun j => neg_mem (t1 j)) sum_bounded_by_next_growth k i, modular_j_invariant_p_integrality_derivatives _ (cancellation_mod_three _ (.g i)) j,
      bracket_generator_in_subgroup b t1 t2 k i, sum_bounded_by_next_growth _ (k.s i)]
  have sp : ∀ x, (∀ y ∈ s, ⁅x, y⁆ ∈ Submodule.span K s) → ∀ y ∈ Submodule.span K s, ⁅y, x⁆ ∈ Submodule.span K s := fun x a y m =>
    lie_skew y x ▸ neg_mem ((Submodule.span_le (p := (Submodule.span K s).comap (LieAlgebra.ad K 𝔤 x))).2 a m :)
  have top_level_sigma_equals_base : ⊤ ≤ Submodule.span K s := fun x _ => (lieSpan_le (K := ⟨Submodule.span K s, fun {x y} u v => sp y (fun x m => sp x
    (fun y k => (limit_height_le_a (Submodule.span K s).toAddSubgroup).2 Submodule.subset_span (commutator_x x m y (sc k))) y v) x u⟩)).2
    (union_subset (range_subset_iff.2 fun i => Submodule.subset_span (s2 _ (.g i))) (range_subset_iff.2 fun i =>
      Submodule.subset_span (cancellation_mod_three _ (.g i)))) (b.span_ef.ge (mem_top x))
  obtain ⟨B, bound_iterated, k_leq_R_bound⟩ : ∃ B : Module.Basis (Fin n) K 𝔤, range b.h ⊆ range B ∧ ∀ j, B j ∈ s := by
    let B := Module.Basis.extendLe b.linInd.linearIndepOn_id s1 top_level_sigma_equals_base
    exact ⟨B.reindex (B.indexEquiv (Module.finBasisOfFinrankEq K 𝔤 d)), (Module.Basis.subset_extendLe _ s1 top_level_sigma_equals_base).trans
      (B.range_reindex _).ge, fun j => Module.Basis.extendLe_subset _ s1 top_level_sigma_equals_base ((B.range_reindex _).le ⟨j, rfl⟩)⟩
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det (b.A.map (Int.cast : ℤ → K))).2
    (Int.cast_det (R := K) b.A ▸ Int.cast_ne_zero.2 b.nondegen.det_ne_zero).isUnit) 1
  replace hc : ∀ i, ∑ j, c j * b.A i j = 1 := fun i => by simpa [mulVec, dotProduct, mul_comm] using congrFun hc i
  have r : ∀ x, monic_weighted_homogeneous_structure b.e x ∨ monic_weighted_homogeneous_structure b.f x → ∃ k : K, k ≠ 0 ∧ ⁅∑ j, c j • b.h j, x⁆ = k • x := by
    rintro x (m | m)
    · exact (eigenvalue_of_commuting_elements (fun i => by simp [sum_lie, b.lie_h_e, ← Int.cast_smul_eq_zsmul K, smul_smul, ← Finset.sum_smul, hc]) m).elim
        fun k e => ⟨_, Nat.cast_add_one_ne_zero k, e⟩
    · exact (eigenvalue_of_commuting_elements (ρ := -∑ j, c j • b.h j) (fun i => by
        simp [sum_lie, b.lie_h_f, ← Int.cast_smul_eq_zsmul K, smul_smul, ← Finset.sum_smul, hc]) m).elim
        fun k e => ⟨_, neg_ne_zero.2 (Nat.cast_add_one_ne_zero k), by rw [neg_smul, ← e, neg_lie, neg_neg]⟩
  let Q := (Rat.castHom K).fieldRange
  have uniform_zero_bound_2 : ∀ j, ∀ y ∈ cl s, killingForm K 𝔤 (b.h j) y ∈ Q := fun j =>
    (limit_height_le_a (Q.toAddSubgroup.comap (killingForm K 𝔤 (b.h j)).toAddMonoidHom)).2 fun y m => by
      change killingForm K 𝔤 (b.h j) y ∈ Q
      obtain ⟨i, rfl⟩ | m := cs y m
      · choose z hz using fun k => w _ (k_leq_R_bound k)
        rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K B]
        exact sum_mem fun k _ => by simpa [LinearMap.toMatrix_apply, hz] using mul_mem (intCast_mem Q _) (intCast_mem Q _)
      · obtain ⟨k, n, e⟩ := r y m
        have := traceForm_apply_lie_apply K 𝔤 𝔤 (b.h j) (∑ j, c j • b.h j) y
        rw [e, show ⁅b.h j, ∑ j, c j • b.h j⁆ = 0 by simp [lie_sum, b.lie_h_h], map_zero, map_smul] at this
        exact ((smul_eq_zero.1 this.symm).resolve_left n).symm ▸ zero_mem Q
  have km : ∀ b' : Basis ι H, (∀ j, ∀ y ∈ cl s, killingForm K 𝔤 (b'.h j) y ∈ Q) → (∀ i, b'.e i ∈ s) → ∀ x, monic_weighted_homogeneous_structure b'.e x →
      ∀ y ∈ cl s, killingForm K 𝔤 x y ∈ Q := fun b' a a' x m => by
    induction m with
    | g i =>
      intro y k
      have := div_mem (a i _ (commutator_x _ (a' i) y k)) (natCast_mem Q 2)
      rwa [← traceForm_apply_lie_apply, (b'.sl2 i).lie_h_e_smul K, map_smul, LinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ two_ne_zero] at this
    | s i _ ih => exact fun y k => traceForm_apply_lie_apply' K 𝔤 𝔤 (b'.e i) _ y ▸ neg_mem (ih _ (commutator_x _ (a' i) y k))
  have real_inner_product_compatibility : ∀ j, ∀ y ∈ cl s, ∃ q : ℚ, (q : K) = killingForm K 𝔤 (B j) y := fun j => by
    obtain ⟨i, e⟩ | m | m := cs _ (k_leq_R_bound j)
    exacts [e ▸ uniform_zero_bound_2 i, km b uniform_zero_bound_2 (fun i => s2 _ (.g i)) _ m, km b.symm (fun j y k => by simpa using uniform_zero_bound_2 j y k)
      (fun i => cancellation_mod_three _ (.g i)) _ m]
  choose G g using fun i j => real_inner_product_compatibility i _ (sc (k_leq_R_bound j))
  have nd : ∀ y, (∀ j, killingForm K 𝔤 (B j) y = 0) → y = 0 := fun y k => (IsKilling.ker_killingForm_eq_bot K 𝔤).le
    (B.ext fun j => (traceForm_comm K 𝔤 𝔤 _ _).trans (k j))
  have e2_product_positive : ∀ (u : Fin n → ℚ) j, killingForm K 𝔤 (B j) (∑ k, (u k : K) • B k) = (of G *ᵥ u) j := fun u j => by
    simp [mulVec, dotProduct, g, mul_comm]
  refine ⟨B, fun i j k => ?_, {i | B i ∈ range b.h}, fun i ⟨l, e⟩ => e ▸ (b.h' l).2, fun i ⟨l, e⟩ j => e ▸ w _ (k_leq_R_bound j) l, fun j =>
    ⟨fun ⟨l, e⟩ i ⟨l', e'⟩ => e ▸ e' ▸ b.lie_h_h _ _, fun a => (cs _ (k_leq_R_bound j)).resolve_right fun m => ?_⟩⟩
  · choose v boolean_component_weight using fun k => real_inner_product_compatibility k _ (commutator_x _ (k_leq_R_bound i) _ (sc (k_leq_R_bound j)))
    obtain ⟨u, rfl⟩ := LinearMap.surjective_of_injective (f := (of G).mulVecLin) ((injective_iff_map_eq_zero _).2 fun u e =>
      funext fun k => Rat.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 B.linearIndependent _ (nd _ fun j =>
        (e2_product_positive u j).trans (Rat.cast_eq_zero.2 (congrFun e j))) k)) v
    exact ⟨u k, by rw [sub_eq_zero.1 (nd (⁅B i, B j⁆ - ∑ k, (u k : K) • B k) fun l => by
      rw [map_sub, e2_product_positive, ← boolean_component_weight]; exact sub_self _), B.repr_sum_self]⟩
  · obtain ⟨k, n, e⟩ := r _ m
    refine smul_ne_zero n (B.ne_zero j) (e.symm.trans ((sum_lie _ _ _).trans (Finset.sum_eq_zero fun l _ => ?_)))
    obtain ⟨i, o⟩ := bound_iterated ⟨l, rfl⟩
    rw [smul_lie, ← o, a i ⟨l, o.symm⟩, smul_zero]
theorem cartan_subalgebra_basis_decomposition [IsAlgClosed K] (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) {n : ℕ}
    (d : Module.finrank K 𝔤 = n) : ∃ (B : Module.Basis (Fin n) K 𝔤) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (S : Set (Fin n)),
    (∀ i j, ⁅B i, B j⁆ = ∑ k, (c i k j : K) • B k) ∧ (∀ i ∈ S, B i ∈ H ∧ (c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, c i j j = 0 := by
  have := torus_is_cartan_subalgebra a a'
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree K 𝔤
  obtain ⟨B, q, S, s0, s1, s2⟩ := rational_basis_with_special_structure (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).choose d
  choose q hq using q
  obtain ⟨⟨N, n0⟩, z⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun t : Fin n × Fin n × Fin n => q t.1 t.2.1 t.2.2
  replace n0 : (N : K) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero n0)
  choose c hc using fun i k j => z (i, j, k)
  replace hc : ∀ i k j, (c i k j : K) = N * B.repr ⁅B i, B j⁆ k := fun i k j => by
    simpa [hq] using congrArg (Rat.cast : ℚ → K) (hc i k j)
  refine ⟨B.isUnitSMul fun _ => n0.isUnit, fun i => of (c i), S, fun i j => ?_, fun i m => ⟨?_, fun k j d =>
    Int.cast_eq_zero.1 ((hc i k j).trans ?_)⟩, fun j => (s2 j).trans (forall₂_congr fun i m => ?_)⟩
  · simp only [Module.Basis.isUnitSMul_apply, of_apply, hc, smul_lie, lie_smul]
    conv_lhs => rw [← B.sum_repr ⁅B i, B j⁆, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by module
  · rw [Module.Basis.isUnitSMul_apply]; exact H.smul_mem _ (s0 i m)
  · obtain ⟨t, l⟩ := s1 i m j
    simp [l, d, -zsmul_eq_mul]
  · obtain ⟨t, l⟩ := s1 i m j
    change _ ↔ c i j j = 0
    rw [← Int.cast_eq_zero (α := K), hc i j j, l, ← Int.cast_smul_eq_zsmul K]
    simp [n0, B.ne_zero]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.M
