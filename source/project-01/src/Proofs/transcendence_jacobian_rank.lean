import Proofs.transcendence_degree_derivations_2
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.W.descent_approximation_framework
open MvPolynomial Set Matrix

variable {k : Type} [Field k] {N r : ℕ}

theorem eval_zero_implies_coefficient_zero {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (t : Algebra.trdeg k A ≤ r) (y : Fin N → A)
    (l : Fin (r + 1) → MvPolynomial (Fin N) k) : ∃ R : MvPolynomial (Fin (r + 1)) k, R ≠ 0 ∧ aeval y (aeval l R) = 0 := by
  by_contra q
  have := (algebraicIndependent_iff.2 fun R z => by_contra fun cross_ratio_field =>
    q ⟨R, cross_ratio_field, (comp_aeval_apply l (aeval y : _ →ₐ[k] A) R).trans z⟩).cardinalMk_le_trdeg.trans t
  rw [Cardinal.mk_fin, Nat.cast_le] at this
  omega

theorem linear_map_preserves_reduction {f : MvPolynomial (Fin N) k} (h : f.IsHomogeneous 1) : ∃ a : Fin N → k, ∑ j, a j • X j = f := by
  rwa [← Submodule.mem_span_range_iff_exists_fun, ← homogeneousSubmodule_one_eq_span_X]

theorem span_set {I P : Ideal (MvPolynomial (Fin N) k)} [P.IsPrime] (le : I ≤ P) (sat : ∀ f ∈ P, ∀ l, ∃ e, X l ^ e * f ∈ I) {o : Fin N}
    (x0 : X o ∉ P) (sum_is_type_fn : ∀ (L : Type) [Field L] (φ : k →+* L) (x : Fin N → L), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
      ∃ w : Fin r → Fin N → L, ∀ v : Fin N → L, (∀ f ∈ I, ∑ i, eval₂ φ x (pderiv i f) * v i = 0) → v ∈ Submodule.span L (range w))
    (l : Fin (r + 1) → MvPolynomial (Fin N) k) (hl : (l 0).IsHomogeneous 1) :
    ∃ R : MvPolynomial (Fin (r + 1)) k, R ≠ 0 ∧ aeval l R ∈ I := by
  obtain ⟨L, _, _, y, top, hy, -⟩ := diophantine_approximation_and_covering.exists_field_with_adjoin_eq_top_and_trdeg_bound (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  replace hy : ∀ f, aeval y f = 0 ↔ f ∈ P := fun f => (hy f).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨w, hw⟩ := sum_is_type_fn L (algebraMap k L) y (fun z => x0 ((hy _).1 (by rw [aeval_X, z]; rfl))) fun f m => (hy f).2 (le m)
  obtain ⟨R, cross_ratio_field, h⟩ := eval_zero_implies_coefficient_zero ((diophantine_approximation_and_covering.up top w fun δ => hw _ fun f m =>
    (diophantine_approximation_and_covering.shift_deriv δ y f).symm.trans (by rw [(hy f).2 (le m), map_zero])).trans_eq (by simp)) y l
  obtain ⟨a, ha⟩ := linear_map_preserves_reduction hl
  obtain ⟨e, he⟩ : l 0 ∈ (I.colon {aeval l R}).radical := ha ▸ sum_mem fun j _ => by
    rw [smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ ((sat _ ((hy _).1 h) j).imp fun _ => Submodule.mem_colon_singleton.2)
  exact ⟨X 0 ^ e * R, mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) cross_ratio_field, by
    rw [map_mul, map_pow, aeval_X]; exact Submodule.mem_colon_singleton.1 he⟩

theorem stab_union (I : Ideal (MvPolynomial (Fin N) k)) (w : Fin r → Fin N → k) (hI : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I)
    (hk : ∀ P : Fin N → MvPolynomial (Fin r) k, (∀ i, (P i).IsHomogeneous 1) → ∀ f : MvPolynomial (Fin N) k, aeval P f = 0 →
      ∀ m, aeval P (homogeneousComponent m f) = 0) :
    ∃ J ≤ I, (∀ f ∈ J, ∀ m, homogeneousComponent m f ∈ J) ∧ (∀ x ∈ Submodule.span k (range w), ∀ f ∈ J, eval x f = 0) ∧
      ∀ l : Fin (r + 1) → MvPolynomial (Fin N) k, (∃ R : MvPolynomial (Fin (r + 1)) k, R ≠ 0 ∧ aeval l R ∈ I) →
        ∃ R : MvPolynomial (Fin (r + 1)) k, R ≠ 0 ∧ aeval l R ∈ J := by
  let P : Fin N → MvPolynomial (Fin r) k := fun i => ∑ j, C (w j i) * X j
  refine ⟨I ⊓ RingHom.ker (aeval P : _ →ₐ[k] _), inf_le_left, fun f m d => ⟨hI f m.1 d, ?_⟩, fun x m f q => ?_,
    fun l ⟨R, cross_ratio_field, h⟩ => ?_⟩
  · exact hk P (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) f m.2 d
  · obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 m
    have := (comp_aeval_apply P (aeval t : _ →ₐ[k] k) f).symm.trans ((congrArg _ q.2).trans (map_zero _))
    rwa [show (fun i => aeval t (P i)) = ∑ i, t i • w i from funext fun i => by simp [P, mul_comm]] at this
  · obtain ⟨R', h_floor_diff, h'⟩ := eval_zero_implies_coefficient_zero (r := r) (by simp) P l
    exact ⟨R * R', mul_ne_zero cross_ratio_field h_floor_diff, by
      rw [map_mul]; exact ⟨Ideal.mul_mem_right _ _ h, Ideal.mul_mem_left _ _ h'⟩⟩

theorem extend_derivations_to_adjoin {w : Fin r → Fin N → k} (li : LinearIndependent k w) (l : Fin r → MvPolynomial (Fin N) k)
    (hl : ∀ i, (l i).IsHomogeneous 1) (h : ∀ x ∈ Submodule.span k (range w), x ≠ 0 → ∃ i, eval x (l i) ≠ 0) :
    ∃ (g : GL (Fin N) k) (κ : Fin (N - r) → Fin N), κ.Injective ∧ ∀ (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K),
      (g.val.map φ *ᵥ x = 0 → x = 0) ∧ ((∀ i ∉ range κ, x i = 0) → ∀ i, eval₂ φ (g.val.map φ *ᵥ x) (l i) = 0) := by
  choose a ha using fun i => linear_map_preserves_reduction (hl i)
  have ev : ∀ (K : Type) [Field K] (φ : k →+* K) (y : Fin N → K) i, eval₂ φ y (l i) = ((of a).map φ *ᵥ y) i := fun K _ φ y i => by
    rw [← ha, eval₂_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_C_mul, eval₂_mul, eval₂_C, eval₂_X]; rfl
  have le : r ≤ N := by simpa using li.fintype_card_le_finrank
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := k) (M := LinearMap.ker (of a).mulVecLin) (n := N - r) (by
    have p := (of a).mulVecLin.finrank_range_add_finrank_ker
    have q := (LinearMap.range (of a).mulVecLin).finrank_le
    rw [Module.finrank_fin_fun] at p q
    omega)
  have s := (hb.map' _ (Submodule.ker_subtype _)).sum_type li (Submodule.disjoint_def.2 fun x p q => by_contra fun z => by
    obtain ⟨i, hi⟩ := h x q z
    exact hi ((ev k (RingHom.id k) x i).trans
      (congrFun (Submodule.span_le.2 (range_subset_iff.2 fun j => (b j).2) p) i)))
  let e : Fin (N - r) ⊕ Fin r ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel le))
  obtain ⟨g, hg⟩ := (linearIndependent_cols_iff_isUnit (A := (of (Sum.elim (Subtype.val ∘ b) w ∘ e.symm))ᵀ)).1
    (s.comp _ e.symm.injective)
  refine ⟨g, e ∘ Sum.inl, e.injective.comp Sum.inl_injective, fun K _ φ x => ⟨fun z => ?_, fun z i => ?_⟩⟩
  · exact mulVec_injective_iff_isUnit.2 (g.isUnit.map φ.mapMatrix) (z.trans (mulVec_zero _).symm)
  · rw [ev, mulVec_mulVec, ← Matrix.map_mul]
    change ∑ j, φ ((of a * g.val) i j) * x j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases m : j ∈ range (e ∘ Sum.inl)
    · obtain ⟨t, rfl⟩ := m
      refine mul_eq_zero_of_left ((congrArg φ ?_).trans (map_zero φ)) _
      rw [hg, mul_apply]
      simp only [transpose_apply, of_apply, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      exact congrFun (b t).2 i
    · exact mul_eq_zero_of_right _ (z j m)

end ideal_saturation_main_theorems.W.descent_approximation_framework
