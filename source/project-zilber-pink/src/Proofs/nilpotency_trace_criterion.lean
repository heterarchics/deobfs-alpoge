import Proofs.lie_normalizer_transfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]

section
open Algebra LieAlgebra LinearMap Module.End Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
theorem jacobson_nilpotency_criterion [IsAlgClosed K] {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (x : End K M)
    (B : Submodule K (End K M)) (hB : ∀ z ∈ B, x * z - z * x ∈ B)
    (h : ∀ y, (∀ z ∈ B, y * z - z * y ∈ B) → LinearMap.trace K M (x * y) = 0) : _root_.IsNilpotent x := by
  obtain ⟨ν, n1, s, c, shift_two, s1, e⟩ := x.exists_isNilpotent_isSemisimple
  replace c : Commute ν s := commute_of_mem_adjoin_singleton_of_commute c (commute_of_mem_adjoin_self n1).symm
  classical
  have d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top s.eigenspaces_iSupIndep s1.iSup_eigenspace_eq_top
  obtain ⟨I, v, μ, hs⟩ : ∃ (I : Type) (v : Basis I K M) (μ : I → K), ∀ i, s (v i) = μ i • v i :=
    ⟨_, d.collectedBasis fun μ => finBasis K _, Sigma.fst, fun i => mem_eigenspace_iff.1 (d.collectedBasis_mem _ i)⟩
  have := FiniteDimensional.fintypeBasisIndex v
  suffices k : ∀ (f : Dual ℚ K) i, f (μ i) = 0 by
    rwa [e, show s = 0 from v.ext fun i => by
      rw [hs, (forall_dual_apply_eq_zero_iff ℚ _).1 fun f => k f i, zero_smul]; rfl, add_zero]
  intro f
  obtain ⟨y, hy⟩ : ∃ y : End K M, ∀ i, y (v i) = (f (μ i) : K) • v i := ⟨v.constr K _, fun i => v.constr_basis K _ i⟩
  obtain ⟨r, hr⟩ := (exists_eval_eq_iff (fun p : I × I => μ p.1 - μ p.2) fun p => (f (μ p.1 - μ p.2) : K)).2
    fun _ _ e => by rw [e]
  obtain ⟨q, hq⟩ := (exists_eval_eq_iff μ fun i => (f (μ i) : K)).2 fun _ _ e => by rw [e]
  obtain ⟨p, hp⟩ : ∃ p : K[X], p.aeval (LieAlgebra.ad K _ x) = LieAlgebra.ad K _ s :=
    adjoin_mem_exists_aeval K _ (by simpa only [← e] using! ad_mem_adjoin_of_isSemisimple c shift_two s1)
  have k := h y fun z hz => (congrArg (fun T : End K (End K M) => T z ∈ B) (show (r.comp p).aeval (LieAlgebra.ad K _ x) =
    LieAlgebra.ad K _ y from v.end.ext fun ⟨i, j⟩ => by
      rw [aeval_comp, hp, aeval_apply_of_mem_apply_eq_smul (v.lie_end_of_apply_eq_smul μ s hs i j), hr (i, j), map_sub,
        Rat.cast_sub, ad_apply, v.lie_end_of_apply_eq_smul _ y hy])).mp
    ((r.comp p).aeval_apply_smul_mem_of_le_comap hz _ hB)
  replace c : Commute ν y := commute_of_mem_adjoin_singleton_of_commute ((show q.aeval s = y from v.ext fun i => by
    rw [aeval_apply_of_mem_apply_eq_smul (hs i), hq, hy]) ▸ aeval_mem_adjoin_singleton K s) c
  rw [e, add_mul, map_add, (LinearMap.isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_right shift_two)).eq_zero, zero_add,
    trace_eq_matrix_trace _ v, Matrix.trace, Finset.sum_congr (g := fun i => f (μ i) • μ i) rfl fun i _ => by
      simp [toMatrix_apply, hy, hs, Rat.smul_def]] at k
  exact fun i => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (f (μ i))).1
    (by simpa using congrArg f k) i (Finset.mem_univ i))

variable (L) in
def ad_action_span (N V : Submodule K (vec_2 n K)) : Submodule K (vec_2 n K) := Submodule.span K {z | ∃ x ∈ N, ∃ v ∈ V, z = almost_complex_lattice_automorphic.ad L K x *ᵥ v}
omit [CharZero K] in
theorem nilpotent_ad_implies_engel_range {N : Submodule K (vec_2 n K)} (s : Lie.Sub L N) (h : ∀ x ∈ N, _root_.IsNilpotent (almost_complex_lattice_automorphic.ad L K x)) :
    ∃ m, ∀ V, (ad_action_span L N)^[m] V = ⊥ := by
  let A : LieSubalgebra K (End K (vec_2 n K)) := ⟨N.map (toLinAlgEquiv'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K), by
    rintro _ _ ⟨x, a, rfl⟩ ⟨z, b, rfl⟩
    exact ⟨_, s x a z b, (congrArg toLinAlgEquiv' (ad_antisymmetry_lie_algebra_adjoint_properties x z)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩⟩
  obtain ⟨m, e⟩ := (LieModule.isNilpotent_iff K A (vec_2 n K)).1 ((LieModule.isNilpotent_iff_forall' (R := K)).2 (by
    rintro ⟨_, x, a, rfl⟩
    exact (h x a).map toLinAlgEquiv'))
  refine ⟨m, fun V => eq_bot_iff.2 (le_of_le_of_eq ?_ (congrArg LieSubmodule.toSubmodule e))⟩
  clear e
  induction m with
  | zero => exact le_top
  | succ m ih =>
    rw [Function.iterate_succ_apply', LieModule.lowerCentralSeries_succ]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, a, v, b, rfl⟩
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨_, x, a, rfl⟩ : A)) (ih b)
end

theorem nilpotent_via_trace_criterion [IsAlgClosed K] (x : sq_matrix n K) (B : Submodule K (sq_matrix n K)) (hB : ∀ z ∈ B, x * z - z * x ∈ B)
    (h : ∀ y, (∀ z ∈ B, y * z - z * y ∈ B) → (x * y).trace = 0) : IsNilpotent x := by
  refine (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (jacobson_nilpotency_criterion _ (B.comap toLinAlgEquiv'.symm.toLinearMap)
    (fun z a => by simpa using hB _ a) fun y k => ?_)
  obtain ⟨y, rfl⟩ := toLinAlgEquiv'.surjective y
  rw [← map_mul]
  exact (trace_toLin'_eq _).trans (h y fun z a => by simpa using k (toLinAlgEquiv' z) (by simpa using a))
omit [CharZero K] in
theorem trace_zero_from_flag (F : ℕ → Submodule K (vec_2 n K)) {m : ℕ} (h0 : F 0 = ⊤) (h1 : F m = ⊥) {T : sq_matrix n K}
    (h : ∀ k, ∀ z ∈ F k, T *ᵥ z ∈ F (k + 1)) : T.trace = 0 := by
  refine (Matrix.isNilpotent_trace_of_isNilpotent ⟨m, ext_iff_mulVec.2 fun z => Eq.trans (h1.le ?_)
    (zero_mulVec z).symm⟩).eq_zero
  clear h1
  induction m with
  | zero => exact h0.ge trivial
  | succ m ih => rw [pow_succ', ← mulVec_mulVec]; exact h m _ ih
variable {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
include left_kernel_of_one_minus_eps
theorem exists_trace_pairing_element (δ : sq_matrix n K) : ∃ h : vec_2 n K, (∀ z, z ⬝ᵥ transpose_relation L K *ᵥ h = (ad L K z * δ).trace) ∧
    ∀ z u, u ⬝ᵥ transpose_relation L K *ᵥ ad L K h *ᵥ z = ((δ * ad L K z - ad L K z * δ) * ad L K u).trace := by
  obtain ⟨h, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (M_nonsingular (R := K) left_kernel_of_one_minus_eps).isUnit)
    fun i => ((L.c i).map (Int.cast : ℤ → K) * δ).trace
  have k : ∀ z, z ⬝ᵥ transpose_relation L K *ᵥ h = (ad L K z * δ).trace := fun z => by
    simp only [e, ad, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  refine ⟨h, k, fun z u => ?_⟩
  rw [ad_antisymmetric_simultaneous_diagonalization_lie h, mulVec_neg, dotProduct_neg, ← ad_skew_orthogonality, k, ad_antisymmetry_lie_algebra_adjoint_properties, sub_mul, sub_mul, trace_sub, trace_sub,
    trace_mul_cycle (ad L K z), trace_mul_cycle (ad L K z) δ]
theorem exists_orthogonal_complement_involution : ∃ o : Submodule K (vec_2 n K) → Submodule K (vec_2 n K),
    (∀ V z, z ∈ o V ↔ ∀ x ∈ V, x ⬝ᵥ transpose_relation L K *ᵥ z = 0) ∧ ∀ V, o (o V) = V :=
  ⟨(toBilin' (transpose_relation L K)).orthogonal, fun _ _ => forall₂_congr fun _ _ => (toBilin'_apply' _ _ _).congr_left,
    LinearMap.BilinForm.orthogonal_orthogonal (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 (M_nonsingular left_kernel_of_one_minus_eps))
      fun x y e => by rwa [toBilin'_apply', dot_product_symmetry, ← toBilin'_apply']⟩
theorem graded_decomposition_eigenspaces (G : ℤ → Submodule K (vec_2 n K)) (m : ℕ) (a : Antitone G) (h0 : G (-m) = ⊤) (h1 : G (m + 1) = ⊥)
    (b : ∀ i j, ∀ x ∈ G i, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (i + j))
    (d : ∀ i z, (∀ x ∈ G (-i), x ⬝ᵥ transpose_relation L K *ᵥ z = 0) → z ∈ G (i + 1)) :
    ∃ h, ∀ i, G (i + 1) = ⨆ k > i, End.eigenspace (ad L K h).mulVecLin k := by
  choose p hp using fun j => (G j).subtype.exists_leftInverse_of_injective (G j).ker_subtype
  obtain ⟨δ, e⟩ : ∃ δ : sq_matrix n K, ∀ i, ∀ x ∈ G i, δ *ᵥ x - (i : K) • x ∈ G (i + 1) := by
    refine ⟨LinearMap.toMatrix' (∑ j ∈ Finset.Ioc (-m : ℤ) m, (G j).subtype ∘ₗ p j - (m : K) • 1), fun i x c => ?_⟩
    rcases lt_or_ge i (-m) with k | k
    · exact a k (h0.ge trivial)
    rcases lt_or_ge (m : ℤ) i with k' | k'
    · simp [show x = 0 from h1.le (a k' c)]
    obtain ⟨l, rfl⟩ := Int.le.dest k
    rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.sum_apply, ← Finset.Ioc_union_Ioc_eq_Ioc k k',
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.sum_congr (g := fun _ => x) rfl fun j t =>
        congrArg Subtype.val (LinearMap.congr_fun (hp j) ⟨x, a (Finset.mem_Ioc.1 t).2 c⟩)]
    convert sum_mem (t := Finset.Ioc (-m + l : ℤ) m) fun j t => a (Finset.mem_Ioc.1 t).1 (p j x).2 using 1
    simp [add_smul, Nat.cast_smul_eq_nsmul]
    abel
  obtain ⟨h, -, r⟩ := exists_trace_pairing_element left_kernel_of_one_minus_eps δ
  replace r : ∀ i, ∀ x ∈ G i, ad L K h *ᵥ x - (i : K) • x ∈ G (i + 1) := fun i x c => d i _ fun u t => by
    rw [mulVec_sub, dotProduct_sub, r, dot_product_symmetry, ad_trace_bilinear_form, ← trace_sub, ← sub_mul]
    refine trace_zero_from_flag (fun k => G (k - m)) (m := 2 * m + 1) ((congrArg G (by omega)).trans h0)
      ((congrArg G (by omega)).trans h1) fun k z s => ?_
    have v := b _ _ u t z s
    convert sub_mem (e _ _ (b _ _ x c _ v)) (a (add_assoc _ _ _).le (b _ _ x c _ (e _ _ v))) using 1
    · exact congrArg G (by omega)
    · simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub, mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, Int.cast_add i, add_smul]
      abel
  refine ⟨h, fun i => le_antisymm ?_ (iSup₂_le fun k c x t => ?_)⟩
  · rcases lt_or_ge (m : ℤ) i with k | k
    · exact (a (by omega)).trans (h1.le.trans bot_le)
    induction i, k using Int.leInductionDown with
    | base => exact h1.le.trans bot_le
    | pred i _ ih =>
      intro x c
      rw [sub_add_cancel] at c
      obtain ⟨z, integer_matrix_one, total_scale⟩ := (iSup₂_le (a := (⨆ k > i - 1, End.eigenspace (ad L K h).mulVecLin k).map
        ((ad L K h).mulVecLin - (i : K) • 1)) fun k c w t => ⟨(k - i : K)⁻¹ • w, Submodule.mem_iSup_of_mem k
          (Submodule.mem_iSup_of_mem (by omega) (Submodule.smul_mem _ _ t)), by
            rw [map_smul, LinearMap.sub_apply, End.mem_eigenspace_iff.1 t, LinearMap.smul_apply, End.one_apply,
              ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne c.ne'))]⟩) (ih (r i x c))
      exact sub_add_cancel x z ▸ add_mem (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (by omega)
        (End.mem_eigenspace_iff.2 (by rw [map_sub, smul_sub]; exact sub_eq_sub_iff_sub_eq_sub.1 total_scale.symm)))) integer_matrix_one
  · replace c : i + 1 ≤ k := c
    generalize i + 1 = j at c
    rcases lt_or_ge j (-m) with s | s
    · exact a s.le (h0.ge trivial)
    induction j, s using Int.leInduction with
    | base => exact h0.ge trivial
    | succ j _ ih =>
      have := r j x (ih (by omega))
      rwa [show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 t, ← sub_smul,
        (G _).smul_mem_iff (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))] at this

end almost_complex_lattice_automorphic.L
