import Proofs.shimura_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial

theorem adjoin_finite_degree_bound {d : ℕ} (S : Finset ℂ) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty]; exact IntermediateField.finrank_bot.le
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_insert_of_notMem ha, pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul
      ((IntermediateField.adjoin.finrank (h a (by simp)).1).trans_le (h a (by simp)).2) (ih fun z m => h z (by simp [m])))
theorem pair_action_identity {P : ℚ[X]} (P0 : P ≠ 0) {d q : ℕ} (dg : P.natDegree ≤ d + 1) (q0 : 0 < q)
    (h : ∀ χ ∈ P.rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1) {M : IntermediateField ℚ ℂ} (e : M = .adjoin ℚ (P.rootSet ℂ)) :
    (∃ S, M = .adjoin ℚ S ∧ ∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ q) ∧ FiniteDimensional ℚ M ∧
      Module.finrank ℚ M ≤ (d + 1) ^ (d + 1) ∧ ∀ z ∈ M, ∀ σ : ℂ ≃+* ℂ, σ z ∈ M ∧ σ (star z) = star (σ z) := by
  classical
  subst e
  have st (σ : ℂ ≃+* ℂ) (z) (m : z ∈ P.rootSet ℂ) : σ z ∈ P.rootSet ℂ := rootSet_mapsTo (σ : ℂ →+* ℂ).toRatAlgHom m
  have pair_relation_preserves_integrality (z) (m : z ∈ P.rootSet ℂ) : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨P, P0, aeval_eq_zero_of_mem_rootSet m⟩
  refine ⟨⟨((q : ℂ) * ·) '' P.rootSet ℂ, le_antisymm (IntermediateField.adjoin_le_iff.2 fun z m => ?_)
    (IntermediateField.adjoin_le_iff.2 ?_), ?_⟩, IntermediateField.finiteDimensional_adjoin pair_relation_preserves_integrality, ?_, fun z m σ => ?_⟩
  · rw [← mul_div_cancel_left₀ z (Nat.cast_ne_zero.2 q0.ne' : (q : ℂ) ≠ 0)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨z, m, rfl⟩) (natCast_mem _ q)
  · rintro _ ⟨z, m, rfl⟩; exact mul_mem (natCast_mem _ q) (IntermediateField.subset_adjoin _ _ m)
  · rintro _ ⟨z, m, rfl⟩; exact ⟨(h z m).1, fun σ => by simp [(h _ (st σ z m)).2]⟩
  · rw [rootSet_def]
    refine (adjoin_finite_degree_bound _ fun z m => ?_).trans (Nat.pow_le_pow_right d.succ_pos ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_map_le.trans dg))))
    replace m : z ∈ P.rootSet ℂ := by rwa [rootSet_def]
    exact ⟨pair_relation_preserves_integrality z m, (natDegree_le_of_dvd (minpoly.dvd ℚ z (aeval_eq_zero_of_mem_rootSet m)) P0).trans dg⟩
  · induction m using IntermediateField.adjoin_induction with
    | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ (st σ z m), by
        rw [Complex.star_def, ← Complex.inv_eq_conj (h z m).2, ← Complex.inv_eq_conj (h _ (st σ z m)).2, map_inv₀]⟩
    | algebraMap r => simp
    | add x y _ _ a b => exact ⟨map_add σ x y ▸ add_mem a.1 b.1, by rw [star_add, map_add, map_add, star_add, a.2, b.2]⟩
    | inv x _ a => exact ⟨map_inv₀ σ x ▸ inv_mem a.1, by rw [star_inv₀, map_inv₀, map_inv₀, star_inv₀, a.2]⟩
    | mul x y _ _ a b => exact ⟨map_mul σ x y ▸ mul_mem a.1 b.1, by rw [star_mul', map_mul, map_mul, star_mul', a.2, b.2]⟩
def filtration_structure_valuation_eval_degree_root_set : IntermediateField ℚ ℂ := (RingHom.eqLocusField (starRingEnd ℂ) (.id ℂ)).toIntermediateField fun x => map_ratCast (starRingEnd ℂ) x
theorem root_set_product_with_cyclotomic {P : ℚ[X]} (P0 : P ≠ 0) {q₀ q : ℕ} (h0 : 0 < q₀) (h : ∀ χ ∈ P.rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1) :
    P * (X ^ q₀ - C 1) ≠ 0 ∧ (∀ χ : ℂ, χ ∈ (P * (X ^ q₀ - C 1)).rootSet ℂ ↔ χ ∈ P.rootSet ℂ ∨ χ ^ q₀ = 1) ∧
      ∀ χ ∈ (P * (X ^ q₀ - C 1)).rootSet ℂ, IsIntegral ℤ (q * χ : ℂ) ∧ ‖χ‖ = 1 := by
  have a := mul_ne_zero P0 (X_pow_sub_C_ne_zero h0 (1 : ℚ))
  have b (χ : ℂ) : χ ∈ (P * (X ^ q₀ - C 1)).rootSet ℂ ↔ χ ∈ P.rootSet ℂ ∨ χ ^ q₀ = 1 := by
    rw [mem_rootSet_of_ne a, mem_rootSet_of_ne P0]; simp [sub_eq_zero]
  exact ⟨a, b, fun χ m => ((b χ).1 m).elim (h χ) fun e => ⟨(isIntegral_natCast q).mul (IsIntegral.of_pow h0 (e ▸ isIntegral_one)),
    Complex.norm_eq_one_of_pow_eq_one e h0.ne'⟩⟩
theorem nat_poly_bound_growth_bound_predicates {a b k c x : ℕ} (h : a ≤ (b + 2) ^ k) (p : x ≤ (a + 2) ^ c) : x ≤ (b + 2) ^ ((k + 2) * c) := by
  rw [pow_mul]
  refine p.trans (Nat.pow_le_pow_left ?_ c)
  have : 0 < (b + 2) ^ k := by positivity
  rw [pow_add]; nlinarith [Nat.zero_le ((b + 2) ^ k * b), Nat.zero_le ((b + 2) ^ k * b ^ 2)]
theorem scale_submodule {b j k q X : ℕ} (h : q ≤ (b + 2) ^ j) (p : X ≤ (b + 2) ^ k) : X + X * (q * X) ≤ (b + 2) ^ (k + (j + k) + 1) := by
  have a : X * (q * X) ≤ (b + 2) ^ (k + (j + k)) := by rw [pow_add, pow_add]; gcongr
  have c := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right k (j + k)))
  rw [pow_succ]; nlinarith [Nat.zero_le ((b + 2) ^ (k + (j + k)) * b)]
theorem rational_integral_if_all_padic_norms_bounded {r : ℚ} (h : IsIntegral ℤ (r : ℂ)) : ∃ z : ℤ, (z : ℚ) = r :=
  IsIntegrallyClosed.algebraMap_eq_of_integral ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem height_inv_inv_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} (h : A.rank = n) : ∃ B : Matrix (Fin n) (Fin m) ℚ, B * A = 1 := by
  obtain ⟨S, e⟩ := A.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := A.mulVecLin.finrank_range_add_finrank_ker; rw [← Matrix.rank, h, Module.finrank_fin_fun] at this; omega))
  exact ⟨LinearMap.toMatrix' S, by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp]; exact (congrArg _ e).trans LinearMap.toMatrix'_id⟩

variable {n : ℕ} {L : structure_alt_jac n} {K a : Type} [Field K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T)
theorem transform_preserves_nonvanishing_and_bounds_height {W : Submodule K (vec_2 n K)} (p : T ≤ W) {y : vec_2 n K} (h : ∀ j, R.π j *ᵥ y = 0 ∨ R.z j ∈ W) : y ∈ W := by
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y)]
  exact add_mem (p (R.dec y).1) (sum_mem fun j _ => (h j).elim (· ▸ zero_mem _)
    fun m => (Submodule.span_singleton_le_iff_mem _ _).2 m ((R.dec y).2 j))
theorem linear_map_equality_on_spanning_set {A B : sq_matrix n K} (p : ∀ s ∈ T, A *ᵥ s = B *ᵥ s) (h : ∀ j, A *ᵥ R.z j = B *ᵥ R.z j) : A = B :=
  eigenvector_separation fun _ => transform_preserves_nonvanishing_and_bounds_height R (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin) p fun j => .inr (h j)
theorem rank_le_dim : R.m ≤ n := by
  simpa using (Fintype.linearIndependent_iff.2 fun g e i => by
    have := congrArg (R.π i *ᵥ ·) e
    simp only [mulVec_sum, mulVec_smul, mulVec_zero] at this
    rw [Finset.sum_eq_single i (fun j _ n => by rw [(R.existence_of_commuting_projection j).2.2.1 i n.symm, smul_zero]) (by simp), (R.existence_of_commuting_projection i).2.1] at this
    exact (smul_eq_zero_iff_left (R.existence_of_commuting_projection i).1).1 this : LinearIndependent K R.z).fintype_card_le_finrank
theorem involution_is_involutive_approximation_and_galois_equivariance : Function.Involutive R.star_pair_index := fun i => R.inj _ _ fun s m => by rw [((R.span_covers_top s m).2 _).2, ((R.span_covers_top s m).2 _).2, neg_neg]
theorem decompose_linear_map {A : sq_matrix n K} {u : Fin R.m → K} (p : ∀ s ∈ T, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = u j • R.z j) :
    A = 1 + ∑ j, (u j - 1) • R.π j := linear_map_equality_on_spanning_set R (fun s m => by
      simp [p s m, add_mulVec, sum_mulVec, smul_mulVec, (R.existence_of_commuting_projection _).2.2.2 s m]) fun j => by
  rw [add_mulVec, sum_mulVec, Finset.sum_eq_single j (fun k _ n => by rw [smul_mulVec, (R.existence_of_commuting_projection j).2.2.1 k n, smul_zero]) (by simp),
    smul_mulVec, (R.existence_of_commuting_projection j).2.1, one_mulVec, h, sub_smul, one_smul, add_sub_cancel]
variable [CharZero K]
theorem matrix_entry_negation_under_involution (k j : Fin R.m) : R.A k (R.star_pair_index j) = -R.A k j := Int.cast_injective (α := K) <| by
  rw [Int.cast_neg, ← ((R.co k).2.2 _).1, ← ((R.co k).2.2 _).1, ((R.span_covers_top _ (R.co k).1).2 j).2]
theorem sc_step_preservation : ∃ s ∈ T, ∀ i, ∃ p : K[X], R.π i = aeval (ad L K s) p := by
  classical
  let β : Option (Fin R.m) → Module.Dual K (vec_2 n K) := fun o => o.elim 0 R.α
  have a0 (i) : ∃ s ∈ T, R.α i s ≠ 0 := ⟨_, (R.co i).1, by rw [((R.co i).2.2 i).1, (R.co i).2.1]; norm_num⟩
  obtain ⟨s, m, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T
    (fun p : {p : Option (Fin R.m) × Option (Fin R.m) // p.1 ≠ p.2} => β p.1.1 - β p.1.2) (by
      rintro ⟨⟨_ | i, _ | j⟩, e⟩
      · exact absurd rfl e
      · simpa [β] using a0 j
      · simpa [β] using a0 i
      · by_contra c
        exact e (congrArg some (R.inj i j fun s m => sub_eq_zero.1 (by_contra fun z => c ⟨s, m, z⟩))))
  have j : Set.InjOn (β · s) (Finset.univ : Finset (Option (Fin R.m))) := fun x _ y _ e => by_contra fun n => h ⟨(x, y), n⟩ (sub_eq_zero.2 e)
  refine ⟨s, m, fun i => ⟨Lagrange.interpolate Finset.univ (β · s) fun o => if o = some i then 1 else 0, linear_map_equality_on_spanning_set R (fun y p => ?_) fun k => ?_⟩⟩
  · rw [multiplicative_action_instance (μ := β none s) (((R.span_covers_top s m).1 y p).trans (zero_smul K y).symm), Lagrange.eval_interpolate_at_node _ j (Finset.mem_univ _),
      (R.existence_of_commuting_projection i).2.2.2 y p, if_neg (by simp), zero_smul]
  · rw [multiplicative_action_instance (μ := β (some k) s) ((R.span_covers_top s m).2 k).1, Lagrange.eval_interpolate_at_node _ j (Finset.mem_univ _)]
    by_cases e : k = i
    · rw [e, if_pos rfl, one_smul, (R.existence_of_commuting_projection i).2.1]
    · rw [if_neg (by simpa using e), zero_smul, (R.existence_of_commuting_projection k).2.2.1 i (Ne.symm e)]
theorem commuting_element_diagonalizes {A : sq_matrix n K} (h : ∀ s ∈ T, A * ad L K s = ad L K s * A) (i : Fin R.m) :
    A * R.π i = R.π i * A ∧ ∃ t : K, A *ᵥ R.z i = t • R.z i := by
  obtain ⟨s, m, e⟩ := sc_step_preservation R
  obtain ⟨p, e⟩ := e i
  have c : A * R.π i = R.π i * A := e ▸ iterated_power_tower_bounded_height_finiteness (h s m) p
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec (A *ᵥ R.z i)).2 i)
  exact ⟨c, t, by rw [ht, mulVec_mulVec, ← c, ← mulVec_mulVec, (R.existence_of_commuting_projection i).2.1]⟩
theorem invariant_submodule_projection_dichotomy {V : Submodule K (vec_2 n K)} (h : ∀ s ∈ T, ∀ y ∈ V, ad L K s *ᵥ y ∈ V) {y : vec_2 n K} (m : y ∈ V) (i : Fin R.m) :
    R.π i *ᵥ y = 0 ∨ R.z i ∈ V := by
  obtain ⟨s, ms, e⟩ := sc_step_preservation R
  obtain ⟨p, e⟩ := e i
  have : ∀ y ∈ V, aeval (ad L K s) p *ᵥ y ∈ V := by
    refine Polynomial.induction_on p (fun a y m => ?_) (fun p q hp hq y m => ?_) (fun k a ih y m => ?_)
    · simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using V.smul_mem a m
    · rw [map_add, add_mulVec]; exact add_mem (hp y m) (hq y m)
    · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec]; exact ih _ (h s ms y m)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
  replace this := this y m
  rw [← e, ← ht] at this
  exact (em (t = 0)).imp (fun z => by rw [← ht, z, zero_smul]) fun z => (V.smul_mem_iff z).1 this
theorem exists_group_element_eigenvalue (ν : Fin R.m → ℤ) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ s ∈ T, t.1 *ᵥ s = s) ∧
    ∀ j, t.1 *ᵥ R.z j = u ^ (ν ⬝ᵥ (R.A · j)) • R.z j := by
  have m : ∑ k, (ν k : K) • R.c k ∈ T := sum_mem fun k _ => T.smul_mem _ (R.co k).1
  have p (s) (a : s ∈ T) : s ∈ wt L (∑ k, (ν k : K) • R.c k) 0 := weight_space_iff_ad_eigenvalue.2 (by rw [(R.span_covers_top _ m).1 s a, Int.cast_zero, zero_smul])
  have r (j) : R.z j ∈ wt L (∑ k, (ν k : K) • R.c k) (ν ⬝ᵥ (R.A · j)) := weight_space_iff_ad_eigenvalue.2 (by
    rw [((R.span_covers_top _ m).2 j).1]; simp [dotProduct, weight_space_structure.c, ((R.co _).2.2 j).1])
  obtain ⟨t, a, b, -⟩ := tor (c := Finset.univ.sup fun j => (ν ⬝ᵥ (R.A · j)).natAbs) (top_unique fun y _ => transform_preserves_nonvanishing_and_bounds_height R
    (fun s a => le_biSup (s := Set.Icc _ _) (wt L _) (i := 0) (by simp) (p s a)) fun j => .inr (le_biSup (s := Set.Icc _ _) (wt L _) (by
      have := Finset.le_sup (f := fun j => (ν ⬝ᵥ (R.A · j)).natAbs) (Finset.mem_univ j)
      constructor <;> omega) (r j))) u0
  exact ⟨t, a, fun s c => by rw [b 0 s (p s c), zpow_zero, one_smul], fun j => b _ _ (r j)⟩
theorem real_form_eigenvalue_property {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (i : Fin R.m) : ∃ ε ∈ exists_commute L K, ε *ᵥ R.z i = R.z i ∧ ε *ᵥ R.z (R.star_pair_index i) = R.z (R.star_pair_index i) ∧
    ∀ ω ∈ exists_commute L K, ∀ t : K, ω *ᵥ R.z i = t • R.z i → ε * ω = t • ε := by
  obtain ⟨ε, ⟨c, e⟩, basis_product⟩ := exists_minimalFor_of_wellFoundedLT (fun ω => ω ∈ exists_commute L K ∧ ω *ᵥ R.z i = R.z i)
    (fun ω => {j | ω *ᵥ R.z j ≠ 0}) ⟨1, fun x => Commute.one_left _, one_mulVec _⟩
  have χ {ω} (h : ω ∈ exists_commute L K) (j) := (commuting_element_diagonalizes R (fun s _ => h s) j).2
  refine ⟨ε, c, e, ?_, fun ω h t ht => ?_⟩
  · obtain ⟨t, ht⟩ := χ c (R.star_pair_index i)
    have := congrArg (fun A => R.α i (A *ᵥ R.z (R.star_pair_index i))) ((ad_mulVec_eq_mul_ad c (R.z i)).trans (c _))
    simp only [e, ← mulVec_mulVec, ht, mulVec_smul, map_smul, ((R.co i).2.2 i).1, (R.co i).2.1, smul_eq_mul] at this
    rw [ht, show t = 1 by push_cast at this; linear_combination -this / 2, one_smul]
  have z (u : K) : ε * ω - u • ε ∈ exists_commute L K := fun x => Commute.sub_left (Commute.mul_left (c x) (h x)) (Commute.smul_left (c x) u)
  have w (u : K) (k) (s : K) (p : ω *ᵥ R.z k = s • R.z k) : (ε * ω - u • ε) *ᵥ R.z k = (s - u) • ε *ᵥ R.z k := by
    rw [sub_mulVec, ← mulVec_mulVec, p, mulVec_smul, smul_mulVec, sub_smul]
  have k (j) : (ε * ω - t • ε) *ᵥ R.z j = 0 := by
    obtain ⟨u, hu⟩ := χ h j
    rw [w t j u hu]
    refine smul_eq_zero.2 ((em (t - u = 0)).imp (fun n => by rw [sub_eq_zero.1 n, sub_self]) fun n => by_contra fun m => ?_)
    refine basis_product (j := (t - u)⁻¹ • (ε * ω - u • ε)) ⟨fun x => Commute.smul_left (z u x) _, ?_⟩ (fun k p q => p ?_) m ?_
    · rw [smul_mulVec, w u i t ht, e, smul_smul, inv_mul_cancel₀ n, one_smul]
    · obtain ⟨s, hs⟩ := χ h k
      rw [smul_mulVec, w u k s hs, q, smul_zero, smul_zero]
    · rw [smul_mulVec, w u j u hu, sub_self, zero_smul, smul_zero]
  refine sub_eq_zero.1 (linear_map_equality_on_spanning_set R (fun s m => (almost_complex_lattice_automorphic.L.ad_trivial_kernel left_kernel_of_one_minus_eps ?_).trans (zero_mulVec s).symm) fun j => (k j).trans (zero_mulVec _).symm)
  rw [ad_mulVec_eq_mul_ad (z t)]
  exact linear_map_equality_on_spanning_set R (fun y p => by rw [← mulVec_mulVec, (R.span_covers_top s m).1 y p, mulVec_zero, zero_mulVec]) fun j => by
    rw [← mulVec_mulVec, ((R.span_covers_top s m).2 j).1, mulVec_smul, k, smul_zero, zero_mulVec]
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
