module
public import Proofs.cone_frobenius_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A B : Type} [CommRing A] [CommRing B]

private theorem coeff_zero_aeval_commutes (y : tree_truncation_data p σ A) (G : MvPolynomial σ ℤ) :
    (aeval y G).coeff 0 = aeval (fun l => (y l).coeff 0) G := by
  have := DFunLike.congr_fun
    (comp_aeval y (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this

private theorem aeval_commutes_with_witt_map (f : A →+* B) (y : tree_truncation_data p σ A) (G : MvPolynomial σ ℤ) :
    aeval (tree_truncation_data.map f y) G = WittVector.map f (aeval y G) := by
  have := DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) f).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this.symm

private theorem ev_commutes_with_alg_hom_graded_kernel_cone {k : Type} [Field k] [Algebra k A] [Algebra k B] {dep : σ → ℕ}
    (f : A →ₐ[k] B) (y : tree_truncation_data p σ A) (Q : computable_with_exp_bound k dep) :
    ev k dep (tree_truncation_data.map (f : A →+* B) y) Q = f (ev k dep y Q) := by
  have := DFunLike.congr_fun (comp_aeval (fun v : tree_node_tree_pullback_submodule dep => (y v.1.1).coeff v.1.2) f) Q
  simpa [ev, tree_truncation_data.map, WittVector.map_coeff] using this.symm

private theorem witt_unit_coeff_zero_mul {t : WittVector p A} (ht : t.coeff 0 = 1) (n : ℕ)
    (w : WittVector p A) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem cone_condition_preserved_under_map {𝒞 : Cone} {y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A} (hy : 𝒞.cone_good_point y)
    (f : A →+* B) : 𝒞.cone_good_point (tree_truncation_data.map f y) := by
  obtain ⟨hI, α, hα⟩ := hy
  refine ⟨fun G hG => by rw [aeval_commutes_with_witt_map, hI G hG, map_zero], α, ?_⟩
  rw [aeval_commutes_with_witt_map, WittVector.map_coeff]
  exact hα.map f

end Witt

section section_main_2

variable {σ ι R M : Type} [CommSemiring R]

private theorem rename_preserves_weighted_homogeneity_graded_kernel_cone_2 [AddCommMonoid M] {τ : Type} {w : σ → M}
    {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i) {G : MvPolynomial σ R} {m : M}
    (hG : G.IsWeightedHomogeneous w m) : (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

private theorem aeval_preserves_weighted_homogeneity_graded_kernel_cone [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem total_degree_bound_under_aeval (φ : MvPolynomial σ R) (F : Polynomial R) :
    (Polynomial.aeval φ F).totalDegree ≤ F.natDegree * φ.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem sum_weighted_degree_bound {w : σ → ℕ} (s : Finset ι)
    (E T : ι → MvPolynomial σ R) {N : ℕ} (hE : ∀ i ∈ s, (E i).IsWeightedHomogeneous w 0)
    (hT : ∀ i ∈ s, (T i).weightedTotalDegree w ≤ N) :
    (∑ i ∈ s, E i * T i).weightedTotalDegree w ≤ N := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add, hE i hi (mem_support_iff.mp ha), zero_add]
  exact (le_weightedTotalDegree w hb).trans (hT i hi)

end section_main_2

private theorem lagrange_nodal_basis_vanishing {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

section Cone

variable (𝒞 : Cone) {k : Type} [Field k] (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)

private def ghost_var_zero (l : 𝒞.θ ⊕ 𝒞.η) : tree_node_tree_pullback_submodule 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

private def depth_root_polynomial (k : Type) [Field k] : computable_with_exp_bound k 𝒞.depth :=
  rename (ghost_var_zero 𝒞) (map (Int.castRingHom k) root)

variable {𝒞 root}

private theorem ev_lifted_polynomial_formula {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra k A]
    (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A) :
    ev k 𝒞.depth y (depth_root_polynomial 𝒞 root k) = aeval (fun l => (y l).coeff 0) root := by
  rw [depth_root_polynomial, ev, aeval_rename, ← algebraMap_int_eq, aeval_map_algebraMap]
  rfl

private theorem depth_root_weighted_homogeneous
    (bounded_integral_power_and_root : root.IsWeightedHomogeneous 𝒞.action_2 0) (p : ℕ) :
    (depth_root_polynomial 𝒞 root k).IsWeightedHomogeneous
      (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) 0 :=
  rename_preserves_weighted_homogeneity_graded_kernel_cone_2 (fun l => by simp [ghost_var_zero])
    fun d hd => bounded_integral_power_and_root fun h => hd (by rw [coeff_map, h, map_zero])

private theorem depth_root_homogeneous_weight_index :
    (depth_root_polynomial 𝒞 root k).IsWeightedHomogeneous (fun v => v.1.2) 0 :=
  rename_preserves_weighted_homogeneity_graded_kernel_cone_2 (w := fun _ => 0) (fun l => by simp [ghost_var_zero])
    fun d _ => by simp [Finsupp.weight_apply]

private theorem depth_root_total_degree_bound :
    (depth_root_polynomial 𝒞 root k).totalDegree ≤ root.totalDegree :=
  (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))

private theorem aeval_root_vanishes_on_ideal {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.root_ideal_span root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.root_ideal_span root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

private theorem coeff_zero_aeval_vanishing {q : Polynomial ℤ} (h_q_bound_2 : Polynomial.aeval root q ∈ 𝒞.I)
    {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A)
    (hy : ∀ G ∈ 𝒞.I, aeval y G = 0) :
    Polynomial.aeval (aeval (fun l => (y l).coeff 0) root) q = 0 := by
  have h := Polynomial.aeval_algHom_apply
    (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom (aeval y root) q
  rw [Polynomial.aeval_algHom_apply (aeval y) root q, hy _ h_q_bound_2, map_zero] at h
  rw [← coeff_zero_aeval_commutes]
  exact h

end Cone

theorem proliferation_implies_main_result : proliferation_implies_main := by
  classical
  intro valuation_bound_estimate_discriminant_solution_decomposition 𝒞 g e b hg ⟨root, q, p₀, bounded_integral_power_and_root, hq, h_q_bound_2, hA⟩ d
  obtain ⟨c, hc⟩ := valuation_bound_estimate_discriminant_solution_decomposition 𝒞
  refine ⟨max p₀ (b + c + q.natDegree * root.totalDegree), fun p _ hp => ?_⟩
  obtain ⟨hsep, witness_second_sep⟩ := hA p ((le_max_left _ _).trans_lt hp)
  have hbc : b + c + q.natDegree * root.totalDegree < p := (le_max_right _ _).trans_lt hp
  intro x hx
  have q_in_weight_submodule : q.map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).roots.toFinset with hs
  have h_nodal_eq_map : Lagrange.nodal s id = q.map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots q_in_weight_submodule, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
    exact Iff.rfl
  have hcard : s.card ≤ q.natDegree := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (hq.natDegree_map _).le)
  have cone_witt_cond : ∀ ω : s, 𝒞.cone_proliferation_property p (𝒞.root_ideal_span root (ω : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) g (p * e + b) c := by
    intro ω
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := witness_second_sep ω ((hmem ω).mp ω.2)
    rw [← hdim]
    exact hc p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw
  choose P hPdeg h_mapped_evaluation shift_span_pair_third using fun ω : s =>
    cone_witt_cond ω {j // aeval (fun l => (x j l).coeff 0) root = (ω : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (fun j => x j.1)
      (fun j => hx j.1) fun j =>
        aeval_root_vanishes_on_ideal (j.2.trans (Algebra.algebraMap_self_apply _).symm)
  refine ⟨fun f => ∑ ω : s,
    Polynomial.aeval (depth_root_polynomial 𝒞 root (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Lagrange.basis s id ω) * P ω f,
    fun f => ⟨?_, ?_, ?_⟩, fun j => ?_, fun A _ _ y hy => ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun ω _ => ?_
    simpa using (aeval_preserves_weighted_homogeneity_graded_kernel_cone (depth_root_weighted_homogeneous bounded_integral_power_and_root p)
      _).mul (hPdeg ω f).1
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ω _ => ?_)
    have h1 := (total_degree_bound_under_aeval (depth_root_polynomial 𝒞 root (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (Lagrange.basis s id ω)).trans
      (Nat.mul_le_mul ((Lagrange.natDegree_basis (Set.injOn_id _) ω.2).le.trans
        ((Nat.sub_le _ _).trans hcard)) depth_root_total_degree_bound)
    have h2 := (hPdeg ω f).2.1
    refine (totalDegree_mul _ _).trans ?_
    rw [mul_add, mul_one]
    linarith
  · exact sum_weighted_degree_bound _ _ _
      (fun ω _ => aeval_preserves_weighted_homogeneity_graded_kernel_cone depth_root_homogeneous_weight_index _)
      fun ω _ => (hPdeg ω f).2.2
  · set r := aeval (fun l => (x j l).coeff 0) root
    have hj : r ∈ s := (hmem _).mpr (coeff_zero_aeval_vanishing h_q_bound_2 (x j) (hx j).1)
    obtain ⟨f, hf⟩ := h_mapped_evaluation ⟨r, hj⟩ ⟨j, rfl⟩
    refine ⟨f, ?_⟩
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ω : s, ev _ _ (x j)
        (Polynomial.aeval (depth_root_polynomial 𝒞 root (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Lagrange.basis s id ω)) =
        (Lagrange.basis s id ω).eval r := fun ω => by
      rw [← Polynomial.aeval_algHom_apply, ev_lifted_polynomial_formula]
      exact congrFun (Polynomial.coe_aeval_eq_eval _) _
    rw [map_sum, Finset.sum_eq_single ⟨r, hj⟩ ?_ (by simp)]
    · have h1 : (Lagrange.basis s id (⟨r, hj⟩ : s)).eval r = 1 :=
        Lagrange.eval_basis_self (Set.injOn_id _) hj
      rw [map_mul, homogeneous_form_eval_diophantine_approximation_main_2, h1, one_mul]
      exact hf
    · intro ω _ hω
      have h0 : (Lagrange.basis s id ω).eval r = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (j := r) (Subtype.coe_injective.ne hω) hj
      rw [map_mul, homogeneous_form_eval_diophantine_approximation_main_2, h0, zero_mul]
  set r := aeval (fun l => (y l).coeff 0) root with h_r_def
  have hr : Polynomial.aeval r (Lagrange.nodal s id) = 0 := by
    rw [h_nodal_eq_map, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    exact coeff_zero_aeval_vanishing h_q_bound_2 y hy.1
  have complex_sign_to_zmod2 : ∀ y' : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A,
      (fun l => (y' l).coeff 0) = (fun l => (y l).coeff 0) → ∀ f,
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y' (∑ ω : s,
        Polynomial.aeval (depth_root_polynomial 𝒞 root (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Lagrange.basis s id ω) * P ω f) =
      ∑ ω : s, Polynomial.aeval r (Lagrange.basis s id ω) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y' (P ω f) := by
    intro y' hy' f
    simp only [map_sum, map_mul, ← Polynomial.aeval_algHom_apply, ev_lifted_polynomial_formula, hy',
      ← h_r_def]
  have h_forall_b_y : ∀ ω : s, ∀ a : A, Ideal.Quotient.mk (Ideal.span {r - algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A ω}) a = 0 →
      Polynomial.aeval r (Lagrange.basis s id ω) * a = 0 := by
    intro ω a ha
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    rw [mul_left_comm, lagrange_nodal_basis_vanishing ω.2 hr, mul_zero]
  have hquot : ∀ ω : s,
      (∀ f f', Ideal.Quotient.mk (Ideal.span {r - algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A ω})
        ((aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P ω f) -
          (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P ω f')) = 0) ∧
      ∀ f (t : WittVector p A), t.coeff 0 = 1 →
        Ideal.Quotient.mk (Ideal.span {r - algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A ω})
          (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t ^ 𝒞.action_2 l * y l) (P ω f) - ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P ω f)) = 0 := by
    intro ω
    set I := Ideal.span {r - algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A ω}
    set π := Ideal.Quotient.mkₐ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I
    have left_kernel_of_one_minus_eps : ∀ G ∈ 𝒞.root_ideal_span root (ω : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
        aeval (fun l => (tree_truncation_data.map (π : A →+* A ⧸ I) y l).coeff 0) G = 0 := by
      refine aeval_root_vanishes_on_ideal ?_
      rw [← coeff_zero_aeval_commutes, aeval_commutes_with_witt_map, WittVector.map_coeff, coeff_zero_aeval_commutes, ← h_r_def,
        ← π.commutes]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
    obtain ⟨h1, h2⟩ := shift_span_pair_third ω _ (tree_truncation_data.map (π : A →+* A ⧸ I) y) (cone_condition_preserved_under_map hy _) left_kernel_of_one_minus_eps
    refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
    · have := h1 f f'
      rw [aeval_commutes_with_witt_map, aeval_commutes_with_witt_map, WittVector.map_coeff, WittVector.map_coeff, ev_commutes_with_alg_hom_graded_kernel_cone,
        ev_commutes_with_alg_hom_graded_kernel_cone] at this
      rw [← Ideal.Quotient.mkₐ_eq_mk (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), map_sub, map_mul, map_mul, map_pow, map_pow]
      exact sub_eq_zero.mpr this
    · have := h2 f (WittVector.map (π : A →+* A ⧸ I) t) (by rw [WittVector.map_coeff, ht, map_one])
      have existence_special_eigenvector : (fun l => WittVector.map (π : A →+* A ⧸ I) t ^ 𝒞.action_2 l *
          tree_truncation_data.map (π : A →+* A ⧸ I) y l) =
          tree_truncation_data.map (π : A →+* A ⧸ I) (fun l => t ^ 𝒞.action_2 l * y l) := by
        funext l
        simp [tree_truncation_data.map]
      rw [existence_special_eigenvector, ev_commutes_with_alg_hom_graded_kernel_cone, ev_commutes_with_alg_hom_graded_kernel_cone] at this
      rw [← Ideal.Quotient.mkₐ_eq_mk (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), map_sub]
      exact sub_eq_zero.mpr this
  refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
  · rw [complex_sign_to_zmod2 y rfl, complex_sign_to_zmod2 y rfl, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    linear_combination h_forall_b_y ω _ ((hquot ω).1 f f')
  · have h_pos_zero_two : (fun l => (t ^ 𝒞.action_2 l * y l).coeff 0) = fun l => (y l).coeff 0 :=
      funext fun l => witt_unit_coeff_zero_mul ht _ _
    rw [complex_sign_to_zmod2 _ h_pos_zero_two, complex_sign_to_zmod2 y rfl]
    refine Finset.sum_congr rfl fun ω _ => ?_
    linear_combination h_forall_b_y ω _ ((hquot ω).2 f t ht)

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
