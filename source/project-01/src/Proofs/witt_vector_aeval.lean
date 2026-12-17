module
public import Proofs.weighted_homogeneous_reduction_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A B : Type} [CommRing A] [CommRing B]

private theorem aeval_commutes_with_witt_map (f : A →+* B) (y : valuation_ring_structure p σ A) (G : MvPolynomial σ ℤ) :
    aeval (valuation_ring_structure.map f y) G = WittVector.map f (aeval y G) := by
  have := DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) f).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this.symm

private theorem ev_commutes_with_alg_hom_graded_kernel_cone {k : Type} [Field k] [Algebra k A] [Algebra k B] {dep : σ → ℕ}
    (f : A →ₐ[k] B) (y : valuation_ring_structure p σ A) (Q : computable_with_exp_bound k dep) :
    ev k dep (valuation_ring_structure.map (f : A →+* B) y) Q = f (ev k dep y Q) := by
  have := DFunLike.congr_fun (comp_aeval (fun v : tree_node_tree_pullback_submodule dep => (y v.1.1).coeff v.1.2) f) Q
  simpa [ev, valuation_ring_structure.map, WittVector.map_coeff] using this.symm

private theorem cone_condition_preserved_under_map {𝒞 : Cone} {y : valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) A} (hy : 𝒞.frame_structure_ideal_saturation_main_theorems y)
    (f : A →+* B) : 𝒞.frame_structure_ideal_saturation_main_theorems (valuation_ring_structure.map f y) := by
  obtain ⟨hI, α, hα⟩ := hy
  refine ⟨fun G hG => by rw [aeval_commutes_with_witt_map, hI G hG, map_zero], α, ?_⟩
  rw [aeval_commutes_with_witt_map, WittVector.map_coeff]
  exact hα.map f

end Witt

private theorem aeval_preserves_weighted_homogeneity_graded_kernel_cone {σ R M : Type} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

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

variable {𝒞 : Cone} {k : Type} [Field k] {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}

private theorem aeval_root_vanishes_on_ideal {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.root_ideal_span root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.root_ideal_span root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

private theorem coeff_zero_aeval_vanishing {q : Polynomial ℤ} (h_q_bound_4 : Polynomial.aeval root q ∈ 𝒞.I)
    {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (y : valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) A)
    (hy : ∀ G ∈ 𝒞.I, aeval y G = 0) :
    Polynomial.aeval (aeval (fun l => (y l).coeff 0) root) q = 0 := by
  have h := Polynomial.aeval_algHom_apply
    (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom (aeval y root) q
  rw [Polynomial.aeval_algHom_apply (aeval y) root q, hy _ h_q_bound_4, map_zero] at h
  rw [← coeff_zero_aeval_commutes]
  exact h

end Cone

theorem dual_separable_root_solution_result : separable_root_solution_existence := by
  classical
  intro 𝒞 p _ k _ _ root q g w c bounded_integral_power_and_root hq h_q_bound_4 hsep cone_witt_cond D _ x hx
  have q_in_weight_submodule : q.map (Int.castRingHom k) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom k)).roots.toFinset with hs
  have h_nodal_eq_map : Lagrange.nodal s id = q.map (Int.castRingHom k) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : k, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots q_in_weight_submodule, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
  choose P hPdeg h_mapped_evaluation shift_span_pair_third using fun ω : s =>
    cone_witt_cond ω ((hmem ω).mp ω.2) {j // aeval (fun l => (x j l).coeff 0) root = (ω : k)}
      (fun j => x j.1) (fun j => hx j.1) fun j =>
        aeval_root_vanishes_on_ideal (j.2.trans (Algebra.algebraMap_self_apply _).symm)
  set ρ : computable_with_exp_bound k 𝒞.depth := rename (ghost_var_zero 𝒞) (map (Int.castRingHom k) root) with hρ
  have h_val_ring_property : ∀ (A : Type) [CommRing A] [Algebra k A] (y : valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) A),
      ev k 𝒞.depth y ρ = aeval (fun l => (y l).coeff 0) root := fun A _ _ y => by
    rw [hρ, eval_rename_eq_aeval_coeff_zero, ← algebraMap_int_eq, aeval_map_algebraMap]
  have norm_rho_w_lt : ρ.IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) 0 :=
    rename_preserves_weighted_homogeneity_graded_kernel_cone_3 p fun d hd =>
      bounded_integral_power_and_root fun h => hd (by rw [coeff_map, h, map_zero])
  have key : ∀ (A : Type) [CommRing A] [Algebra k A] (y : valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.frame_structure_ideal_saturation_main_theorems y →
      (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        (aeval y (𝒞.W f)).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f')) ∧
      ∀ f (t : WittVector p A), t.coeff 0 = 1 →
        ev k _ (fun l => t ^ 𝒞.action_2 l * y l)
            (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) := by
    intro A _ _ y hy
    set r := aeval (fun l => (y l).coeff 0) root with h_r_def
    have hr : Polynomial.aeval r (Lagrange.nodal s id) = 0 := by
      rw [h_nodal_eq_map, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
      exact coeff_zero_aeval_vanishing h_q_bound_4 y hy.1
    have complex_sign_to_zmod2 : ∀ y' : valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) A,
        (fun l => (y' l).coeff 0) = (fun l => (y l).coeff 0) → ∀ f,
        ev k _ y' (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        ∑ ω : s, Polynomial.aeval r (Lagrange.basis s id ω) * ev k _ y' (P ω f) := by
      intro y' hy' f
      simp only [map_sum, map_mul, ← Polynomial.aeval_algHom_apply, h_val_ring_property, hy', ← h_r_def]
    have h_forall_b_y : ∀ ω : s, ∀ a : A,
        Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω}) a = 0 →
        Polynomial.aeval r (Lagrange.basis s id ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [mul_left_comm, lagrange_nodal_basis_vanishing ω.2 hr, mul_zero]
    have hquot : ∀ ω : s,
        (∀ f f', Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
          ((aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P ω f) -
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P ω f')) = 0) ∧
        ∀ f (t : WittVector p A), t.coeff 0 = 1 →
          Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
            (ev k _ (fun l => t ^ 𝒞.action_2 l * y l) (P ω f) - ev k _ y (P ω f)) = 0 := by
      intro ω
      set I := Ideal.span {r - algebraMap k A ω}
      set π := Ideal.Quotient.mkₐ k I
      have left_kernel_of_one_minus_eps : ∀ G ∈ 𝒞.root_ideal_span root (ω : k),
          aeval (fun l => (valuation_ring_structure.map (π : A →+* A ⧸ I) y l).coeff 0) G = 0 := by
        refine aeval_root_vanishes_on_ideal ?_
        rw [← coeff_zero_aeval_commutes, aeval_commutes_with_witt_map, WittVector.map_coeff, coeff_zero_aeval_commutes, ← h_r_def,
          ← π.commutes]
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
      obtain ⟨h1, h2⟩ := shift_span_pair_third ω _ (valuation_ring_structure.map (π : A →+* A ⧸ I) y) (cone_condition_preserved_under_map hy _) left_kernel_of_one_minus_eps
      refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
      · have := h1 f f'
        rw [aeval_commutes_with_witt_map, aeval_commutes_with_witt_map, WittVector.map_coeff, WittVector.map_coeff, ev_commutes_with_alg_hom_graded_kernel_cone,
          ev_commutes_with_alg_hom_graded_kernel_cone] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub, map_mul, map_mul, map_pow, map_pow]
        exact sub_eq_zero.mpr this
      · have := h2 f (WittVector.map (π : A →+* A ⧸ I) t)
          (by rw [WittVector.map_coeff, ht, map_one])
        have existence_special_eigenvector : (fun l => WittVector.map (π : A →+* A ⧸ I) t ^ 𝒞.action_2 l *
            valuation_ring_structure.map (π : A →+* A ⧸ I) y l) =
            valuation_ring_structure.map (π : A →+* A ⧸ I) (fun l => t ^ 𝒞.action_2 l * y l) := by
          funext l
          simp [valuation_ring_structure.map]
        rw [existence_special_eigenvector, ev_commutes_with_alg_hom_graded_kernel_cone, ev_commutes_with_alg_hom_graded_kernel_cone] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub]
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
  refine ⟨fun f => ∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f,
    fun f => ?_, fun f => ?_, fun j => ?_, fun A _ _ y hy => (key A y hy).1,
    fun A _ _ y hy => (key A y hy).2⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun ω _ => ?_
    simpa using (aeval_preserves_weighted_homogeneity_graded_kernel_cone norm_rho_w_lt _).mul (hPdeg ω f).1
  · refine Finset.sup_le fun d hd => ?_
    obtain ⟨ω, -, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
    exact (le_weightedTotalDegree _ hd).trans
      ((weighted_degree_mul_constant_homogeneous (aeval_preserves_weighted_homogeneity_graded_kernel_cone
        (rename_is_weighted_homogeneous_zero _) _) _).trans (hPdeg ω f).2.2)
  · set r := aeval (fun l => (x j l).coeff 0) root
    have hj : r ∈ s := (hmem _).mpr (coeff_zero_aeval_vanishing h_q_bound_4 (x j) (hx j).1)
    obtain ⟨f, hf⟩ := h_mapped_evaluation ⟨r, hj⟩ ⟨j, rfl⟩
    refine ⟨f, ?_⟩
    have aeval_homogeneous_scaling_independence_valuation : ∀ ω : s, ev _ _ (x j) (Polynomial.aeval ρ (Lagrange.basis s id ω)) =
        (Lagrange.basis s id ω).eval r := fun ω => by
      rw [← Polynomial.aeval_algHom_apply, h_val_ring_property]
      exact congrFun (Polynomial.coe_aeval_eq_eval _) _
    rw [map_sum, Finset.sum_eq_single ⟨r, hj⟩ ?_ (by simp)]
    · have h1 : (Lagrange.basis s id (⟨r, hj⟩ : s)).eval r = 1 :=
        Lagrange.eval_basis_self (Set.injOn_id _) hj
      rw [map_mul, aeval_homogeneous_scaling_independence_valuation, h1, one_mul]
      exact hf
    · intro ω _ hω
      have h0 : (Lagrange.basis s id ω).eval r = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (j := r) (Subtype.coe_injective.ne hω) hj
      rw [map_mul, aeval_homogeneous_scaling_independence_valuation, h0, zero_mul]

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
