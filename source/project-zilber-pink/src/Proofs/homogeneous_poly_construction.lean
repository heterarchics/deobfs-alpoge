import Proofs.poly_degree_bound_derivative

namespace schmidt_evertse_ferretti_toolkit

open elimination_height_bounds MvPolynomial NumberField Height Module Function Set

variable {ι σ K L : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field L] {d n : ℕ} {f : σ → ι}

private theorem homogeneous_poly_scaling_analytic_independent_extension {G : MvPolynomial ι K} (hG : G.IsHomogeneous n) (κ : K) (x : ι → K) :
    eval (κ • x) G = κ ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hα]
  ring

private theorem pderiv_of_construction_is_zero {b l : ι} (hl : l ≠ b) (hf : l ∉ range f) (c : (Fin d → Option σ) → L) :
    pderiv l (expand_via_dual f b c) = 0 := by
  have h : expand_via_dual f b c = rename (fun o : Option σ => o.elim b f) (∑ m, C (c m) * ∏ j, X (m j)) := by
    simp [expand_via_dual]
  refine pderiv_eq_zero_of_notMem_vars fun boolean_component_weight => ?_
  rw [h] at boolean_component_weight
  obtain ⟨_ | s, -, ho⟩ := mem_vars_rename _ _ boolean_component_weight
  exacts [hl ho.symm, hf ⟨s, ho⟩]

theorem is_left_of_degree_bound (hn : d + 1 ≤ n) (b : ι) : choice_admissibility Sum.isLeft n (auxiliary_multivariate_polynomial_construction d f b) := by
  classical
  refine ⟨⟨Pi.single true 1 + ∑ _j : Fin d, Pi.single false 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
    (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun j _ =>
      isWeightedHomogeneous_X ℤ _ _)⟩, ?_, fun α => ?_⟩
  · have h : (auxiliary_multivariate_polynomial_construction d f b).IsHomogeneous (1 + ∑ _j : Fin d, 1) :=
      IsHomogeneous.sum _ _ _ fun m _ =>
        (isHomogeneous_X ℤ _).mul (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X ℤ _)
    refine h.totalDegree_le.trans ?_
    simpa [add_comm] using hn
  · let e : (Fin d → Option σ) → (ι × (Fin d → Option σ)) ⊕ ι →₀ ℕ := fun m =>
      Finsupp.single (.inl (b, m)) 1 + ∑ j, Finsupp.single (.inr ((m j).elim b f)) 1
    have he : Injective e := fun m m' h => by
      by_contra hm
      simpa [e, hm, Finsupp.finsetSum_apply] using DFunLike.congr_fun h (.inl (b, m'))
    have h : auxiliary_multivariate_polynomial_construction d f b = ∑ m, monomial (e m) 1 := Finset.sum_congr rfl fun m _ => by
      simp only [e, X, ← monomial_sum_one, monomial_mul_monomial, mul_one]
    have h1 : (Finset.univ.filter fun m => e m = α).card ≤ 1 := Finset.card_le_one.2 fun m hm m' hm' =>
      he ((Finset.mem_filter.1 hm).2.trans (Finset.mem_filter.1 hm').2.symm)
    rw [h, coeff_sum]
    simp only [coeff_monomial, Finset.sum_boole, Int.natAbs_natCast]
    omega

theorem eval_map_eq_apply (ρ : ι → (Fin d → Option σ) → L) (b : ι) :
    lead_from_matrix (fun s : ι × _ => ρ s.1 s.2) (auxiliary_multivariate_polynomial_construction d f b) = expand_via_dual f b (ρ b) := by
  simp [lead_from_matrix, auxiliary_multivariate_polynomial_construction, expand_via_dual]

theorem is_homogeneous_of_construction (b : ι) (c : (Fin d → Option σ) → L) : (expand_via_dual f b c).IsHomogeneous d := by
  have h : (expand_via_dual f b c).IsHomogeneous (∑ _j : Fin d, 1) :=
    IsHomogeneous.sum _ _ _ fun m _ => (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X L _).C_mul _
  simpa using h

theorem ring_hom_map_construction (i : L →+* K) (b : ι) (c : (Fin d → Option σ) → L) :
    map i (expand_via_dual f b c) = expand_via_dual f b fun m => i (c m) := by
  simp [expand_via_dual]

theorem vandermonde_nonvanishing [Fintype ι] {ρ : ι → (Fin d → Option σ) → L} {x : ι → L}
    (h : ∀ b ∉ range f, eval x (expand_via_dual f b (ρ b)) = 0 ∧ eval x (pderiv b (expand_via_dual f b (ρ b))) ≠ 0) :
    finite_dg_structure f (fun b => expand_via_dual f b (ρ b)) x := by
  refine ⟨fun l hl => (h l hl).1, fun w hw hs => funext fun b => ?_⟩
  by_cases hb : b ∈ range f
  · obtain ⟨s, rfl⟩ := hb
    exact hw s
  · have h1 := hs b hb
    rw [sc_bound_coefficient, Finset.sum_eq_single b (fun l _ hl => ?_) (by simp)] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (h b hb).2
    · by_cases hl' : l ∈ range f
      · obtain ⟨s, rfl⟩ := hl'
        rw [hw, zero_mul]
      · rw [pderiv_of_construction_is_zero hl hl', map_zero, mul_zero]

theorem determinant_scaling_identity_schmidt_evertse_ferretti_toolkit [Fintype ι] (i : L →+* K) {ρ : ι → (Fin d → Option σ) → L} {x : ι → L} {κ : K}
    (hκ : κ ≠ 0) (h : ∀ b ∉ range f, eval x (expand_via_dual f b (ρ b)) = 0 ∧ eval x (pderiv b (expand_via_dual f b (ρ b))) ≠ 0)
    {v : σ → ι → L} (boolean_component_weight : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => expand_via_dual f b (ρ b)) x v) (T : Matrix ι σ K)
    (hT : ∀ b ∉ range f, ∀ j, ∑ l, eval (κ • (i ∘ x)) (pderiv l (expand_via_dual f b fun m => i (ρ b m))) * T l j = 0) :
    (fun I : σ → ι => (T.submatrix I id).det) = (T.submatrix f id).det • (i ∘ tangent_determinant v) := by
  have key : ∀ {G : MvPolynomial ι L} {k : ℕ}, G.IsHomogeneous k →
      eval (κ • (i ∘ x)) (map i G) = κ ^ k * i (eval x G) := fun {G k} hG => by
    rw [homogeneous_poly_scaling_analytic_independent_extension (hG.map i), eval_map, eval₂_comp]
  have hd : ∀ b l, eval (κ • (i ∘ x)) (pderiv l (expand_via_dual f b fun m => i (ρ b m))) =
      κ ^ (d - 1) * i (eval x (pderiv l (expand_via_dual f b (ρ b)))) := fun b l => by
    rw [← ring_hom_map_construction, pderiv_map, key (is_homogeneous_of_construction b (ρ b)).pderiv]
  have hs : finite_dg_structure f (fun b => expand_via_dual f b fun m => i (ρ b m)) (κ • (i ∘ x)) :=
    vandermonde_nonvanishing (ρ := fun b m => i (ρ b m)) fun b hb => ⟨by
      rw [← ring_hom_map_construction, key (is_homogeneous_of_construction b (ρ b)), (h b hb).1, map_zero, mul_zero], by
      rw [hd]
      exact mul_ne_zero (pow_ne_zero _ hκ) ((map_ne_zero i).2 (h b hb).2)⟩
  have hT' : ∀ j l, T l j = ∑ s, T (f s) j * i (v s l) := fun j l => by
    refine sub_eq_zero.1 (congrFun (hs.unique (fun l => T l j - ∑ s, T (f s) j * i (v s l))
      (fun t => ?_) fun b hb => ?_) l)
    · simp [boolean_component_weight.dual, apply_ite i]
    · have h1 : ∀ s, ∑ l, i (v s l) * i (eval x (pderiv l (expand_via_dual f b (ρ b)))) = 0 := fun s => by
        simpa [sc_bound_coefficient] using congrArg i (boolean_component_weight.tangent s b hb)
      have h2 := hT b hb j
      simp only [sc_bound_coefficient, aeval_eq_eval, hd] at h2 ⊢
      calc _ = ∑ l, κ ^ (d - 1) * i (eval x (pderiv l (expand_via_dual f b (ρ b)))) * T l j -
            ∑ s, T (f s) j * κ ^ (d - 1) * ∑ l, i (v s l) * i (eval x (pderiv l (expand_via_dual f b (ρ b)))) := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
        _ = 0 := by simp [h1, h2]
  funext I
  have h3 : T.submatrix I id = (i.mapMatrix (Matrix.of fun s t => v s (I t))).transpose * T.submatrix f id := by
    ext a j
    rw [Matrix.submatrix_apply, id, hT', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [h3, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, mul_comm]
  rfl

end schmidt_evertse_ferretti_toolkit
