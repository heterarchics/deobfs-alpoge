module
public import Proofs.cone_bound_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A : Type} [CommRing A]

theorem coeff_zero_aeval_commutes (y : valuation_ring_structure p σ A) (G : MvPolynomial σ ℤ) :
    (aeval y G).coeff 0 = aeval (fun l => (y l).coeff 0) G := by
  have := DFunLike.congr_fun
    (comp_aeval y (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this

theorem aeval_coeff_zero_vanishing_graded_kernel_cone {y : valuation_ring_structure p σ A} {G : MvPolynomial σ ℤ} (h : aeval y G = 0) :
    aeval (fun l => (y l).coeff 0) G = 0 := by
  rw [← coeff_zero_aeval_commutes, h, WittVector.zero_coeff]

theorem witt_unit_coeff_zero_mul {t : WittVector p A} (ht : t.coeff 0 = 1) (n : ℕ)
    (w : WittVector p A) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

end Witt

theorem rename_preserves_weighted_homogeneity_graded_kernel_cone_2 {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i) {G : MvPolynomial σ R}
    {m : M} (hG : G.IsWeightedHomogeneous w m) : (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

theorem weighted_degree_mul_constant_homogeneous {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {E : MvPolynomial σ R} (hE : E.IsWeightedHomogeneous w 0) (T : MvPolynomial σ R) :
    (E * T).weightedTotalDegree w ≤ T.weightedTotalDegree w := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add, hE (mem_support_iff.mp ha), zero_add]
  exact le_weightedTotalDegree w hb

section Cone

variable (𝒞 : Cone)

def ghost_var_zero (l : 𝒞.θ ⊕ 𝒞.η) : tree_node_tree_pullback_submodule 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

def ghost_var_one (m : 𝒞.θ) : tree_node_tree_pullback_submodule 𝒞.depth :=
  ⟨(.inl m, 1), by simp [Cone.depth]⟩

theorem cone_depth_inl_injective : Function.Injective (ghost_var_zero 𝒞) :=
  fun _ _ h => congrArg (fun v : tree_node_tree_pullback_submodule 𝒞.depth => v.1.1) h

variable {𝒞}

theorem cone_depth_classification (v : tree_node_tree_pullback_submodule 𝒞.depth) :
    (∃ l, v = ghost_var_zero 𝒞 l) ∨ ∃ m, v = ghost_var_one 𝒞 m := by
  obtain ⟨⟨l, n⟩, h⟩ := v
  rcases l with m | y
  · have hn : n < 2 := h
    interval_cases n
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · have hn : n < 1 := h
    interval_cases n
    exact .inl ⟨_, rfl⟩

variable {k : Type} [CommRing k]

theorem eval_rename_eq_aeval_coeff_zero {p : ℕ} {A : Type} [CommRing A] [Algebra k A]
    (y : valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    ev k 𝒞.depth y (rename (ghost_var_zero 𝒞) G) = aeval (fun l => (y l).coeff 0) G := by
  rw [ev, aeval_rename]
  rfl

theorem rename_preserves_weighted_homogeneity_graded_kernel_cone_3 (p : ℕ) {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k} {m : ℕ}
    (hG : G.IsWeightedHomogeneous 𝒞.action_2 m) :
    (rename (ghost_var_zero 𝒞) G).IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) m :=
  rename_preserves_weighted_homogeneity_graded_kernel_cone_2 (fun l => by simp [ghost_var_zero]) hG

theorem rename_is_weighted_homogeneous_zero (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    (rename (ghost_var_zero 𝒞) G).IsWeightedHomogeneous (fun v => v.1.2) 0 :=
  rename_preserves_weighted_homogeneity_graded_kernel_cone_2 (w := fun _ => 0) (fun l => by simp [ghost_var_zero])
    fun d _ => by simp [Finsupp.weight_apply]

end Cone

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
