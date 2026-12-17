module
public import Proofs.submodule_membership_lemmas

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
namespace submodule_equiv_and_matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def matroid_isomorphism (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, perm_2 e S = S'

theorem equiv_submodule_eq_of_reindex {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : perm_2 e S = S' := by
  refine submodule_extensionality fun x => ?_
  rw [mem_reindex_iff_comp]
  exact h x

theorem equiv_submodule_reindex_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : perm_2 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (mem_reindex_iff_comp e S x).symm

theorem matroid_isomorphism.identity_2 (S : A.M.Sub ι) : matroid_isomorphism S S := ⟨Equiv.refl ι, equiv_submodule_eq_of_reindex _ fun _ => Iff.rfl⟩

theorem matroid_isomorphism.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : matroid_isomorphism S S') : matroid_isomorphism S' S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, equiv_submodule_eq_of_reindex _ fun x => ?_⟩
  have key := equiv_submodule_reindex_iff he (fun k => x (e.symm k))
  simp only [Equiv.symm_apply_apply] at key
  exact key.symm

theorem matroid_isomorphism.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : matroid_isomorphism S S') (h' : matroid_isomorphism S' S'') :
    matroid_isomorphism S S'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, equiv_submodule_eq_of_reindex _ fun x => (equiv_submodule_reindex_iff he fun k => x (f k)).trans (equiv_submodule_reindex_iff hf x)⟩

theorem matroid_isomorphism.finsum_is_O_of_each_is_O {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : matroid_isomorphism S S') (h' : matroid_isomorphism T T') :
    matroid_isomorphism (finsum_is_O_of_each_is_O S T) (finsum_is_O_of_each_is_O S' T') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.sumCongr f, equiv_submodule_eq_of_reindex _ fun x => ?_⟩
  simp only [mem_sup_sum_iff, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact and_congr (equiv_submodule_reindex_iff he fun k => x (.inl k)) (equiv_submodule_reindex_iff hf fun k => x (.inr k))

theorem matroid_isomorphism.nsmul_2 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : matroid_isomorphism S S') (n : ℕ) : matroid_isomorphism (nsmul_2 n S) (nsmul_2 n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), equiv_submodule_eq_of_reindex _ fun x => ?_⟩
  simp only [mem_sub_iSup, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j => equiv_submodule_reindex_iff he fun k => x (k, j)

theorem submodule_prod_comm_equiv (S : A.M.Sub ι) (T : A.M.Sub κ) : matroid_isomorphism (finsum_is_O_of_each_is_O S T) (finsum_is_O_of_each_is_O T S) := ⟨Equiv.sumComm ι κ, equiv_submodule_eq_of_reindex _ fun x => by simp [mem_sup_sum_iff, and_comm]⟩

theorem sub_mul_add_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    matroid_isomorphism (finsum_is_O_of_each_is_O (finsum_is_O_of_each_is_O S T) V) (finsum_is_O_of_each_is_O S (finsum_is_O_of_each_is_O T V)) := ⟨Equiv.sumAssoc ι κ μ, equiv_submodule_eq_of_reindex _ fun x => by simp [mem_sup_sum_iff, and_assoc]⟩

theorem sub_mul_empty_right [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : matroid_isomorphism (finsum_is_O_of_each_is_O S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, equiv_submodule_eq_of_reindex _ fun x => ?_⟩
  have h0 : (fun k : κ => x (Equiv.sumEmpty ι κ (.inr k))) = 0 := funext fun k => isEmptyElim k
  rw [mem_sup_sum_iff, h0]
  simp only [Equiv.sumEmpty_apply_inl]
  exact and_iff_left T.1.zero_mem

theorem sub_mul_pow_distrib (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    matroid_isomorphism (nsmul_2 n (finsum_is_O_of_each_is_O S T)) (finsum_is_O_of_each_is_O (nsmul_2 n S) (nsmul_2 n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), equiv_submodule_eq_of_reindex _ fun x => by
  simp [nsmul_2, mem_sub_iSup, mem_sup_sum_iff, forall_and]⟩

theorem pow_pi_expand (n : ℕ) (U : ι → A.M.Sub Unit) :
    nsmul_2 n (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf fun p : ι × Fin n => U p.1 := by
  refine submodule_extensionality fun x => ?_
  simp only [nsmul_2, mem_sub_iSup, pi_mem_iff_forall, Prod.forall]
  exact forall_comm

theorem sub_mul_pow_mul (m n : ℕ) (S : A.M.Sub ι) : matroid_isomorphism (nsmul_2 m (nsmul_2 n S)) (nsmul_2 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    equiv_submodule_eq_of_reindex _ fun x => ?_⟩
  simp only [nsmul_2, mem_sub_iSup, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

def sum_sigma_equiv_prod_fin_succ (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem sub_pi_succ_decompose {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    perm_2 (sum_sigma_equiv_prod_fin_succ ι n) (finsum_is_O_of_each_is_O (S 0) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin n => S j.succ)) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S := by
  refine submodule_extensionality fun x => ?_
  simp only [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sub_iSup, Fin.forall_fin_succ (P := fun j => (fun i => x (i, j)) ∈ (S j).1)]
  rfl

theorem sub_mul_pow_succ (n : ℕ) (S : A.M.Sub ι) : matroid_isomorphism (finsum_is_O_of_each_is_O S (nsmul_2 n S)) (nsmul_2 (n + 1) S) := ⟨sum_sigma_equiv_prod_fin_succ ι n, sub_pi_succ_decompose fun _ => S⟩

theorem card_map_injective_submodule_equiv_and_matrix_3 {t : Matrix κ ι ℚ} (ht : Function.Injective (multiplicative_action_instance A.M.W t)) (S : A.M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.map t S : A.M.Sub κ) = finite_strict_complete_distance.theta_log_map S := by
  have hk : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t (⊥ : A.M.Sub κ) = ⊥ := submodule_extensionality fun x => by
    rw [mem_preimage_iff_x, mem_bot_iff_x, mem_bot_iff_x]
    exact ⟨fun hx => ht (hx.trans (map_zero _).symm), fun hx => hx ▸ map_zero _⟩
  rw [finite_strict_complete_distance.rank_map_decomposition t S, hk, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero]

theorem matroid_isomorphism.card_eq_of_equiv_x {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : matroid_isomorphism S S') : finite_strict_complete_distance.theta_log_map S = finite_strict_complete_distance.theta_log_map S' := by
  obtain ⟨e, rfl⟩ := h
  refine (card_map_injective_submodule_equiv_and_matrix_3 (fun x y hxy => ?_) S).symm
  rw [equiv_reindex_apply, equiv_reindex_apply] at hxy
  funext i
  simpa using congrFun hxy (e i)

theorem card_empty_zero [IsEmpty ι] (S : A.M.Sub ι) : finite_strict_complete_distance.theta_log_map S = 0 := by
  have hS : S = ⊥ := submodule_extensionality fun x => by
    have hx : x = 0 := funext fun i => isEmptyElim i
    subst hx
    exact iff_of_true S.1.zero_mem (⊥ : A.M.Sub ι).1.zero_mem
  rw [hS, finite_strict_complete_distance.rank_bot_zero]

theorem card_pi_eq_sum {n : ℕ} (S : Fin n → A.M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × Fin n)) = ∑ j, finite_strict_complete_distance.theta_log_map (S j) := finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank S

theorem card_pow_eq_mul (n : ℕ) (S : A.M.Sub ι) : finite_strict_complete_distance.theta_log_map (nsmul_2 n S) = n * finite_strict_complete_distance.theta_log_map S := by
  rw [nsmul_2, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]
  simp

theorem card_pi_unit_eq_sum (U : ι → A.M.Sub Unit) : finite_strict_complete_distance.theta_log_map (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, finite_strict_complete_distance.theta_log_map (U j) := by
  rw [diag_inf_eq_finset_inf, ← matroid_isomorphism.card_eq_of_equiv_x ⟨Equiv.uniqueProd ι Unit, rfl⟩, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]

theorem card_sum_decompose (S : A.M.Sub (ι ⊕ κ)) : finite_strict_complete_distance.theta_log_map (flat S) + finite_strict_complete_distance.theta_log_map (submodule_map_sum_elim_zero S) = finite_strict_complete_distance.theta_log_map S := by
  have existence_of_differentiable_determinant_function : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) ⊥ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) (flat S) := by
    refine submodule_extensionality fun x => ?_
    rw [submodule_inf_membership, mem_preimage_iff_x, sum_inl_reindex_eq_inl_comp, mem_bot_iff_x, mem_map_iff_exists]
    constructor
    · rintro ⟨hx, h0⟩
      have hx' : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        funext z
        cases z with
        | inl i => exact (congrFun h0 i).symm
        | inr k => rfl
      refine ⟨fun k => x (.inr k), ?_, ?_⟩
      · rw [mem_comap_sum_map_iff, hx']
        exact hx
      · rw [sum_elim_zero, hx']
    · rintro ⟨y, hy, rfl⟩
      rw [mem_comap_sum_map_iff] at hy
      rw [sum_elim_zero]
      exact ⟨hy, rfl⟩
  have hinj : Function.Injective (multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ))) := fun y y' h_eval_pair => by
    rw [sum_elim_zero, sum_elim_zero] at h_eval_pair
    funext k
    exact congrFun h_eval_pair (.inr k)
  rw [finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) S, existence_of_differentiable_determinant_function, card_map_injective_submodule_equiv_and_matrix_3 hinj, add_comm]

omit [Fintype κ] in
theorem action_composition_group_action_height_bounds_2 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    multiplicative_action_instance A.M.W (s * t) x = multiplicative_action_instance A.M.W s (multiplicative_action_instance A.M.W t x) := entropy_decomposition_determinant.action_composition_group_action_height_bounds_2 s t x

theorem injective_int_to_rat_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ g)) := by
  classical
  have hq : ∀ u : ι → ℚ, (matrix_map_int_to_ring ℚ g).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ u
    choose z hz using fun i => hb i (Finset.mem_univ i)
    have h_cond : g.mulVec z = 0 := by
      funext k
      have hk := congrFun hu k
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, matrix_map_int_to_ring, Matrix.map_apply, Pi.zero_apply] at hk ⊢
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hz
      simp only [hz, zsmul_eq_mul]
      rw [← mul_zero ((b : ℤ) : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have norm_nonneg_z : z = 0 := hg (h_cond.trans (Matrix.mulVec_zero g).symm)
    funext i
    have hi := hz i
    rw [norm_nonneg_z, Pi.zero_apply, map_zero, zsmul_eq_mul] at hi
    have corollary_Q : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    exact (mul_eq_zero.mp hi.symm).resolve_left corollary_Q
  have hinj : Function.Injective (Matrix.toLin' (matrix_map_int_to_ring ℚ g)) := fun v w hvw => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw
    exact sub_eq_zero.mp (hq _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hs : LinearMap.toMatrix' h * matrix_map_int_to_ring ℚ g = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (matrix_map_int_to_ring ℚ g), ← LinearMap.toMatrix'_comp, hh, LinearMap.toMatrix'_id]
  intro x y hxy
  have key := congrArg (multiplicative_action_instance A.M.W (LinearMap.toMatrix' h)) hxy
  rwa [← entropy_decomposition_determinant.action_composition_group_action_height_bounds_2, ← entropy_decomposition_determinant.action_composition_group_action_height_bounds_2, hs, entropy_decomposition_determinant.gl_rep_one, entropy_decomposition_determinant.gl_rep_one] at key

theorem height_preimage_invariant {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (g_S_bound g S) = finite_strict_complete_distance.theta_log_map S := card_map_injective_submodule_equiv_and_matrix_3 (injective_int_to_rat_matrix hg) S

theorem bin_entropy_nonneg_of_sub_unit (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (finite_strict_complete_distance.theta_log_map U) := by
  have h0 : 0 ≤ finite_strict_complete_distance.theta_log_map U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((finite_strict_complete_distance.val_strictMono_x.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [finite_strict_complete_distance.rank_top_formula, A.mass]
  simp

end submodule_equiv_and_matrix
end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
