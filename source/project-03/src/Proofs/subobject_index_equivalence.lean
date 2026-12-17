module

public import Proofs.submodule_matrix_membership

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
namespace submodule_equiv_and_matrix
variable {A : adelic_structure} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def structure_sigma_decomposition_and_lattice (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, bounded_equiv e S = S'

theorem sub_equiv_of_mem_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : bounded_equiv e S = S' :=
  sub_ext_of_mem_iff fun x => (mem_equiv_iff e S x).trans (h x)

theorem sub_equiv_mem_iff_submodule_equiv_and_matrix_2 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : bounded_equiv e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, mem_equiv_iff]

theorem structure_sigma_decomposition_and_lattice.Le_refl (S : A.M.Sub ι) : structure_sigma_decomposition_and_lattice S S := ⟨.refl ι, sub_equiv_of_mem_iff _ fun _ => Iff.rfl⟩

theorem structure_sigma_decomposition_and_lattice.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : structure_sigma_decomposition_and_lattice S S') : structure_sigma_decomposition_and_lattice S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, sub_equiv_of_mem_iff _ fun x => ?_⟩
  rw [← sub_equiv_mem_iff_submodule_equiv_and_matrix_2 h]
  simp

theorem structure_sigma_decomposition_and_lattice.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : structure_sigma_decomposition_and_lattice S S') (h' : structure_sigma_decomposition_and_lattice S' S'') :
    structure_sigma_decomposition_and_lattice S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', sub_equiv_of_mem_iff _ fun x => ?_⟩
  rw [← sub_equiv_mem_iff_submodule_equiv_and_matrix_2 h', ← sub_equiv_mem_iff_submodule_equiv_and_matrix_2 h]
  rfl

theorem structure_sigma_decomposition_and_lattice.sub_equiv_congr {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : structure_sigma_decomposition_and_lattice S S') (h' : structure_sigma_decomposition_and_lattice T T') :
    structure_sigma_decomposition_and_lattice (sub_equiv_congr S T) (sub_equiv_congr S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', sub_equiv_of_mem_iff _ fun x => ?_⟩
  rw [mem_sup_sum_iff, mem_sup_sum_iff, ← sub_equiv_mem_iff_submodule_equiv_and_matrix_2 h', ← sub_equiv_mem_iff_submodule_equiv_and_matrix_2 h]
  rfl

theorem structure_sigma_decomposition_and_lattice.power_two_le_n {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : structure_sigma_decomposition_and_lattice S S') (n : ℕ) : structure_sigma_decomposition_and_lattice (power_two_le_n n S) (power_two_le_n n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), sub_equiv_of_mem_iff _ fun x => ?_⟩
  rw [mem_sub_iSup, mem_sub_iSup]
  refine forall_congr' fun j => ?_
  rw [← sub_equiv_mem_iff_submodule_equiv_and_matrix_2 h]
  rfl

theorem sub_equiv_comm (S : A.M.Sub ι) (T : A.M.Sub κ) : structure_sigma_decomposition_and_lattice (sub_equiv_congr S T) (sub_equiv_congr T S) :=
  ⟨Equiv.sumComm ι κ, sub_equiv_of_mem_iff _ fun x => by rw [mem_sup_sum_iff, mem_sup_sum_iff, and_comm]; rfl⟩

theorem sub_equiv_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    structure_sigma_decomposition_and_lattice (sub_equiv_congr (sub_equiv_congr S T) V) (sub_equiv_congr S (sub_equiv_congr T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, sub_equiv_of_mem_iff _ fun x => by simp only [mem_sup_sum_iff, and_assoc]; rfl⟩

theorem sub_equiv_empty_right [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : structure_sigma_decomposition_and_lattice (sub_equiv_congr S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, sub_equiv_of_mem_iff _ fun x => ?_⟩
  rw [mem_sup_sum_iff, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem sub_equiv_nsmul_distrib (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    structure_sigma_decomposition_and_lattice (power_two_le_n n (sub_equiv_congr S T)) (sub_equiv_congr (power_two_le_n n S) (power_two_le_n n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, sub_equiv_of_mem_iff _ fun x => by simp only [mem_sup_sum_iff, mem_sub_iSup, forall_and]; rfl⟩

theorem nsmul_pi_eq_pi_fin (n : ℕ) (U : ι → A.M.Sub Unit) :
    power_two_le_n n (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf fun p : ι × Fin n => U p.1 :=
  sub_ext_of_mem_iff fun x => by
    simp only [mem_sub_iSup, pi_sub_mem_iff, Prod.forall]
    exact forall_comm

theorem sub_equiv_nsmul_nsmul (m n : ℕ) (S : A.M.Sub ι) : structure_sigma_decomposition_and_lattice (power_two_le_n m (power_two_le_n n S)) (power_two_le_n (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), sub_equiv_of_mem_iff _ fun x => ?_⟩
  simp only [mem_sub_iSup]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def sum_sigma_equiv_prod_fin_succ (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem sub_equiv_succ_decompose {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    bounded_equiv (sum_sigma_equiv_prod_fin_succ ι n) (sub_equiv_congr (S 0) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin n => S j.succ)) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S :=
  sub_equiv_of_mem_iff _ fun x => by
    rw [mem_sup_sum_iff, mem_sub_iSup, mem_sub_iSup, Fin.forall_fin_succ]
    rfl

theorem sub_equiv_nsmul_succ (n : ℕ) (S : A.M.Sub ι) : structure_sigma_decomposition_and_lattice (sub_equiv_congr S (power_two_le_n n S)) (power_two_le_n (n + 1) S) :=
  ⟨sum_sigma_equiv_prod_fin_succ ι n, sub_equiv_succ_decompose fun _ => S⟩

theorem rank_map_injective_matrix {t : Matrix κ ι ℚ} (ht : Function.Injective (base_tag_true A.M.W t)) (S : A.M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (matroid_structure_entropy_decomposition_determinant_2.Sub.map t S : A.M.Sub κ) = finite_strict_complete_distance.log_cubed_bound S := by
  have hk : S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ = ⊥ := sub_ext_of_mem_iff fun x => by
    rw [mem_submodule_inf_iff, mem_sub_comap, mem_submodule_bot_iff, mem_submodule_bot_iff, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [finite_strict_complete_distance.entropy_map_add_comap t S, hk, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem structure_sigma_decomposition_and_lattice.sub_equiv_card {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : structure_sigma_decomposition_and_lattice S S') : finite_strict_complete_distance.log_cubed_bound S = finite_strict_complete_distance.log_cubed_bound S' := by
  obtain ⟨e, rfl⟩ := h
  refine (rank_map_injective_matrix (fun x y h => ?_) S).symm
  rw [equiv_matrix_vec_mul, equiv_matrix_vec_mul] at h
  ext i
  simpa using congrFun h (e i)

theorem card_empty_submodule [IsEmpty ι] (S : A.M.Sub ι) : finite_strict_complete_distance.log_cubed_bound S = 0 := by
  have : S = ⊥ := sub_ext_of_mem_iff fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]

theorem card_pi_submodule {n : ℕ} (S : Fin n → A.M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × Fin n)) = ∑ j, finite_strict_complete_distance.log_cubed_bound (S j) := by
  induction n with
  | zero => simp [card_empty_submodule]
  | succ n ih => rw [← structure_sigma_decomposition_and_lattice.sub_equiv_card ⟨_, sub_equiv_succ_decompose S⟩, finite_strict_complete_distance.entropy_of_sum_add, ih, Fin.sum_univ_succ]

theorem rank_smul_submodule (n : ℕ) (S : A.M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (power_two_le_n n S) = n * finite_strict_complete_distance.log_cubed_bound S := by
  simp [card_pi_submodule]

theorem rank_iSup_family (U : ι → A.M.Sub Unit) : finite_strict_complete_distance.log_cubed_bound (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, finite_strict_complete_distance.log_cubed_bound (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : structure_sigma_decomposition_and_lattice (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (matrix_step_filtration_foundations.singletons_iInf U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, sub_equiv_of_mem_iff _ fun x => by
      rw [mem_sub_iSup, pi_sub_mem_iff, ← e.forall_congr_right]
      rfl⟩
  rw [← this.sub_equiv_card, card_pi_submodule, e.sum_comp fun j => finite_strict_complete_distance.log_cubed_bound (U j)]

theorem rank_summand_decomposition (S : A.M.Sub (ι ⊕ κ)) : finite_strict_complete_distance.log_cubed_bound (flat S) + finite_strict_complete_distance.log_cubed_bound (invariant_2 S) = finite_strict_complete_distance.log_cubed_bound S := by
  have hk : S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) ⊥ = mapped_sub (right_inclusion_matrix ι κ) (flat S) := sub_ext_of_mem_iff fun x => by
    rw [mem_submodule_inf_iff, mem_sub_comap, mem_submodule_bot_iff, mem_sub_map, sum_inl_reindex]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [sub_mem_sum_inr, e], by rwa [sum_inr_reindex]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [sum_inr_reindex]
      exact ⟨(sub_mem_sum_inr S y).1 hy, rfl⟩
  have hi : Function.Injective (base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ))) := fun x y h => by
    rw [sum_inr_reindex, sum_inr_reindex] at h
    ext k
    exact congrFun h (.inr k)
  rw [finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) S, hk, rank_map_injective_matrix hi, add_comm]

omit [Fintype κ] in
theorem mulVec_mul_assoc (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    base_tag_true A.M.W (s * t) x = base_tag_true A.M.W s (base_tag_true A.M.W t x) := by
  ext k
  simp only [mulVec_apply_x, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem injective_int_matrix_implies_rational_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (base_tag_true A.M.W (matrix_map_int_to_ring ℚ g)) := by
  classical
  have hq : Function.Injective (matrix_map_int_to_ring ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (matrix_map_int_to_ring ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (matrix_map_int_to_ring ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * matrix_map_int_to_ring ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : base_tag_true A.M.W (LinearMap.toMatrix' s) (base_tag_true A.M.W (matrix_map_int_to_ring ℚ g) x) = x := by
    rw [← mulVec_mul_assoc, h1]
    ext i
    simp [mulVec_apply_x, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem matrix_action_preserves_rank {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (mapped_sub g S) = finite_strict_complete_distance.log_cubed_bound S := rank_map_injective_matrix (injective_int_matrix_implies_rational_injective hg) S

theorem binEntropy_nonneg_of_rank (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (finite_strict_complete_distance.log_cubed_bound U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((finite_strict_complete_distance.val_strictMono_x.monotone le_top).trans A.mass.le)

end submodule_equiv_and_matrix
end adelic_structure
end entropy_decomposition_determinant
