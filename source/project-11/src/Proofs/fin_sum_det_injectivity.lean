import Proofs.diophantine_approximation_2
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix Function

namespace determinant_splitting

variable {K : Type} [Field K] {n k m : ℕ}

def fin_sum_equiv_determinant_splitting_and_injections (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def fin_sum_map {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((fin_sum_equiv_determinant_splitting_and_injections h).symm i)

theorem fin_sum_map_inl {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    fin_sum_map h f g (fin_sum_equiv_determinant_splitting_and_injections h (Sum.inl a)) = f a := by
  simp [fin_sum_map]

theorem fin_sum_map_inr {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    fin_sum_map h f g (fin_sum_equiv_determinant_splitting_and_injections h (Sum.inr a)) = g a := by
  simp [fin_sum_map]

theorem fin_sum_map_update_inr {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    fin_sum_map h f (update g j x) = update (fin_sum_map h f g) (fin_sum_equiv_determinant_splitting_and_injections h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (fin_sum_equiv_determinant_splitting_and_injections h).surjective i
  rcases t with a | a
  · rw [fin_sum_map_inl, update_of_ne (by simp), fin_sum_map_inl]
  · rw [fin_sum_map_inr]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), fin_sum_map_inr]

theorem fin_sum_map_injective {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (fin_sum_map h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (fin_sum_equiv_determinant_splitting_and_injections h).surjective i
  obtain ⟨y, rfl⟩ := (fin_sum_equiv_determinant_splitting_and_injections h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [fin_sum_map_inl, fin_sum_map_inr] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem fin_sum_map_not_injective {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (fin_sum_map h f g) := fun hinj =>
  Sum.inl_ne_inr ((fin_sum_equiv_determinant_splitting_and_injections h).injective (hinj (by rw [fin_sum_map_inl, fin_sum_map_inr, hab])))

theorem det_zero_non_injective_index (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, kernel_nonzero⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq kernel_nonzero (by funext l; simp [hij])

theorem det_nondegenerate_injective_index {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def block_det (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (fin_sum_map h w v)).det

theorem block_det_update_row [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    block_det h w (update v j x) =
      (updateRow (Matrix.of (fin_sum_map h w v)) (fin_sum_equiv_determinant_splitting_and_injections h (Sum.inr j)) x).det := by
  rw [block_det, fin_sum_map_update_inr]
  rfl

def det_multilinear_from_rows (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := block_det h w v
  map_update_add' v j x y := by
    rw [block_det_update_row, block_det_update_row, block_det_update_row, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [block_det_update_row, block_det_update_row, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j boolean_component_weight hij := by
    refine det_zero_of_row_eq (i := fin_sum_equiv_determinant_splitting_and_injections h (Sum.inr i)) (j := fin_sum_equiv_determinant_splitting_and_injections h (Sum.inr j))
      (by simpa using hij) ?_
    show fin_sum_map h w v _ = fin_sum_map h w v _
    rw [fin_sum_map_inr, fin_sum_map_inr, boolean_component_weight]

theorem det_split_via_composition (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    block_det h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ fin_sum_map h α β)).det := by
  unfold block_det
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (fin_sum_equiv_determinant_splitting_and_injections h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, fin_sum_map_inl, fin_sum_map_inr]

theorem det_split_zero_on_repeated_row (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    block_det h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [det_split_via_composition]
  exact det_zero_non_injective_index u (fin_sum_map_not_injective h a b hab)

theorem det_split_nonzero_independent (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : block_det h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [det_split_via_composition]
  exact det_nondegenerate_injective_index hu (fin_sum_map_injective h hα hβ hαβ)

theorem fin_choose_k_index_injective {s : ℕ} (I : Fin (n.choose s)) : Injective (index_to_s_subset n s I) := by
  unfold index_to_s_subset
  exact (Finset.orderEmbOfFin _ _).injective

theorem combinatorial_embedding_range {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (index_to_s_subset n s I) = ↑((equiv_s_subsets_to_fin n s).symm I).1 := by
  unfold index_to_s_subset
  exact Finset.range_orderEmbOfFin _ _

theorem combinatorial_embedding_eq_iff {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, index_to_s_subset n s I c ∈ Set.range (index_to_s_subset n s J)) : I = J := by
  have hsub : ((equiv_s_subsets_to_fin n s).symm I).1 ⊆ ((equiv_s_subsets_to_fin n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (index_to_s_subset n s I) := by
      rw [combinatorial_embedding_range]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [combinatorial_embedding_range] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((equiv_s_subsets_to_fin n s).symm I).2, ((equiv_s_subsets_to_fin n s).symm J).2])
  exact (equiv_s_subsets_to_fin n s).symm.injective (Subtype.ext heq)

theorem injective_map_factors_through_combinatorial {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = index_to_s_subset n m I (σ c) := by
  classical
  let S : s_subsets_of_fin_n n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (index_to_s_subset n m (equiv_s_subsets_to_fin n m S)) = Set.range b := by
    rw [combinatorial_embedding_range, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, index_to_s_subset n m (equiv_s_subsets_to_fin n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (index_to_s_subset n m (equiv_s_subsets_to_fin n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ h_convolution using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← h_convolution c, ← h_convolution c', hcc])
  exact ⟨equiv_s_subsets_to_fin n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (h_convolution c).symm⟩

theorem alternating_map_single_index (I : Fin (n.choose m)) :
    max_minors_matrix (fun c => (Pi.single (index_to_s_subset n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases left_kernel_of_one_minus_eps : J = I
  · subst left_kernel_of_one_minus_eps
    have h1 : (Matrix.of fun a b => (Pi.single (index_to_s_subset n m J b) (1 : K) : Fin n → K)
        (index_to_s_subset n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (fin_choose_k_index_injective J).eq_iff, hab, Ne.symm hab]
    simp only [max_minors_matrix, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne left_kernel_of_one_minus_eps]
    obtain ⟨c, hc⟩ : ∃ c, index_to_s_subset n m I c ∉ Set.range (index_to_s_subset n m J) := by
      by_contra hcon
      push Not at hcon
      exact left_kernel_of_one_minus_eps (combinatorial_embedding_eq_iff hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def det_split_coefficient_vector (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => block_det h w fun a => Pi.single (index_to_s_subset n m J a) 1

def det_row_alternating_map (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (index_to_s_subset n m I))

theorem det_row_map_eval_eq (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    det_row_alternating_map I v = max_minors_matrix v I := by
  rw [max_minors_matrix, ← det_transpose]
  rfl

theorem finset_sum_multilinear_apply {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem dot_product_det_identity (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    det_split_coefficient_vector h w ⬝ᵥ max_minors_matrix v = block_det h w v := by
  classical
  have key : (∑ I, det_split_coefficient_vector h w I • det_row_alternating_map I) = det_multilinear_from_rows h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := injective_map_factors_through_combinatorial hb
    have boolean_component_weight : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (index_to_s_subset n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [boolean_component_weight, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [finset_sum_multilinear_apply]
    simp only [AlternatingMap.smul_apply, det_row_map_eval_eq, alternating_map_single_index, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have boolean_component_weight := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [finset_sum_multilinear_apply, AlternatingMap.smul_apply, det_row_map_eval_eq, smul_eq_mul] at boolean_component_weight
  exact boolean_component_weight

def compl_equiv_subsets (h : k + m = n) : s_subsets_of_fin_n n m ≃ s_subsets_of_fin_n n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def fin_choose_compl_equiv (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (equiv_s_subsets_to_fin n m).symm.trans ((compl_equiv_subsets h).trans (equiv_s_subsets_to_fin n k))

theorem complement_range_of_complementary_subset (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (index_to_s_subset n k (fin_choose_compl_equiv h J)) = (Set.range (index_to_s_subset n m J))ᶜ := by
  rw [combinatorial_embedding_range, combinatorial_embedding_range]
  simp [fin_choose_compl_equiv, compl_equiv_subsets]

theorem sign_relation_between_complementary_determinants (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ det_split_coefficient_vector h w J = ε * max_minors_matrix w (fin_choose_compl_equiv h J) := by
  classical
  have hdisj : ∀ a b, index_to_s_subset n k (fin_choose_compl_equiv h J) a ≠ index_to_s_subset n m J b := by
    intro a b hab
    have h1 : index_to_s_subset n k (fin_choose_compl_equiv h J) a ∈ (Set.range (index_to_s_subset n m J))ᶜ := by
      rw [← complement_range_of_complementary_subset h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (fin_sum_map h (index_to_s_subset n k (fin_choose_compl_equiv h J)) (index_to_s_subset n m J)) :=
    fin_sum_map_injective h (fin_choose_k_index_injective _) (fin_choose_k_index_injective _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (fin_sum_map h w fun a => Pi.single (index_to_s_subset n m J a) 1)
  have h_reindex : (M.submatrix id τ).submatrix (fin_sum_equiv_determinant_splitting_and_injections h) (fin_sum_equiv_determinant_splitting_and_injections h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (index_to_s_subset n k (fin_choose_compl_equiv h J) b))
        (Matrix.of fun a b => w a (index_to_s_subset n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, fin_sum_map_inl]
    · simp [M, τ, fin_sum_map_inl, fin_sum_map_inr]
    · simp [M, τ, fin_sum_map_inl, fin_sum_map_inr, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, fin_sum_map_inr]
      · simp [M, τ, fin_sum_map_inr, Pi.single_apply, (fin_choose_k_index_injective J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have det_bound_divisibility : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = max_minors_matrix w (fin_choose_compl_equiv h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (fin_sum_equiv_determinant_splitting_and_injections h), h_reindex, det_fromBlocks_zero₂₁,
      det_one, mul_one, max_minors_matrix, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← det_bound_divisibility, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem vandermonde_invariant_under_sign_and_permutation {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    degree_weight_finsupp (fun i => ε i * x (c i)) = degree_weight_finsupp x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (fun i => ε i * x (c i)) = infinite_place_sup_norm_height_and_lattice_definitions w x := by
    intro w
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finite_place_sup_norm v (fun i => ε i * x (c i)) = finite_place_sup_norm v x := by
    intro v
    unfold finite_place_sup_norm
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [degree_weight_finsupp, height_product_height_and_lattice_definitions, h1, h2]

end Height

theorem card_fin_ge_k (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have is_unit_preserved_under_ring_map : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, is_unit_preserved_under_ring_map, Nat.card_Ico]

theorem linear_indep_minors_from_lin_indep_matrix (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : s_subsets_of_fin_n n m => max_minors_matrix fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => det_split_coefficient_vector h (fun a => u ((compl_equiv_subsets h S).1.orderEmbOfFin
    (compl_equiv_subsets h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, dot_product_det_identity,
    smul_eq_mul] at hφ
  have imag_lower_bound : ∀ x, x ∈ (compl_equiv_subsets h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (det_split_nonzero_independent h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (imag_lower_bound _).mp
      (Finset.orderEmbOfFin_mem (compl_equiv_subsets h S).1 (compl_equiv_subsets h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have height_eq_one_when_in_ring : t ∈ Set.range ((compl_equiv_subsets h S).1.orderEmbOfFin (compl_equiv_subsets h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((imag_lower_bound t).mpr htS)
    have height_of_pair_u_one : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := height_eq_one_when_in_ring
    obtain ⟨b, hb⟩ := height_of_pair_u_one
    rw [det_split_zero_on_repeated_row h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end determinant_splitting

open determinant_splitting in
theorem minor_orthogonality_existence_main_result : minor_orthogonality_existence := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : s_subsets_of_fin_n n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, card_fin_ge_k n k⟩, rfl⟩
  let P : Finset (s_subsets_of_fin_n n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ left_kernel_of_one_minus_eps
      rw [left_kernel_of_one_minus_eps, hJ₀, Finset.mem_filter] at hi
      omega
    · intro kernel_nonzero
      by_contra hcon
      push Not at hcon
      refine kernel_nonzero (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have third_component_3 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨det_split_coefficient_vector h (restrict_columns u k hk.le),
    fun c => max_minors_matrix fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have kernel_nonzero := det_split_nonzero_independent h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply kernel_nonzero
    have hd := dot_product_det_identity h (restrict_columns u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using sign_relation_between_complementary_determinants h (restrict_columns u k hk.le)
    rw [show det_split_coefficient_vector h (restrict_columns u k hk.le) =
      fun J => ε J * max_minors_matrix (restrict_columns u k hk.le) (fin_choose_compl_equiv h J) from funext hξ]
    exact vandermonde_invariant_under_sign_and_permutation (fin_choose_compl_equiv h) ε hε _
  ·
    exact (linear_indep_minors_from_lin_indep_matrix h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (dot_product_det_identity h _ _).trans ?_
    obtain ⟨i, h_not_mem, hik⟩ := third_component_3 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr h_not_mem
    obtain ⟨b, hb⟩ := hi
    exact det_split_zero_on_repeated_row h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, third_component_3 c, rfl⟩

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
