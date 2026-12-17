module
public import Proofs.solution_height_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Matrix

section Field

variable {K : Type*} [Field K] {m n r : Type*} [Fintype n] [Fintype r]

private lemma mat_vec_mul_eq_sum_cols (B : Matrix m r K) (y : r → K) : B *ᵥ y = ∑ i, y i • B.col i := by
  ext k
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma exists_finset_spanning_same_submodule {V : Type*} [AddCommGroup V] [Module K V] (v : n → V) :
    ∃ t : Finset n, LinearIndependent K (fun a : t => v a) ∧
      Submodule.span K (Set.range fun a : t => v a) = Submodule.span K (Set.range v) := by
  obtain ⟨b, -, -, h_deformation, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K v) (Set.subset_univ _)
  refine ⟨b.toFinite.toFinset, ?_, ?_⟩
  · show LinearIndepOn K v ↑b.toFinite.toFinset
    rwa [Set.Finite.coe_toFinset]
  · have hr : (Set.range fun a : b.toFinite.toFinset => v a) = v '' b := by
      ext x
      constructor
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨a, by simpa using ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, by simpa using ha⟩, rfl⟩
    rw [hr]
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    exact h_deformation ⟨j, trivial, rfl⟩

private lemma column_basis_from_matrix (A : Matrix m n K) : ∃ t : Finset n,
    LinearIndependent K (A.submatrix id ((↑) : t → n)).col ∧
      ∀ j, ∃ c : t → K, A.submatrix id ((↑) : t → n) *ᵥ c = A.col j := by
  obtain ⟨t, hli, h_deformation⟩ := exists_finset_spanning_same_submodule (K := K) A.col
  refine ⟨t, hli, fun j => ?_⟩
  have hj : A.col j ∈ Submodule.span K (Set.range fun a : t => A.col a) :=
    h_deformation ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hj
  exact ⟨c, by rw [mat_vec_mul_eq_sum_cols]; exact hc⟩

private lemma column_span_transfer {A : Matrix m n K} {B : Matrix m r K}
    (hB : ∀ j, ∃ c, B *ᵥ c = A.col j) {x : n → K} {b : m → K} (hx : A *ᵥ x = b) :
    ∃ y, B *ᵥ y = b := by
  choose c hc using hB
  refine ⟨∑ j, x j • c j, ?_⟩
  rw [Matrix.mulVec_sum, ← hx, mat_vec_mul_eq_sum_cols A]
  simp [Matrix.mulVec_smul, hc]

private def extend_finset_by_zero [DecidableEq n] {R : Type*} [Zero R] (t : Finset n) (y : t → R) : n → R :=
  fun j => if h : j ∈ t then y ⟨j, h⟩ else 0

private lemma matVec_extend_finset [DecidableEq n] (A : Matrix m n K) (t : Finset n) (y : t → K) :
    A *ᵥ extend_finset_by_zero t y = A.submatrix id ((↑) : t → n) *ᵥ y := by
  rw [mat_vec_mul_eq_sum_cols, mat_vec_mul_eq_sum_cols,
    ← Finset.sum_subset (Finset.subset_univ t) fun j _ hj => by simp [extend_finset_by_zero, hj],
    ← Finset.sum_coe_sort t]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extend_finset_by_zero]
  rfl

end Field

namespace bounded_subring_linear_recurrence_and_polynomial_bounds

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype n] in
private lemma extend_finset_fiberwise [DecidableEq n] (t : Finset n) (x : t → bounded_subring_linear_recurrence_and_polynomial_bounds F H) (o : Ω) :
    (fun j => (extend_finset_by_zero t x j).1 o) = extend_finset_by_zero t fun k => (x k).1 o := by
  funext j
  by_cases h : j ∈ t <;> simp [extend_finset_by_zero, h]

omit [Fintype n] in
theorem fiberwise_unique_solution_submatrix {r : Type*} [Fintype r] (M : Matrix m n (bounded_subring_linear_recurrence_and_polynomial_bounds F H))
    (b : m → bounded_subring_linear_recurrence_and_polynomial_bounds F H) (J : r → n) :
    ∃ x : r → bounded_subring_linear_recurrence_and_polynomial_bounds F H, ∀ o, LinearIndependent (F o) ((M.map (gen_element_of_index_schanuel_main_existence o)).submatrix id J).col →
      ∀ y : r → F o, (((M.map (gen_element_of_index_schanuel_main_existence o)).submatrix id J).mulVec y = fun i => (b i).1 o) → y = fun j => (x j).1 o := by
  classical
  let B := M.submatrix id J
  let P : Ω → Prop := fun o => LinearIndependent (F o) (B.map (gen_element_of_index_schanuel_main_existence o)).col ∧
    ∃ y : r → F o, B.map (gen_element_of_index_schanuel_main_existence o) *ᵥ y = fun i => (b i).1 o
  let c : r → ∀ o, F o := fun j o => if h : P o then h.2.choose j else 0
  have hc : ∀ o, P o → B.map (gen_element_of_index_schanuel_main_existence o) *ᵥ (fun j => c j o) = fun i => (b i).1 o := fun o h => by
    simp only [c, h, ↓reduceDIte]
    exact h.2.choose_spec
  refine ⟨fun j => ⟨c j, componentwise_solution_membership B b c (fun o => ?_) j⟩, fun o hli y hy => ?_⟩
  · by_cases h : P o
    · exact Or.inr ⟨h.1, hc o h⟩
    · exact Or.inl fun j => by simp only [c, h, ↓reduceDIte]
  · exact mulVec_injective_iff.mpr hli (hy.trans (hc o ⟨hli, y, hy⟩).symm)

theorem fiberwise_solvable_lift (M : Matrix m n (bounded_subring_linear_recurrence_and_polynomial_bounds F H)) (b : m → bounded_subring_linear_recurrence_and_polynomial_bounds F H)
    (h : ∀ o, ∃ x : n → F o, (M.map (gen_element_of_index_schanuel_main_existence o)).mulVec x = fun i => (b i).1 o) :
    ∃ x : n → bounded_subring_linear_recurrence_and_polynomial_bounds F H, M.mulVec x = b := by
  classical
  choose s hs using fun o => column_basis_from_matrix (M.map (gen_element_of_index_schanuel_main_existence o))
  choose X hX using fun t : Finset n => fiberwise_unique_solution_submatrix M b ((↑) : t → n)
  refine ⟨fun j => ⟨fun o => (extend_finset_by_zero (s o) (X (s o)) j).1 o,
    choice_function_in_family (fun t => extend_finset_by_zero t (X t) j) s⟩, ?_⟩
  funext i
  apply Subtype.ext
  funext o
  obtain ⟨x, hx⟩ := h o
  obtain ⟨y, hy⟩ := column_span_transfer (hs o).2 hx
  change gen_element_of_index_schanuel_main_existence o ((M *ᵥ _) i) = _
  rw [RingHom.map_mulVec]
  have frame_derivative_formula := extend_finset_fiberwise (s o) (X (s o)) o
  change (M.map (gen_element_of_index_schanuel_main_existence o) *ᵥ fun j => (extend_finset_by_zero (s o) (X (s o)) j).1 o) i = _
  rw [frame_derivative_formula, matVec_extend_finset,
    ← hX (s o) o (hs o).1 y hy, hy]

theorem fiberwise_kernel_span (M : Matrix m n (bounded_subring_linear_recurrence_and_polynomial_bounds F H)) :
    ∃ z : n → n → bounded_subring_linear_recurrence_and_polynomial_bounds F H, ∀ o,
      Submodule.span (F o) (Set.range fun a j => (z a j).1 o) = LinearMap.ker (M.map (gen_element_of_index_schanuel_main_existence o)).mulVecLin := by
  classical
  choose s hs using fun o => column_basis_from_matrix (M.map (gen_element_of_index_schanuel_main_existence o))
  choose X hX using fun (t : Finset n) (a : n) => fiberwise_unique_solution_submatrix M (fun i => M i a) ((↑) : t → n)
  let Z : Finset n → n → n → bounded_subring_linear_recurrence_and_polynomial_bounds F H := fun t a => Pi.single a 1 - extend_finset_by_zero t (X t a)
  refine ⟨fun a k => ⟨fun o => (Z (s o) a k).1 o, choice_function_in_family (fun t => Z t a k) s⟩, fun o => ?_⟩
  let y : n → s o → F o := fun a k => (X (s o) a k).1 o
  have hy : ∀ a, (M.map (gen_element_of_index_schanuel_main_existence o)).submatrix id (↑) *ᵥ y a = (M.map (gen_element_of_index_schanuel_main_existence o)).col a := fun a => by
    obtain ⟨c, hc⟩ := (hs o).2 a
    rw [show y a = c from (hX (s o) a o (hs o).1 c hc).symm]
    exact hc
  have hz : (fun a k => (Z (s o) a k).1 o) = fun a => Pi.single a 1 - extend_finset_by_zero (s o) (y a) := by
    funext a k
    have frame_derivative_formula := congr_fun (extend_finset_fiberwise (s o) (X (s o) a) o) k
    simp only [Z, y, Pi.sub_apply, ← frame_derivative_formula]
    by_cases hak : k = a
    · subst hak
      simp
    · simp [hak]
  change Submodule.span (F o) (Set.range fun a k => (Z (s o) a k).1 o) = _
  rw [hz]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [Matrix.mulVec_sub, matVec_extend_finset, hy]
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr (hs o).1 (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, mat_vec_mul_eq_sum_cols (M.map (gen_element_of_index_schanuel_main_existence o))]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • extend_finset_by_zero (s o) (y a) = 0 := by
      funext k
      by_cases hk : k ∈ s o
      · simpa [extend_finset_by_zero, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [extend_finset_by_zero, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - extend_finset_by_zero (s o) (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem fiberwise_left_inverse [DecidableEq n] (M : Matrix m n (bounded_subring_linear_recurrence_and_polynomial_bounds F H))
    (h : ∀ o, LinearIndependent (F o) (M.map (gen_element_of_index_schanuel_main_existence o)).col) :
    ∃ N : Matrix n m (bounded_subring_linear_recurrence_and_polynomial_bounds F H), N * M = 1 := by
  have height_bound_bilinear : ∀ k : n, ∃ x : m → bounded_subring_linear_recurrence_and_polynomial_bounds F H, Mᵀ *ᵥ x = Pi.single k 1 := fun k =>
    fiberwise_solvable_lift Mᵀ _ fun o => by
      classical
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (M.map (gen_element_of_index_schanuel_main_existence o)).mulVecLin
        (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr (h o)))
      have h1 : LinearMap.toMatrix' g * M.map (gen_element_of_index_schanuel_main_existence o) = 1 := by
        rw [← LinearMap.toMatrix'_toLin' (M.map (gen_element_of_index_schanuel_main_existence o)), ← LinearMap.toMatrix'_comp,
          Matrix.toLin'_apply', hg, LinearMap.toMatrix'_id]
      refine ⟨LinearMap.toMatrix' g k, funext fun j => ?_⟩
      have := congr_fun (congr_fun h1 k) j
      by_cases hjk : j = k
      · subst hjk
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, hjk, Matrix.one_apply,
          Ne.symm hjk] using this
  choose N hN using height_bound_bilinear
  refine ⟨Matrix.of N, Matrix.ext fun k j => ?_⟩
  have := congr_fun (hN k) j
  rw [Matrix.mulVec_transpose] at this
  by_cases hjk : j = k
  · subst hjk
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
  · simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, hjk, Ne.symm hjk] using this

omit [Fintype n] in
theorem fiberwise_independent_span_replacement (u : m → n → bounded_subring_linear_recurrence_and_polynomial_bounds F H) {r : ℕ}
    (hr : ∀ o, Module.finrank (F o) (Submodule.span (F o) (Set.range fun a j => (u a j).1 o)) = r) :
    ∃ z : Fin r → n → bounded_subring_linear_recurrence_and_polynomial_bounds F H, ∀ o, LinearIndependent (F o) (fun a j => (z a j).1 o) ∧
      Submodule.span (F o) (Set.range fun a j => (z a j).1 o) =
        Submodule.span (F o) (Set.range fun a j => (u a j).1 o) := by
  classical
  choose t ht using fun o => exists_finset_spanning_same_submodule (K := F o) fun a j => (u a j).1 o
  have hcard : ∀ o, Nat.card (t o) = r := fun o => by
    rw [← hr o, ← (ht o).2, finrank_span_eq_card (ht o).1, Nat.card_eq_fintype_card]
  let Z : Finset m → Fin r → n → bounded_subring_linear_recurrence_and_polynomial_bounds F H := fun t' =>
    if h : Nat.card t' = r then fun a => u ((Finite.equivFinOfCardEq h).symm a) else 0
  refine ⟨fun a j => ⟨fun o => (Z (t o) a j).1 o, choice_function_in_family (fun t' => Z t' a j) t⟩, fun o => ?_⟩
  have hz : (fun a j => (Z (t o) a j).1 o) =
      (fun a : t o => fun j => (u a j).1 o) ∘ (Finite.equivFinOfCardEq (hcard o)).symm := by
    funext a j
    simp only [Z, Function.comp_apply]
    rw [dite_eq_left_of_eq_true (eq_true (hcard o))]
  change LinearIndependent (F o) (fun a j => (Z (t o) a j).1 o) ∧
    Submodule.span (F o) (Set.range fun a j => (Z (t o) a j).1 o) = _
  rw [hz, (Equiv.surjective _).range_comp]
  exact ⟨(ht o).1.comp _ (Equiv.injective _), (ht o).2⟩

end bounded_subring_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
