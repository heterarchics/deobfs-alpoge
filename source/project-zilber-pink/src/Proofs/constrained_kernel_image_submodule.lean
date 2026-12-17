module

public import Proofs.submodule_lattice_operations_2
public import Proofs.filtered_quotient_submodule

@[expose] public section

open Matrix
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_annihilator

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def unique_solution_bound (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (multiplicative_action_instance W k)).map (multiplicative_action_instance W p)

variable {U}

theorem membership_char_exists {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ unique_solution_bound U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ multiplicative_action_instance W k y = 0 ∧ multiplicative_action_instance W p y = x := by
  simp only [unique_solution_bound, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearMap.mem_ker, and_assoc]

private theorem sum_elim_zero_iff_submodule_constructions {α β M : Type*} [Zero M] {f : α → M} {g : β → M} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => hf ▸ hg ▸ Sum.elim_zero_zero⟩

theorem fromRows_kernel_iff {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    multiplicative_action_instance W (fromRows k k') y = 0 ↔ multiplicative_action_instance W k y = 0 ∧ multiplicative_action_instance W k' y = 0 := by
  rw [matrix_toLin_fromRows]
  exact sum_elim_zero_iff_submodule_constructions

theorem fromBlocks_kernel_iff {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    multiplicative_action_instance W (fromBlocks k 0 0 k') y = 0 ↔
      multiplicative_action_instance W k (fun j => y (.inl j)) = 0 ∧ multiplicative_action_instance W k' (fun j => y (.inr j)) = 0 := by
  rw [block_diag_matrix_vec]
  simp only [graded_map_preserves_zero, add_zero, zero_add]
  exact sum_elim_zero_iff_submodule_constructions

theorem sum_elim_membership_char {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ unique_solution_bound U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      multiplicative_action_instance W k (Sum.elim y z) = 0 ∧ multiplicative_action_instance W p (Sum.elim y z) = x := by
  rw [membership_char_exists]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e : Sum.elim (fun j => y (.inl j)) (fun j => y (.inr j)) = y := Sum.elim_comp_inl_inr y
    exact ⟨_, _, fun j => hy (.inl j), fun j => hy (.inr j), e ▸ hk, e ▸ hp⟩
  · rintro ⟨y, z, hy, hz, hk, hp⟩
    exact ⟨Sum.elim y z, fun | .inl j => hy j | .inr j => hz j, hk, hp⟩

theorem zero_matrix_gives_bot (a : ν → T) (k : Matrix μ ν R) : unique_solution_bound U a k (0 : Matrix ι ν R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, -, rfl⟩ := membership_char_exists.1 hx
  exact (Submodule.mem_bot R).2 (graded_map_preserves_zero y)

theorem map_composition_matrix [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (unique_solution_bound U a k p).map (multiplicative_action_instance W t) = unique_solution_bound U a k (t * p) := by
  rw [unique_solution_bound, unique_solution_bound, group_action_mul_compat_group_action_lie_algebra, Submodule.map_comp]

theorem comap_kernel_intersection_eq_kernel_from_rows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    unique_solution_bound U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (multiplicative_action_instance W t) = unique_solution_bound U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, membership_char_exists,
    fromRows_kernel_iff, action_composition_group_action_height_bounds_2]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, ht⟩
    exact ⟨y, hy, ⟨hk, ht⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, ht⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, ht⟩

theorem sup_kernel_block_matrix (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) :
    unique_solution_bound U a k p ⊔ unique_solution_bound U a' k' p' =
      unique_solution_bound U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  rw [Submodule.mem_sup, sum_elim_membership_char]
  simp only [fromBlocks_kernel_iff, matrix_vec_mul_fromCols, Sum.elim_inl, Sum.elim_inr, membership_char_exists]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩

theorem inf_kernel_block_matrix (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) : unique_solution_bound U a k p ⊓ unique_solution_bound U a' k' p' =
      unique_solution_bound U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  rw [Submodule.mem_inf, sum_elim_membership_char, membership_char_exists, membership_char_exists]
  simp only [fromRows_kernel_iff, fromBlocks_kernel_iff, matrix_vec_mul_fromCols, action_neg_invariant, graded_map_preserves_zero, add_zero,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', hz'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, hz'.symm⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, he⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', he.symm⟩

theorem comap_kernel_trivial_element [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T)
    (k : Matrix μ ν R) (p : Matrix κ ν R) (t : Matrix κ ι R) : (unique_solution_bound U a k p).comap (multiplicative_action_instance W t) =
      unique_solution_bound U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t)))
        (fromCols 0 1) := by
  ext x
  rw [Submodule.mem_comap, membership_char_exists, sum_elim_membership_char]
  simp only [fromRows_kernel_iff, matrix_vec_mul_fromCols, action_neg_invariant, graded_map_preserves_zero, gl_rep_one, add_zero, zero_add,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr, h₀, Submodule.mem_top, implies_true, true_and]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    exact ⟨y, x, hy, ⟨hk, hp⟩, rfl⟩
  · rintro ⟨y, z, hy, ⟨hk, hp⟩, rfl⟩
    exact ⟨y, hy, hk, hp⟩

structure valuation_matrix_data (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [fintype_nu : Fintype ν]
  [h_fintype_3 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] valuation_matrix_data.fintype_nu valuation_matrix_data.h_fintype_3

variable (U) in
def valuation_matrix_data.val (w : valuation_matrix_data R T ι) : Submodule R (ι → W) := unique_solution_bound U w.a w.k w.p

theorem range_surjective_property {t₀ : T} (h₀ : U t₀ = ⊤) :
    DistinguishedSubmoduleSet R W fun ι => Set.range (valuation_matrix_data.val U : valuation_matrix_data R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨valuation_matrix_data.mk (Empty.elim : Empty → T) (0 : Matrix Empty Empty R) 0, zero_matrix_gives_bot _ _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨valuation_matrix_data.mk (Sum.elim w.a v.a) (fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)))
      (fromCols w.p 0), (inf_kernel_block_matrix _ _ _ _ _ _).symm⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨valuation_matrix_data.mk (Sum.elim w.a v.a) (fromBlocks w.k 0 0 v.k) (fromCols w.p v.p),
      (sup_kernel_block_matrix _ _ _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨valuation_matrix_data.mk w.a w.k (t * w.p), (map_composition_matrix _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨valuation_matrix_data.mk (Sum.elim w.a fun _ : ι => t₀) (fromRows (fromCols w.k 0) (fromCols w.p (-t)))
      (fromCols 0 1), (comap_kernel_trivial_element h₀ _ _ _ _).symm⟩

theorem kernel_empty_rows_sup_formula (a : ν → T) (t : Matrix κ ν R) : unique_solution_bound U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  have hk : LinearMap.ker (multiplicative_action_instance W (0 : Matrix Empty ν R)) = ⊤ := by
    rw [matrix_to_linear_map_zero, LinearMap.ker_zero]
  rw [unique_solution_bound, hk, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [mulVec_apply_x, Pi.single_apply]

end entropy_decomposition_determinant.submodule_rank_annihilator
