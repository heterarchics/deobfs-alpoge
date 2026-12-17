module

public import Proofs.submodule_lattice_ops
public import Proofs.filtered_quotient_submodule

@[expose] public section

open Matrix
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_annihilator

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def constrained_kernel_image_submodule (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (base_tag_true W k)).map (base_tag_true W p)

variable {U}

theorem constrained_kernel_image_membership {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ constrained_kernel_image_submodule U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ base_tag_true W k y = 0 ∧ base_tag_true W p y = x := by
  simp only [constrained_kernel_image_submodule, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem kernel_from_rows_decomposition {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    base_tag_true W (fromRows k k') y = 0 ↔ base_tag_true W k y = 0 ∧ base_tag_true W k' y = 0 := by
  simp only [matrix_toLin_fromRows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem kernel_from_blocks_decomposition {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    base_tag_true W (fromBlocks k 0 0 k') y = 0 ↔ base_tag_true W k (fun j => y (.inl j)) = 0 ∧ base_tag_true W k' (fun j => y (.inr j)) = 0 := by
  simp only [matrix_toLin_fromBlocks, mulVec_zero_2, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem constrained_kernel_image_sum_decomposition {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ constrained_kernel_image_submodule U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      base_tag_true W k (Sum.elim y z) = 0 ∧ base_tag_true W p (Sum.elim y z) = x := by
  rw [constrained_kernel_image_membership]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem annihilator_zero_matrix_is_bot (a : ν → T) (k : Matrix μ ν R) : constrained_kernel_image_submodule U a k (0 : Matrix ι ν R) = ⊥ := by simp [constrained_kernel_image_submodule]

theorem annihilator_map_composition [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (constrained_kernel_image_submodule U a k p).map (base_tag_true W t) = constrained_kernel_image_submodule U a k (t * p) := by
  rw [constrained_kernel_image_submodule, constrained_kernel_image_submodule, matrix_linear_map_comp, Submodule.map_comp]

theorem annihilator_inter_comap_eq_annihilator_fromRows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    constrained_kernel_image_submodule U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (base_tag_true W t) = constrained_kernel_image_submodule U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, constrained_kernel_image_membership, kernel_from_rows_decomposition, mulVec_mul_assoc]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem annihilator_sup_block_decomposition (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    constrained_kernel_image_submodule U a k p ⊔ constrained_kernel_image_submodule U a' k' p' = constrained_kernel_image_submodule U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, constrained_kernel_image_sum_decomposition, kernel_from_blocks_decomposition, matrix_toLin_fromCols, Sum.elim_inl, Sum.elim_inr]
  simp only [constrained_kernel_image_membership]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem annihilator_inter_block_decomposition (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : constrained_kernel_image_submodule U a k p ⊓ constrained_kernel_image_submodule U a' k' p' =
      constrained_kernel_image_submodule U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, constrained_kernel_image_sum_decomposition, kernel_from_rows_decomposition, kernel_from_blocks_decomposition, matrix_toLin_fromCols, Sum.elim_inl,
    Sum.elim_inr, matrix_toLin_neg_apply, mulVec_zero_2, add_zero, add_neg_eq_zero]
  simp only [constrained_kernel_image_membership]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem annihilator_comap_with_trivial_element [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (constrained_kernel_image_submodule U a k p).comap (base_tag_true W t) =
      constrained_kernel_image_submodule U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, constrained_kernel_image_sum_decomposition, kernel_from_rows_decomposition, matrix_toLin_fromCols, Sum.elim_inl,
    Sum.elim_inr, matrix_toLin_neg_apply, mulVec_zero_2, mulVec_one_x, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [constrained_kernel_image_membership]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

structure valuation_matrix_data (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [fintype_nu : Fintype ν]
  [h_fintype_2 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] valuation_matrix_data.fintype_nu valuation_matrix_data.h_fintype_2

variable (U) in
def valuation_matrix_data.val (w : valuation_matrix_data R T ι) : Submodule R (ι → W) := constrained_kernel_image_submodule U w.a w.k w.p

theorem annihilator_data_bot_mem {t₀ : T} (h₀ : U t₀ = ⊤) : submodule_family_closed R W fun ι => Set.range (valuation_matrix_data.val U : valuation_matrix_data R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, annihilator_zero_matrix_is_bot _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (annihilator_inter_block_decomposition w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (annihilator_sup_block_decomposition w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (annihilator_map_composition w.a w.k w.p t).symm⟩
  mem_comap_of_mem_valuation_subring := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (annihilator_comap_with_trivial_element h₀ w.a w.k w.p t).symm⟩

theorem annihilator_empty_rows_sup_formula (a : ν → T) (t : Matrix κ ν R) : constrained_kernel_image_submodule U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := constrained_kernel_image_membership.1 hx
    have : base_tag_true W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [mulVec_apply_x]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine constrained_kernel_image_membership.2 ⟨Pi.single i u, fun j => ?_, mulVec_zero_2 _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [mulVec_apply_x, Pi.single_apply]

end entropy_decomposition_determinant.submodule_rank_annihilator
