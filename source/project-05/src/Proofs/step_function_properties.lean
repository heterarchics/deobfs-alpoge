module

public import Proofs.lattice_val_measure
public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

def step_at (x : step_function_structure_entropy_decomposition_determinant L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem step_at_bot_eq_top (x : step_function_structure_entropy_decomposition_determinant L) : x.step_at ⊥ = ⊤ := rfl
@[simp] theorem step_at_coe_eq_step (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.step_at a = x.step a := rfl
theorem step_at_antitone (x : step_function_structure_entropy_decomposition_determinant L) : Antitone x.step_at := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def upper_set (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem upper_set_bot_eq_univ : upper_set ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem upper_set_coe_eq_icI (a : ℝ) : upper_set a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem upper_set_max_eq_inter (a b : WithBot ℝ) : upper_set (max a b) = upper_set a ∩ upper_set b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem upper_set_measurable (a : WithBot ℝ) : MeasurableSet (upper_set a) := by
  induction a <;> simp

abbrev pair_withbot := WithBot ℝ × WithBot ℝ
def product_upper_set (p : pair_withbot) : Set (ℝ × ℝ) := upper_set p.1 ×ˢ upper_set p.2
def corner_pair (x y : step_function_structure_entropy_decomposition_determinant L) (p : pair_withbot) : L := x.step_at p.1 ⊓ y.step_at p.2

theorem basic_set_is_measurable (p : pair_withbot) : MeasurableSet (product_upper_set p) := (upper_set_measurable _).prod (upper_set_measurable _)
theorem basic_set_inter_eq_meet (p q : pair_withbot) : product_upper_set (p ⊔ q) = product_upper_set p ∩ product_upper_set q := by
  rw [product_upper_set, product_upper_set, product_upper_set, prod_inter_prod, ← upper_set_max_eq_inter, ← upper_set_max_eq_inter]; rfl
theorem eval_on_basic_set (x y : step_function_structure_entropy_decomposition_determinant L) (p : pair_withbot) : (joint_step_measure x y).real (product_upper_set p) = val (corner_pair x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [product_upper_set, corner_pair, upper_set_bot_eq_univ, upper_set_coe_eq_icI, step_at_bot_eq_top, step_at_coe_eq_step, inf_top_eq,
    top_inf_eq, pair_measure_quadrant_formula, pair_measure_half_line, coupling_real_univ_prod_icI_eq_val_step]
  rw [univ_prod_univ, coupling_real_univ_eq_total, top_val]

theorem sup_inf_product_decomposition (x y : step_function_structure_entropy_decomposition_determinant L) (s t : Finset pair_withbot) :
    s.sup (corner_pair x y) ⊓ t.sup (corner_pair x y) = (s ×ˢ t).sup fun q => corner_pair x y (q.1 ⊔ q.2) :=
  antitone_sup_inf_product_identity x.step_at_antitone y.step_at_antitone s t

theorem val_union_basic_sets (x y : step_function_structure_entropy_decomposition_determinant L) {J : Type*} (s : Finset J) (p : J → pair_withbot) :
    val (s.sup fun j => corner_pair x y (p j)) = (joint_step_measure x y).real (⋃ j ∈ s, product_upper_set (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [valued_complete_lattice.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => corner_pair x y (p i)) ⊓ corner_pair x y (p j) = s.sup fun i => corner_pair x y (p i ⊔ p j) := by
      have := sup_inf_product_decomposition x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, product_upper_set (p i)) ∩ product_upper_set (p j) = ⋃ i ∈ s, product_upper_set (p i ⊔ p j) := by
      simp only [basic_set_inter_eq_meet, iUnion_inter]
    have h₁ := valued_lattice.val_add_lattice (s.sup fun i => corner_pair x y (p i)) (corner_pair x y (p j))
    have h₂ := measureReal_union_add_inter (μ := joint_step_measure x y) (s := ⋃ i ∈ s, product_upper_set (p i)) (basic_set_is_measurable (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← eval_on_basic_set] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def tree_structure_parametric_polynomial_construction_2 (x y : step_function_structure_entropy_decomposition_determinant L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset pair_withbot, U = s.sup (corner_pair x y) ∧ A = ⋃ p ∈ s, product_upper_set p

namespace tree_structure_parametric_polynomial_construction_2
variable {x y : step_function_structure_entropy_decomposition_determinant L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem app_bot : tree_structure_parametric_polynomial_construction_2 x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem basic_pair_single_basic (p : pair_withbot) : tree_structure_parametric_polynomial_construction_2 x y (corner_pair x y p) (product_upper_set p) := ⟨{p}, by simp, by simp⟩
theorem top : tree_structure_parametric_polynomial_construction_2 x y ⊤ univ := by simpa [corner_pair, product_upper_set] using basic_pair_single_basic (x := x) (y := y) (⊥, ⊥)
theorem sup_2 (h : tree_structure_parametric_polynomial_construction_2 x y U A) (h' : tree_structure_parametric_polynomial_construction_2 x y V B) : tree_structure_parametric_polynomial_construction_2 x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem combine_x (h : tree_structure_parametric_polynomial_construction_2 x y U A) (h' : tree_structure_parametric_polynomial_construction_2 x y V B) : tree_structure_parametric_polynomial_construction_2 x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [sup_inf_product_decomposition, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [basic_set_inter_eq_meet, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem maps_to_val_eq (h : tree_structure_parametric_polynomial_construction_2 x y U A) : val U = (joint_step_measure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact val_union_basic_sets x y s id
theorem basic_pair_measurable (h : tree_structure_parametric_polynomial_construction_2 x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => basic_set_is_measurable p
theorem mem_2 (h : tree_structure_parametric_polynomial_construction_2 x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : step_function_structure_entropy_decomposition_determinant L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.step_at a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end tree_structure_parametric_polynomial_construction_2

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
