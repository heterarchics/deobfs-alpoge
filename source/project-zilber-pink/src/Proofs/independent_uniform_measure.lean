module

public import Proofs.lattice_weight_antitone

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

abbrev saturation_set := coordinate_function_space pair_index_type_entropy_decomposition_determinant
abbrev equiv_relabeling_as_monodromy_matrix := exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant
def e7_structure : Measure saturation_set :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (class_with_size_at_least_two.size m))).toMeasure
instance : IsProbabilityMeasure e7_structure := by unfold e7_structure; infer_instance
def probability_x (A : saturation_set → Prop) : ℝ := e7_structure.real {ω | A ω}
open Classical in
def approx_probability (I : Finset pair_index_type_entropy_decomposition_determinant) (A : saturation_set → Prop) : ℝ :=
  holomorphic_function.probability_x fun x : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant)) => A (extend_2 I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : saturation_set → Γ) : Prop := ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)
abbrev pair_height_add (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : saturation_set → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev loc_action (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : saturation_set → Γ := Z ∘ g.1.symm
def coordinate_projection_probabilistic_independence_bounds (I : Finset pair_index_type_entropy_decomposition_determinant) : saturation_set → ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) := fun ω n => ω n
def proper_analytic_action_data [Fintype Γ] (E : saturation_set → Γ) : Prop := Loc E ∧ ∀ c, probability_x (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, probability_x (fun ω => Z ω = c ∧ Z' ω = z) = probability_x (fun ω => Z ω = c) * probability_x (fun ω => Z' ω = z)
def mutually_independent {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, saturation_set → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, probability_x (fun ω => ∀ α, Z α ω = c α) = ∏ α, probability_x (fun ω => Z α ω = c α)
def conditionally_independent (Z : saturation_set → Γ) (Z' : saturation_set → Δ) (E : saturation_set → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, probability_x (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * probability_x (fun ω => E ω = e) =
    probability_x (fun ω => Z ω = c ∧ E ω = e) * probability_x (fun ω => Z' ω = z ∧ E ω = e)
def vector_disagreement_negligible (Z Z' : saturation_set → Γ) : Prop := ∀ c, probability_x (fun ω => Z ω = c) = probability_x (fun ω => Z' ω = c)
def measurable_wrt (Z' : saturation_set → Δ) (Z : saturation_set → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : saturation_set → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (probability_x fun ω => Z ω = c)
def uniform_fiber_cardinality [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def apply_perm_at_index (τ : ℕ → Equiv.Perm ℕ) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant := (n.1, τ n.1 n.2)
def perm_of_family_perms (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm saturation_set where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def related_by_perm_on_finset (g : equiv_relabeling_as_monodromy_matrix) (I I' : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = perm_of_family_perms τ ∧ (∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n) ∧ I.image (apply_perm_at_index τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → apply_perm_at_index τ n = n

structure partition_block where
  g : equiv_relabeling_as_monodromy_matrix
  I : Finset pair_index_type_entropy_decomposition_determinant
namespace partition_block
def projection_2 (B : partition_block) : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant := tree_node_tree_pullback_submodule.move B.g.1 (submodule_family_from_aux B.I)
def block_to_move_alt (B : partition_block) : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant := tree_node_tree_pullback_submodule.move B.g.1 (identity_lift_in_equivalence_class B.I)
def Is {Γ : Type} (B : partition_block) (Z : saturation_set → Γ) : Prop := Setoid.ker Z = B.projection_2
def kernel_refines_block_move {Γ : Type} (B : partition_block) (Z : saturation_set → Γ) : Prop := B.projection_2 ≤ Setoid.ker Z
def is_compatible_with {Γ : Type} (B : partition_block) (Z : saturation_set → Γ) : Prop := Loc Z ∧ B.block_to_move_alt ≤ Setoid.ker Z
def move (g : equiv_relabeling_as_monodromy_matrix) (B : partition_block) : partition_block := ⟨g * B.g, B.I⟩
def image_finset_under_embedding_dense_module_evaluation (I : Finset pair_index_type_entropy_decomposition_determinant) : partition_block := ⟨1, I⟩
def matrix_split_data (B B₁ B₂ : partition_block) : Prop :=
  ∃ (g : equiv_relabeling_as_monodromy_matrix) (I₁ I₂ : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I₁ I₂ ∧ B₁.projection_2 = (partition_block.mk g I₁).projection_2 ∧ B₁.block_to_move_alt = (partition_block.mk g I₁).block_to_move_alt ∧
    B₂.projection_2 = (partition_block.mk g I₂).projection_2 ∧ B₂.block_to_move_alt = (partition_block.mk g I₂).block_to_move_alt ∧
    B.projection_2 = (partition_block.mk g (I₁ ∪ I₂)).projection_2 ∧ B.block_to_move_alt = (partition_block.mk g (I₁ ∪ I₂)).block_to_move_alt
end partition_block

def trace_JAJA (q l : ℕ) : pair_index_type_entropy_decomposition_determinant := (q - 2, l)
def submodule_finite_support_basis (q l : ℕ) : saturation_set → ZMod q := fun ω => ((ω (trace_JAJA q l) : ℕ) : ZMod q)

end entropy_decomposition_determinant.probabilistic_independence_bounds
