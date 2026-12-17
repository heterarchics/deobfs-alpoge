module

public import Proofs.entropy_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

abbrev product_finite_type := coordinate_function_space pair_index_type_entropy_decomposition_determinant
abbrev equiv_relabeling_as_monodromy_matrix := exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant
def homogeneous_prime_annihilator : Measure product_finite_type :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (class_with_size_at_least_two.size m))).toMeasure
instance : IsProbabilityMeasure homogeneous_prime_annihilator := by unfold homogeneous_prime_annihilator; infer_instance
def probability_x (A : product_finite_type → Prop) : ℝ := homogeneous_prime_annihilator.real {ω | A ω}
open Classical in
def approx_probability (I : Finset pair_index_type_entropy_decomposition_determinant) (A : product_finite_type → Prop) : ℝ :=
  holomorphic_function.probability_x fun x : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant)) => A (embedding_difference_extension I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : product_finite_type → Γ) : Prop := ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)
abbrev computable_pair_computable_function_closure_5_2 (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : product_finite_type → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev loc_rename (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : product_finite_type → Γ := Z ∘ g.1.symm
def prime_homogeneity_conjecture (I : Finset pair_index_type_entropy_decomposition_determinant) : product_finite_type → ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) := fun ω n => ω n
def proper_analytic_action_data [Fintype Γ] (E : product_finite_type → Γ) : Prop := Loc E ∧ ∀ c, probability_x (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, probability_x (fun ω => Z ω = c ∧ Z' ω = z) = probability_x (fun ω => Z ω = c) * probability_x (fun ω => Z' ω = z)
def mutually_independent {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, product_finite_type → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, probability_x (fun ω => ∀ α, Z α ω = c α) = ∏ α, probability_x (fun ω => Z α ω = c α)
def conditionally_independent (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) (E : product_finite_type → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, probability_x (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * probability_x (fun ω => E ω = e) =
    probability_x (fun ω => Z ω = c ∧ E ω = e) * probability_x (fun ω => Z' ω = z ∧ E ω = e)
def vector_disagreement_negligible (Z Z' : product_finite_type → Γ) : Prop := ∀ c, probability_x (fun ω => Z ω = c) = probability_x (fun ω => Z' ω = c)
def measurable_wrt (Z' : product_finite_type → Δ) (Z : product_finite_type → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : product_finite_type → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (probability_x fun ω => Z ω = c)
def padic_max_norm_attainment [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def apply_perm_at_index (τ : ℕ → Equiv.Perm ℕ) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant := (n.1, τ n.1 n.2)
def perm_of_family_perms (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm product_finite_type where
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
def G_base_variable (B : partition_block) : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant := tree_node_tree_pullback_submodule.move B.g.1 (submodule_family_from_aux B.I)
def val_compatibility (B : partition_block) : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant := tree_node_tree_pullback_submodule.move B.g.1 (sqrt_2 B.I)
def Is {Γ : Type} (B : partition_block) (Z : product_finite_type → Γ) : Prop := Setoid.ker Z = B.G_base_variable
def kernel_refines_block_move {Γ : Type} (B : partition_block) (Z : product_finite_type → Γ) : Prop := B.G_base_variable ≤ Setoid.ker Z
def is_compatible_with {Γ : Type} (B : partition_block) (Z : product_finite_type → Γ) : Prop := Loc Z ∧ B.val_compatibility ≤ Setoid.ker Z
def move (g : equiv_relabeling_as_monodromy_matrix) (B : partition_block) : partition_block := ⟨g * B.g, B.I⟩
def identity_basis (I : Finset pair_index_type_entropy_decomposition_determinant) : partition_block := ⟨1, I⟩
def matrix_split_data (B B₁ B₂ : partition_block) : Prop :=
  ∃ (g : equiv_relabeling_as_monodromy_matrix) (I₁ I₂ : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I₁ I₂ ∧ B₁.G_base_variable = (partition_block.mk g I₁).G_base_variable ∧ B₁.val_compatibility = (partition_block.mk g I₁).val_compatibility ∧
    B₂.G_base_variable = (partition_block.mk g I₂).G_base_variable ∧ B₂.val_compatibility = (partition_block.mk g I₂).val_compatibility ∧
    B.G_base_variable = (partition_block.mk g (I₁ ∪ I₂)).G_base_variable ∧ B.val_compatibility = (partition_block.mk g (I₁ ∪ I₂)).val_compatibility
end partition_block

def valuation_subring_not_mem_iff (q l : ℕ) : pair_index_type_entropy_decomposition_determinant := (q - 2, l)
def coeff_in_W_of_sum_mem (q l : ℕ) : product_finite_type → ZMod q := fun ω => ((ω (valuation_subring_not_mem_iff q l) : ℕ) : ZMod q)

end entropy_decomposition_determinant.probabilistic_independence_bounds
