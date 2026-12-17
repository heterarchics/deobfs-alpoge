module

public import Proofs.induced_char_irreducible_rep
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace spectral_character_approximation.joint_eigenspace_semisimple_decomposition

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)

theorem representation_semisimplicity (g : H) : Module.End.IsSemisimple (τ g) := by
  have hn : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow,
    pow_orderOf_eq_one, map_one, sub_self]

variable (A : Subgroup H)

noncomputable def joint_eigenspace (χ : A → ℂ) : Submodule ℂ W :=
  ⨅ a : A, Module.End.eigenspace (τ a) (χ a)

theorem joint_eigenspace_characterization {χ : A → ℂ} {v : W} : v ∈ joint_eigenspace τ A χ ↔ ∀ a : A, τ a v = χ a • v := by
  simp [joint_eigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem joint_eigenspace_as_generalized (χ : A → ℂ) :
    joint_eigenspace τ A χ = ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) :=
  iInf_congr fun a =>
    ((representation_semisimplicity τ a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).symm

variable {A}

theorem commute_tau_of_commuting_set (h_chart_def : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a b : A) :
    Commute (τ a) (τ b) := by
  show τ a * τ b = τ b * τ a
  rw [← map_mul, ← map_mul, h_chart_def _ a.2 _ b.2]

theorem iSupIndep_of_commuting_set (h_chart_def : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : iSupIndep (joint_eigenspace τ A) := by
  rw [show joint_eigenspace τ A = fun χ => ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) from
    funext (joint_eigenspace_as_generalized τ A)]
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => τ a)
    fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_tau_of_commuting_set τ h_chart_def b a) φ

theorem iSup_eq_top_of_commuting_set (h_chart_def : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ⨆ χ, joint_eigenspace τ A χ = ⊤ := by
  simp_rw [joint_eigenspace_as_generalized]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a : A => τ a) (fun a b _ => commute_tau_of_commuting_set τ h_chart_def a b)
    fun a => Module.End.iSup_maxGenEigenspace_eq_top _

variable (hA : A.Normal)

def twisted_character_action_joint_eigenspace_semisimple_decomposition (g : H) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩

theorem twisted_character_action_one (χ : A → ℂ) : twisted_character_action_joint_eigenspace_semisimple_decomposition hA 1 χ = χ :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (1 : H)⁻¹ * (a : H) * 1 = a
    group))

theorem twisted_character_action_mul (g h : H) (χ : A → ℂ) :
    twisted_character_action_joint_eigenspace_semisimple_decomposition hA (g * h) χ = twisted_character_action_joint_eigenspace_semisimple_decomposition hA g (twisted_character_action_joint_eigenspace_semisimple_decomposition hA h χ) :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (g * h)⁻¹ * (a : H) * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h
    group))

theorem tau_maps_eigenspace_to_twisted (g : H) (χ : A → ℂ) :
    ∀ v ∈ joint_eigenspace τ A χ, τ g v ∈ joint_eigenspace τ A (twisted_character_action_joint_eigenspace_semisimple_decomposition hA g χ) := by
  intro v boolean_component_weight
  rw [joint_eigenspace_characterization] at boolean_component_weight ⊢
  intro a
  have h1 : τ (g⁻¹ * a * g) v = χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩ • v :=
    boolean_component_weight ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩
  have h2 : τ a (τ g v) = τ g (τ (g⁻¹ * a * g) v) := by
    show (τ a * τ g) v = (τ g * τ (g⁻¹ * a * g)) v
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (a : H) * g) = a * g by group]
  exact h2.trans ((congrArg (τ g) h1).trans (map_smul (τ g) _ v))

theorem twisted_eigenspace_nontrivial (g : H) {χ : A → ℂ} (hχ : joint_eigenspace τ A χ ≠ ⊥) :
    joint_eigenspace τ A (twisted_character_action_joint_eigenspace_semisimple_decomposition hA g χ) ≠ ⊥ := by
  obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine (Submodule.ne_bot_iff _).mpr ⟨τ g v, tau_maps_eigenspace_to_twisted τ hA g χ v boolean_component_weight, fun h => cons_le_sum_pairs ?_⟩
  have : τ g⁻¹ (τ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]

noncomputable def mulAction_on_nonzero_eigenspace_chars : MulAction H {χ : A → ℂ // joint_eigenspace τ A χ ≠ ⊥} where
  smul g χ := ⟨twisted_character_action_joint_eigenspace_semisimple_decomposition hA g χ.1, twisted_eigenspace_nontrivial τ hA g χ.2⟩
  one_smul χ := Subtype.ext (twisted_character_action_one hA χ.1)
  mul_smul g h χ := Subtype.ext (twisted_character_action_mul hA g h χ.1)

end spectral_character_approximation.joint_eigenspace_semisimple_decomposition
