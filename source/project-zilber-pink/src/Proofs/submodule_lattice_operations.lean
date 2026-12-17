module

public import Proofs.submodule_lattice_operations_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem matrix_selection_composition (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : multiplicative_action_instance W t x = fun k => x (f k) := by
  funext k
  rw [mulVec_apply_x, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), h₁, one_smul]

end act

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext_submodule_lattice_operations {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Sub.ext h

theorem sub_le_iff_mem {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem mem_top_submodule_lattice_operations_2 (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := by
  rw [Sub.submodule_top_carrier]; exact Submodule.mem_top

theorem mem_bot_iff_x {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := by
  rw [Sub.sub_bot_coe, Submodule.mem_bot]

theorem submodule_inf_membership {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem sub_sup_mem_iff {A B : M.Sub ι} {x : ι → M.W} :
    x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := by
  rw [Sub.submodule_sup_carrier, Submodule.mem_sup]

theorem map_le_comap_iff {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.preimage_2 t :=
  Sub.map_le_iff_le_comap_2

theorem map_smul_eq_map {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := by
  obtain ⟨u, rfl⟩ := hc
  ext y
  rw [Sub.mem_map_iff_exists, Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(u : R) • x, A.1.smul_mem _ hx, by rw [matrix_vec_mul_smul, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩
    rw [matrix_vec_mul_smul, map_smul, smul_smul, Units.mul_inv, one_smul]

theorem comap_smul_eq_comap {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.preimage_2 (c • t) = B.preimage_2 t := by
  obtain ⟨u, rfl⟩ := hc
  ext x
  rw [Sub.mem_preimage_iff_x, Sub.mem_preimage_iff_x, matrix_vec_mul_smul]
  refine ⟨fun h => ?_, fun h => B.1.smul_mem _ h⟩
  have := B.1.smul_mem ((u⁻¹ : Rˣ) : R) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

omit [Fintype ι] in
theorem sub_eq_of_isEmpty [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end matroid_structure_entropy_decomposition_determinant_4.Sub

end entropy_decomposition_determinant
