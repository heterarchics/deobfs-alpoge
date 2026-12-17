import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism

namespace matrix_quadratic_forms_2.height_approximation_main

namespace field_range_compositum

open NumberField Height

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

noncomputable abbrev field_range_embedding (i : L →+* ℂ) : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange

theorem mem_field_range_image (i : L →+* ℂ) (x : L) : i x ∈ field_range_embedding i := AlgHom.mem_fieldRange.2 ⟨x, rfl⟩

instance (i : L →+* ℂ) : FiniteDimensional ℚ (field_range_embedding i) :=
  Module.Finite.of_surjective
    ({ toFun := fun x => ⟨i x, mem_field_range_image i x⟩
       map_add' := fun x y => Subtype.ext (map_add i x y)
       map_smul' := fun c x => Subtype.ext (map_rat_smul i c x) } : L →ₗ[ℚ] field_range_embedding i)
    fun z => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨x, Subtype.ext hx⟩

noncomputable abbrev join_field_ranges (i : L →+* ℂ) (i' : L' →+* ℂ) : IntermediateField ℚ ℂ := field_range_embedding i ⊔ field_range_embedding i'

instance (i : L →+* ℂ) (i' : L' →+* ℂ) : NumberField (join_field_ranges i i') := {}

noncomputable def left (i : L →+* ℂ) (i' : L' →+* ℂ) : L →+* join_field_ranges i i' :=
  i.codRestrict (join_field_ranges i i') fun x => le_sup_left (a := field_range_embedding i) (b := field_range_embedding i') (mem_field_range_image i x)

noncomputable def right (i : L →+* ℂ) (i' : L' →+* ℂ) : L' →+* join_field_ranges i i' :=
  i'.codRestrict (join_field_ranges i i') fun x => le_sup_right (a := field_range_embedding i) (b := field_range_embedding i') (mem_field_range_image i' x)

theorem kernel_eq_image_pi_smul {ι : Type} (i : L →+* ℂ) (i' : L' →+* ℂ) {v : ι → ℂ} {y : ι → L} {y' : ι → L'}
    (h : residue_pair_def i y v) (h' : residue_pair_def i' y' v) :
    ∃ μ : join_field_ranges i i', μ ≠ 0 ∧ (fun j => right i i' (y' j)) = μ • fun j => left i i' (y j) := by
  obtain ⟨κ, hκ, rfl⟩ := h
  obtain ⟨κ', hκ', e⟩ := h'
  have key : ∀ j, κ * i (y j) = κ' * i' (y' j) := fun j => congrFun e j
  by_cases hy : ∀ j, y j = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    funext j
    have d : i' (y' j) = 0 := by
      have := key j
      rw [hy j, map_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ'
    rw [(map_eq_zero i').1 d, hy j, map_zero, map_zero]
  · simp only [not_forall] at hy
    obtain ⟨j₀, sieve_bound⟩ := hy
    have h₀ : i (y j₀) ≠ 0 := (map_ne_zero i).2 sieve_bound
    have h₀' : y' j₀ ≠ 0 := by
      intro d
      have := key j₀
      rw [d, map_zero, mul_zero] at this
      exact mul_ne_zero hκ h₀ this
    refine ⟨right i i' (y' j₀) / left i i' (y j₀), div_ne_zero ((map_ne_zero _).2 h₀') ((map_ne_zero _).2 sieve_bound),
      funext fun j => Subtype.ext ?_⟩
    show i' (y' j) = i' (y' j₀) / i (y j₀) * i (y j)
    rw [div_mul_eq_mul_div, eq_div_iff h₀]
    refine mul_left_cancel₀ hκ' ?_
    linear_combination (-(i (y j₀))) * key j + i (y j) * key j₀

end field_range_compositum

theorem main_theorem_25 : field_range_compositum := by
  intro ι L L' _ _ _ _ _ i i' v y y' h h'
  obtain ⟨μ, hμ, e⟩ := field_range_compositum.kernel_eq_image_pi_smul i i' h h'
  rw [← number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant (field_range_compositum.left i i') y, ← number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant (field_range_compositum.right i i') y', e,
    Height.logHeight_smul_eq_logHeight _ hμ]

end matrix_quadratic_forms_2.height_approximation_main
