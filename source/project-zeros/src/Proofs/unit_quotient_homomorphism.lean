import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.congruence_norm_subgroups
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology.valuation_index_bounds

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma unit_mod_pow_maximal (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) (x : 𝓞 K)
    (hx : x ∉ p) : IsUnit (Ideal.Quotient.mk (p ^ k) x) := by
  have := hp
  obtain ⟨y, i, hi, h⟩ := Ideal.IsMaximal.exists_inv_pow p hx k
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (p ^ k) y) ?_
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : Ideal.Quotient.mk (p ^ k) i = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hi
  have h1 : Ideal.Quotient.mk (p ^ k) (y * x + i) = 1 := by rw [h, map_one]
  rw [map_add, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, add_zero, map_mul] at h1
  rw [mul_comm]
  exact h1

theorem exists_hom_ker_le_subgroup (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ∃ f : artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p 0 →* (𝓞 K ⧸ p ^ k)ˣ,
      f.ker ≤ (artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k).subgroupOf (artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p 0) := by
  have : p.IsPrime := hp.isPrime
  have hrep : ∀ u : artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p 0, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧
      ((u : Kˣ) : K) * (y : K) = (x : K) := fun u => by
    obtain ⟨x, y, hx, hy, he, -⟩ := (artin_l_frobenius.congruence_subgroups_units.unit_membership_in_congruence_subgroup p 0 (u : Kˣ)).1 u.2
    exact ⟨x, y, hx, hy, he⟩
  choose X Y hX hY hE using hrep
  set g : ∀ x : 𝓞 K, x ∉ p → (𝓞 K ⧸ p ^ k)ˣ := fun x hx => (unit_mod_pow_maximal p hp k x hx).unit
    with g_def
  have hg : ∀ x (hx : x ∉ p), ((g x hx : (𝓞 K ⧸ p ^ k)ˣ) : 𝓞 K ⧸ p ^ k) =
      Ideal.Quotient.mk (p ^ k) x := fun x hx => IsUnit.unit_spec _
  have g_mul_action : ∀ x y (hx : x ∉ p) (hy : y ∉ p) (hxy : x * y ∉ p),
      g (x * y) hxy = g x hx * g y hy := by
    intro x y hx hy hxy
    ext
    rw [Units.val_mul, hg x hx, hg y hy, hg _ hxy, map_mul]
  have key : ∀ (u : artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p 0) (x y : 𝓞 K) (hx : x ∉ p) (hy : y ∉ p),
      ((u : Kˣ) : K) * (y : K) = (x : K) → g (X u) (hX u) / g (Y u) (hY u) = g x hx / g y hy := by
    intro u x y hx hy he
    rw [div_eq_div_iff_mul_eq_mul]
    ext
    rw [Units.val_mul, Units.val_mul, hg _ (hX u), hg _ hy, hg _ hx, hg _ (hY u), ← map_mul,
      ← map_mul]
    congr 1
    apply RingOfIntegers.ext
    push_cast
    linear_combination (-(y : K)) * hE u + ((Y u : 𝓞 K) : K) * he
  refine ⟨MonoidHom.mk' (fun u => g (X u) (hX u) / g (Y u) (hY u)) ?_, ?_⟩
  · intro u v
    show g (X (u * v)) (hX (u * v)) / g (Y (u * v)) (hY (u * v)) =
      g (X u) (hX u) / g (Y u) (hY u) * (g (X v) (hX v) / g (Y v) (hY v))
    have hxm : X u * X v ∉ p := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim (hX u) (hX v)
    have integrality_result : Y u * Y v ∉ p := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim (hY u) (hY v)
    rw [key (u * v) (X u * X v) (Y u * Y v) hxm integrality_result, g_mul_action _ _ (hX u) (hX v) hxm,
      g_mul_action _ _ (hY u) (hY v) integrality_result, div_mul_div_comm]
    push_cast
    linear_combination ((X v : 𝓞 K) : K) * hE u + (((u : Kˣ) : K) * ((Y u : 𝓞 K) : K)) * hE v
  · intro u hu
    rw [MonoidHom.mem_ker] at hu
    change g (X u) (hX u) / g (Y u) (hY u) = 1 at hu
    rw [div_eq_one] at hu
    have hm : Ideal.Quotient.mk (p ^ k) (X u) = Ideal.Quotient.mk (p ^ k) (Y u) := by
      rw [← hg _ (hX u), ← hg _ (hY u), hu]
    rw [Subgroup.mem_subgroupOf, artin_l_frobenius.congruence_subgroups_units.unit_membership_in_congruence_subgroup]
    exact ⟨X u, Y u, hX u, hY u, hE u, Ideal.Quotient.eq.1 hm⟩

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology.valuation_index_bounds
