import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def fixed_field_of_zpowers (σ : Gal(L/K)) : IntermediateField K L :=
  IntermediateField.fixedField (Subgroup.zpowers σ)

def gal_of_fixed_field (σ : Gal(L/K)) : Gal(L/fixed_field_of_zpowers σ) :=
  IntermediateField.fixingSubgroupEquiv (fixed_field_of_zpowers σ) ⟨σ, by
    rw [fixed_field_of_zpowers, IntermediateField.fixingSubgroup_fixedField]; exact Subgroup.mem_zpowers σ⟩

def restrict_height_one_spectrum (F : Type) [Field F] [NumberField F] [Algebra F L]
    (Q : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := Q.asIdeal.under (𝓞 F)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 F) Q.ne_bot

theorem gal_of_fixed_field_acts_as_sigma (σ : Gal(L/K)) (x : L) : gal_of_fixed_field σ x = σ x := by
  rfl

theorem card_gal_fixed_field_eq_order (σ : Gal(L/K)) : Nat.card Gal(L/fixed_field_of_zpowers σ) = orderOf σ := by
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (fixed_field_of_zpowers σ)).toEquiv]
  show Nat.card (IntermediateField.fixingSubgroup
    (IntermediateField.fixedField (Subgroup.zpowers σ))) = orderOf σ
  rw [IntermediateField.fixingSubgroup_fixedField, Nat.card_zpowers]

theorem finrank_fixed_field_eq_order (σ : Gal(L/K)) : Module.finrank (fixed_field_of_zpowers σ) L = orderOf σ := by
  rw [← IsGalois.card_aut_eq_finrank, card_gal_fixed_field_eq_order]

theorem gal_fixed_field_is_abelian (σ : Gal(L/K)) : ∀ a b : Gal(L/fixed_field_of_zpowers σ), a * b = b * a := by
  intro a b
  have hE : (fixed_field_of_zpowers σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  apply (IntermediateField.fixingSubgroupEquiv (fixed_field_of_zpowers σ)).symm.injective
  rw [map_mul, map_mul]
  have hx := hE.le ((IntermediateField.fixingSubgroupEquiv (fixed_field_of_zpowers σ)).symm a).2
  have hy := hE.le ((IntermediateField.fixingSubgroupEquiv (fixed_field_of_zpowers σ)).symm b).2
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hm, ← hn, zpow_mul_comm]

theorem tower_degree_formula (σ : Gal(L/K)) :
    Module.finrank ℚ L = Module.finrank ℚ (fixed_field_of_zpowers σ) * orderOf σ := by
  rw [← finrank_fixed_field_eq_order σ, Module.finrank_mul_finrank]

theorem conjugacy_class_size_equals_inverse_centralizer_card {G : Type} [Group G] [Finite G] (σ : G) :
    conjugacy_class_density σ = 1 / (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) := by
  have h_set_eq_singleton : {τ | IsConj σ τ} = MulAction.orbit (ConjAct G) σ := by
    ext τ
    rw [Set.mem_ofPred_eq, ConjAct.mem_orbit_conjAct, isConj_comm]
  have hidx := MulAction.index_stabilizer (ConjAct G) σ
  have hmul := (MulAction.stabilizer (ConjAct G) σ).index_mul_card
  have hcard : Nat.card (MulAction.stabilizer (ConjAct G) σ) =
      Nat.card (Subgroup.centralizer ({σ} : Set G)) :=
    Nat.card_congr (Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv (fun x => by
      rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, Subgroup.mem_centralizer_singleton_iff,
        mul_inv_eq_iff_eq_mul]
      rfl))
  have hG : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  have key : ((MulAction.orbit (ConjAct G) σ).ncard : ℝ) *
      (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) = (Nat.card G : ℝ) := by
    rw [← hidx, ← hcard, ← hG]
    exact_mod_cast hmul
  have hC : (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Nat.card_pos).ne'
  have h_min_spec : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  unfold conjugacy_class_density
  rw [h_set_eq_singleton, div_eq_div_iff h_min_spec hC, one_mul]
  exact key

theorem abelian_group_conjugacy_class_size {G : Type} [Group G] [Finite G] (hab : ∀ a b : G, a * b = b * a)
    (σ : G) : conjugacy_class_density σ = 1 / (Nat.card G : ℝ) := by
  have h_set_eq_singleton : {τ | IsConj σ τ} = {σ} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      rw [← hc, hab c σ, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  unfold conjugacy_class_density
  rw [h_set_eq_singleton, Set.ncard_singleton, Nat.cast_one]

theorem order_divides_centralizer_card {G : Type} [Group G] [Finite G] (σ : G) :
    orderOf σ ∣ Nat.card (Subgroup.centralizer ({σ} : Set G)) := by
  rw [← Nat.card_zpowers]
  apply Subgroup.card_dvd_of_le
  rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]

end

end artin_l_function_frobenius
end invariant_function_structure
