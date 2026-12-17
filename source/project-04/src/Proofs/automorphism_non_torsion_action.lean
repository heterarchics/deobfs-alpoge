import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

open Equiv Filter

private def degree_preserving_automorphism_subgroup (d : ℕ) : Subgroup (MulAut (complex_structure_derivation_valuation_complex d)) where
  carrier := {φ | φ (involution_of_finset Finset.univ) = involution_of_finset Finset.univ ∧ ∀ g, involution_weight (φ g) = involution_weight g}
  mul_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by simp [MulAut.mul_apply, h₁, h₃], fun g => by simp [MulAut.mul_apply, h₂, h₄]⟩
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro φ ⟨h₁, h₂⟩
    refine ⟨?_, fun g => ?_⟩
    · conv_lhs => rw [← h₁]
      exact MulAut.inv_apply_self _ φ _
    · rw [← h₂ (φ⁻¹ g), MulAut.apply_inv_self]

private def non_torsion_elements (d : ℕ) : Type :=
  {g : complex_structure_derivation_valuation_complex d // g ∉ Subgroup.zpowers (involution_of_finset (d := d) Finset.univ)}

private lemma automorphism_preserves_non_torsion {d : ℕ} {φ : MulAut (complex_structure_derivation_valuation_complex d)} (hφ : φ ∈ degree_preserving_automorphism_subgroup d)
    {g : complex_structure_derivation_valuation_complex d} (hg : g ∉ Subgroup.zpowers (involution_of_finset (d := d) Finset.univ)) :
    φ g ∉ Subgroup.zpowers (involution_of_finset (d := d) Finset.univ) := by
  rintro ⟨k, hk⟩
  apply hg
  refine ⟨k, ?_⟩
  have h₁ : φ⁻¹ (involution_of_finset Finset.univ) = involution_of_finset Finset.univ :=
    ((degree_preserving_automorphism_subgroup d).inv_mem hφ).1
  simp only at hk ⊢
  rw [← MulAut.inv_apply_self _ φ g, ← hk, map_zpow, h₁]

@[instance_reducible] private def mul_action_on_non_torsion (d : ℕ) : MulAction (degree_preserving_automorphism_subgroup d) (non_torsion_elements d) where
  smul φ t := ⟨φ.1 t.1, automorphism_preserves_non_torsion φ.2 t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] mul_action_on_non_torsion

private lemma smul_coeq {d : ℕ} (φ : degree_preserving_automorphism_subgroup d) (t : non_torsion_elements d) : (φ • t).1 = φ.1 t.1 :=
  rfl

private lemma conjugate_outside_cyclic_subgroup {d : ℕ} {g : complex_structure_derivation_valuation_complex d} (k : ℤ)
    (hg : g ∉ Subgroup.zpowers (involution_of_finset (d := d) Finset.univ)) :
    (involution_of_finset Finset.univ) ^ k * g * (involution_of_finset Finset.univ) ^ (-k) ∉
      Subgroup.zpowers (involution_of_finset (d := d) Finset.univ) := by
  intro h
  apply hg
  have hδ : ∀ m : ℤ, (involution_of_finset (d := d) Finset.univ) ^ m ∈ Subgroup.zpowers (involution_of_finset Finset.univ) :=
    fun m => Subgroup.zpow_mem_zpowers _ m
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hδ (-k)) h) (hδ k)
  simpa [mul_assoc, ← zpow_add] using this

private def conjugation_permutation (d : ℕ) : Perm (non_torsion_elements d) where
  toFun t := ⟨(involution_of_finset Finset.univ)⁻¹ * t.1 * involution_of_finset Finset.univ, by
    simpa using conjugate_outside_cyclic_subgroup (-1) t.2⟩
  invFun t := ⟨involution_of_finset Finset.univ * t.1 * (involution_of_finset Finset.univ)⁻¹, by
    simpa using conjugate_outside_cyclic_subgroup 1 t.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])

private def mod8_offset_vector (d : ℕ) (orbit_separation : subset_generator_properties) : non_torsion_elements (d + 2) :=
  ⟨involution_of_finset {0}, (orbit_separation (d + 2) {0}).1 (Finset.singleton_nonempty 0) (by
    intro h
    have : (1 : Fin (d + 2)) ∈ ({0} : Finset (Fin (d + 2))) := h ▸ Finset.mem_univ _
    simp at this)⟩

private noncomputable def lift_to_non_torsion (d : ℕ) (orbit_separation : subset_generator_properties) (g : complex_structure_derivation_valuation_complex (d + 2)) : non_torsion_elements (d + 2) :=
  if h : g ∈ Subgroup.zpowers (involution_of_finset (d := d + 2) Finset.univ) then mod8_offset_vector d orbit_separation else ⟨g, h⟩

private lemma lift_identity_on_non_torsion {d : ℕ} {orbit_separation : subset_generator_properties} {g : complex_structure_derivation_valuation_complex (d + 2)}
    (hg : g ∉ Subgroup.zpowers (involution_of_finset (d := d + 2) Finset.univ)) : (lift_to_non_torsion d orbit_separation g).1 = g := by
  simp [lift_to_non_torsion, hg]

private lemma permutation_preserves_proper_subset {d : ℕ} {P : Finset (Fin d)} (hP : P ≠ Finset.univ) (π : Perm (Fin d)) :
    P.map π.toEmbedding ≠ Finset.univ := by
  intro h
  apply hP
  rw [← Finset.card_eq_iff_eq_univ] at h ⊢
  simpa using h

private lemma complement_map_perm {d : ℕ} (P : Finset (Fin d)) (π : Perm (Fin d)) :
    (P.map π.toEmbedding)ᶜ = Pᶜ.map π.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem opaque_order_prop_9 : order_prop_9 := by
  intro hW hC orbit_separation hL hR d
  obtain ⟨c, hc, hcz, h_dim_bound_5⟩ := hW (complex_structure_derivation_valuation_complex (d + 2)) involution_weight (involution_of_finset Finset.univ) (hC d)
  obtain ⟨lift, hmul, linear_indep_scaling, h_lift_bound_2⟩ := hL (d + 2)
  obtain ⟨N, hN, hsep⟩ := hR (d + 2)
  have hfix : ∀ π : Perm (Fin (d + 2)), lift π ∈ degree_preserving_automorphism_subgroup (d + 2) := fun π =>
    ⟨by simpa [Finset.map_univ_equiv] using h_lift_bound_2 π Finset.univ (by simp), linear_indep_scaling π⟩
  have hnp : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      involution_of_finset P ∉ Subgroup.zpowers (involution_of_finset (d := d + 2) Finset.univ) := fun P h₁ h₂ =>
    (orbit_separation (d + 2) P).1 h₁ h₂
  have h_proper_subset_prop : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      (involution_of_finset Pᶜ)⁻¹ * involution_of_finset Finset.univ ∉ Subgroup.zpowers (involution_of_finset (d := d + 2) Finset.univ) := by
    intro P h₁ h₂ h
    refine hnp Pᶜ ((Finset.compl_ne_univ_iff_nonempty Pᶜ).1 (by rwa [compl_compl])) (Finset.compl_ne_univ_iff_nonempty _ |>.2 h₁) ?_
    have := Subgroup.mul_mem _ (Subgroup.mem_zpowers (involution_of_finset (d := d + 2) Finset.univ))
      (Subgroup.inv_mem _ h)
    simpa using this
  refine ⟨{
    G := degree_preserving_automorphism_subgroup (d + 2)
    N := fun j => (N j).comap (degree_preserving_automorphism_subgroup (d + 2)).subtype
    residual := ⟨fun j => ⟨(hN j).1.comap _, by have := (hN j).2; infer_instance⟩,
      fun g hg => (hsep g.1 fun h => hg (Subtype.ext h)).mono fun j hj h => hj h⟩
    T := non_torsion_elements (d + 2)
    c := c
    w_bounded_cocycle := hc
    int_matrix_to_rat_smul := fun g s t => h_dim_bound_5 g.1 g.2.1 g.2.2 s t _ _ rfl rfl
    z := conjugation_permutation (d + 2)
    ev_smul_eq_mul_derivations_and_valuations := fun g t => Subtype.ext (by
      change _ * _ * _ = g.1 (_ * _ * _)
      simp [map_mul, map_inv, g.2.1, smul_coeq])
    cocycle_add_one := fun s t => hcz s t _ rfl
    lift := fun π => ⟨lift π, hfix π⟩
    lift_mul := fun π π' h => Subtype.ext (hmul π π' h)
    low := fun P => lift_to_non_torsion d orbit_separation (involution_of_finset P)
    high := fun P => lift_to_non_torsion d orbit_separation ((involution_of_finset Pᶜ)⁻¹ * involution_of_finset Finset.univ)
    cohomological_vanishing := fun P h₁ h₂ => ⟨fun π hπ => Subtype.ext ?_, fun π hπ => Subtype.ext ?_,
      fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ }⟩
  · have hm := hnp _ (h₁.map) (permutation_preserves_proper_subset h₂ π)
    change lift π (lift_to_non_torsion d orbit_separation (involution_of_finset P)).1 = _
    rw [lift_identity_on_non_torsion (hnp P h₁ h₂), lift_identity_on_non_torsion hm, h_lift_bound_2 π P hπ]
  · have hm := h_proper_subset_prop _ (h₁.map) (permutation_preserves_proper_subset h₂ π)
    change lift π (lift_to_non_torsion d orbit_separation _).1 = _
    rw [lift_identity_on_non_torsion (h_proper_subset_prop P h₁ h₂), lift_identity_on_non_torsion hm, map_mul, map_inv, (hfix π).1,
      complement_map_perm, h_lift_bound_2 π Pᶜ (fun p hp q hq hlt => by
        simp only [Finset.mem_compl, not_not] at hp hq
        exact hπ q hq p hp hlt)]
  · have hs := (orbit_separation (d + 2) Pᶜ).2 (fun p hp q hq => by
      simp only [Finset.mem_compl, not_not] at hp hq
      exact h q hq p hp)
    rw [lift_identity_on_non_torsion (h_proper_subset_prop P h₁ h₂), lift_identity_on_non_torsion (hnp P h₁ h₂), hs, compl_compl]
    group
  · have hs := (orbit_separation (d + 2) P).2 h
    change _ = (involution_of_finset Finset.univ)⁻¹ * (lift_to_non_torsion d orbit_separation (involution_of_finset P)).1 * involution_of_finset Finset.univ
    rw [lift_identity_on_non_torsion (h_proper_subset_prop P h₁ h₂), lift_identity_on_non_torsion (hnp P h₁ h₂), hs]
    group

end bounded_height_framework.height_bound_conjectures_2.Order
