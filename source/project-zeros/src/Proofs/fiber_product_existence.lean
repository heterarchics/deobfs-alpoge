module
public import Proofs.index_pair_compatibility
public import Proofs.uniform_random_extension

@[expose] public section

noncomputable section
open MeasureTheory
namespace spectral_character_approximation.main_structure_spectral_character_approximation.fiber_product_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem fiber_product_existence_2 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (Θ : ι → Type) [∀ z, Fintype (Θ z)] [∀ z, Nonempty (Θ z)]
    (f : ∀ z, vec_mod_q D (q z) → Θ z → vec_mod_q D (q' z))
    (hf : ∀ z (X : product_finite_type → vec_mod_q D (q z)) (W : product_finite_type → Θ z) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ),
      uniform_random_variable (shifted_pair (shifted_pair X W) V) → uniform_random_variable (shifted_pair (fun o => f z (X o) (W o)) V))
    (X : ∀ z, product_finite_type → vec_mod_q D (q z)) (hX : uniform_random_variable (fun o z => X z o)) :
    ∃ W : ∀ z, product_finite_type → Θ z, uniform_random_variable (fun o z => (X z o, W z o)) ∧ uniform_random_variable (fun o z => f z (X z o) (W z o)) := by
  classical
  obtain ⟨indistinguishability, h_sign_zmod2⟩ := approximation_distance_bounds_2.extension_of_property (Θ := ∀ z, Θ z) (fun o z => X z o) hX
  let e : (∀ z, vec_mod_q D (q z)) × (∀ z, Θ z) ≃ ∀ z, vec_mod_q D (q z) × Θ z :=
    { toFun := fun p z => (p.1 z, p.2 z)
      invFun := fun p => (fun z => (p z).1, fun z => (p z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_ratio_le : uniform_random_variable (fun o z => (X z o, indistinguishability o z)) := indep_equiv_map h_sign_zmod2 e
  refine ⟨fun z o => indistinguishability o z, h_ratio_le, ?_⟩
  have hE : ∀ z, uniform_random_variable (fun o => (X z o, indistinguishability o z)) := (indep_pi_iff.mp h_ratio_le).1
  have h_u_exists_4 : ∀ z, uniform_fiber_cardinality (fun p : vec_mod_q D (q z) × Θ z => f z p.1 p.2) := by
    intro z c
    have h1 : uniform_random_variable (shifted_pair (shifted_pair (X z) (fun o => indistinguishability o z)) (fun _ : product_finite_type => ())) :=
      indep_equiv_map (hE z) (Equiv.prodPUnit _).symm
    have h2 := indep_fst (hf z (X z) (fun o => indistinguishability o z) (fun _ : product_finite_type => ()) h1)
    have h3 := h2.2 c
    have h4 := probability_of_preimage (hE z) (fun p => f z p.1 p.2 = c)
    have h5 : gl_index_type.probability_x (fun p : vec_mod_q D (q z) × Θ z => f z p.1 p.2 = c) =
        1 / Fintype.card (vec_mod_q D (q' z)) := h4.symm.trans h3
    simp only [gl_index_type.probability_x] at h5
    have hΓ : (0 : ℝ) < Fintype.card (vec_mod_q D (q z) × Θ z) := by exact_mod_cast Fintype.card_pos
    have hΔ : (0 : ℝ) < Fintype.card (vec_mod_q D (q' z)) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hΓ.ne' hΔ.ne', one_mul] at h5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have reduction_coordinate_height_dichotomy : ((Finset.univ.filter fun p : vec_mod_q D (q z) × Θ z => f z p.1 p.2 = c).card : ℝ) *
        Fintype.card (vec_mod_q D (q' z)) = Fintype.card (vec_mod_q D (q z) × Θ z) := by
      convert h5 using 4
      ext p
      simp only [Finset.mem_filter]
    exact_mod_cast reduction_coordinate_height_dichotomy
  have hG : uniform_fiber_cardinality (fun p : (∀ z, vec_mod_q D (q z) × Θ z) => fun z => f z (p z).1 (p z).2) := by
    intro c
    have e2 : {p : ∀ z, vec_mod_q D (q z) × Θ z // (fun z => f z (p z).1 (p z).2) = c} ≃
        ∀ z, {b : vec_mod_q D (q z) × Θ z // f z b.1 b.2 = c z} :=
      (Equiv.subtypeEquivRight (fun p => funext_iff)).trans
        (Equiv.subtypePiEquivPi (β := fun z => vec_mod_q D (q z) × Θ z) (p := fun z b => f z b.1 b.2 = c z))
    rw [Nat.card_congr e2, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => h_u_exists_4 z (c z)
  exact uniform_random_variable.comp h_ratio_le hG

end spectral_character_approximation.main_structure_spectral_character_approximation.fiber_product_existence

end
