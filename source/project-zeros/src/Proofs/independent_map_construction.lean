module

public import Proofs.automorphism_energy
public import Proofs.galois_valuation_combining
public import Proofs.basis_unit_mod_prime_power
public import Proofs.twisted_galois_surjectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_construction (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)]
    (log_height_division_bound : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (A : κ → product_finite_type → vec_mod_q w.D q) (hA : uniform_random_variable fun o k => A k o)
    (E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o i => E i o)
    (subalgebra_le_e : Indep (fun o i => E i o) fun o k => A k o) :
    uniform_random_variable (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E ((), i.2) o + w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (A i.1 o))) := by
  have hrd : ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.sieve_map_definition P n (τ • a) =
      ((w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) a := by
    intro τ a
    rw [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP]
    rfl
  rcases log_height_division_bound with log_height_division_bound | hcard
  ·
    let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ =>
      (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
    have hb : Function.Bijective (basis_evaluation_map (w.basis_poly_term 1) poly_ring) := w.bijectivity_of_composed_map hP n
    let c : ZMod q →+* ZMod ((P : ℕ) ^ n) := ZMod.castHom log_height_division_bound _
    let φ : (κ → vec_mod_q w.D q) →+ (κ → vec_mod_q w.D ((P : ℕ) ^ n)) :=
      { toFun := fun a k j => c (a k j)
        map_zero' := by
          funext k j
          simp
        map_add' := fun a b => by
          funext k j
          simp }
    have hφ : Function.Surjective φ := by
      intro y
      refine ⟨fun k j => (((y k j).val : ℕ) : ZMod q), funext fun k => funext fun j => ?_⟩
      show c _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hY : uniform_random_variable fun o => φ (fun k => A k o) := uniform_random_variable.comp hA (surjective_add_hom_is_measurable φ hφ)
    have hR : uniform_random_variable fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (A i.1 o)) := by
      have h := bijective_basis_map_preserves_surjectivity (w.basis_poly_term 1) poly_ring hb hY
      convert h using 1
      funext o i
      rw [hrd, ring_hom_map_basis_expansion]
      simp only [basis_evaluation_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = c (A i.1 o j) * _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hRA : measurable_wrt (fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (A i.1 o)))
        (fun o k => A k o) := by
      intro o o' h
      funext i
      have h1 := congrFun h i.1
      simp only at h1
      simp only [h1]
    have hRE := (Indep.mono subalgebra_le_e (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self _) hRA).symm
    have key := (Indep.rel_update hR hRE fun e =>
      Equiv.addLeft (fun i : κ × (L ≃ₐ[ℚ] L) => e ((), i.2))).1
    convert key using 1
    funext o i
    simp only [Equiv.coe_addLeft, Pi.add_apply]
  · rcases isEmpty_or_nonempty κ with hκ | kernel_nonzero_2
    ·
      refine ⟨⟨∅, by intro o o' _; exact funext fun i => isEmptyElim i.1⟩, fun c => ?_⟩
      have hc : Fintype.card (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c, fun f => funext fun i => isEmptyElim i.1⟩
      have cubic_diophantine_bound_for_helper_fn : ∀ o, (fun i : κ × (L ≃ₐ[ℚ] L) =>
          E ((), i.2) o + w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (A i.1 o))) = c :=
        fun o => funext fun i => isEmptyElim i.1
      simp only [probability_x, cubic_diophantine_bound_for_helper_fn, Set.setOf_true, probReal_univ, hc]
      norm_num
    ·
      obtain ⟨drop_first_var_aeval⟩ := kernel_nonzero_2
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
      let g : (κ → vec_mod_q w.D q) → Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) :=
        fun a i => w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (a drop_first_var_aeval))
      have key := (Indep.rel_update hE subalgebra_le_e fun a => Equiv.addRight (g a)).1
      let e1 : Unit ≃ κ :=
        { toFun := fun _ => drop_first_var_aeval
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun k => Subsingleton.elim _ _ }
      let Φ : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
        Equiv.arrowCongr (Equiv.prodCongr e1 (Equiv.refl _)) (Equiv.refl _)
      have graded_eigenvector_fixed := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map key Φ
      convert graded_eigenvector_fixed using 1
      funext o i
      obtain ⟨k, τ⟩ := i
      obtain rfl := Subsingleton.elim k drop_first_var_aeval
      rfl

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
