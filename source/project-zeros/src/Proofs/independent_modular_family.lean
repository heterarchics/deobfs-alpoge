module

public import Proofs.automorphism_energy
public import Proofs.field_sieve_construction
public import Proofs.galois_valuation_combining
public import Proofs.basis_unit_mod_prime_power
public import Proofs.twisted_galois_surjectivity
public import Proofs.outer_measure_properties
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_family_modular_construction (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) {q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] (h_pow_bound_8 : (P : ℕ) ^ n ≤ q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Δ : Type} [Fintype Δ]
    {Z : product_finite_type → Δ} (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.twisted_module_map 1 X) ∧
        Indep (fun o i => E i o) Z := by
  classical
  set m := (P : ℕ) ^ n with hm
  let e1 : vec_mod_q w.D q ≃ (Unit → vec_mod_q w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : uniform_random_variable fun o (_ : Unit) => X o := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hX e1
  have h_z_nonneg : Loc (fun _ : product_finite_type => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_indep_40 : Indep (fun o (_ : Unit) => X o) (fun _ : product_finite_type => ()) := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.indep_trivial hX1.1
  obtain ⟨F, shifted_polynomial_power, affine_theta_formula, -, hpr⟩ := multi_basis_approximation_mod_m (σ := Unit) (m := m) (fun _ => w.basis_poly_term 1)
    (q := fun _ => q) (X := fun _ => X) hX1 h_z_nonneg h_indep_40 (fun _ => h_pow_bound_8)
  let e2 : (Unit → vec_mod_q w.D m × (w.D → Fin (q / m))) ≃
      (Unit → vec_mod_q w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have zmod_two_2 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map affine_theta_formula e2
  have hF : uniform_random_variable fun o (u : Unit) => F u o :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E' := fun o (u : Unit) => shifted_polynomial_power u o) zmod_two_2
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.basis_poly_term 1) poly_ring) := w.bijectivity_of_composed_map hP n
  have h_e_eq_zero : uniform_random_variable fun o (i : Unit × (L ≃ₐ[ℚ] L)) => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F i.1 o) i.2 :=
    bijective_basis_map_preserves_surjectivity (w.basis_poly_term 1) poly_ring hb hF
  have hrd : ∀ a, w.sieve_map_definition P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP]; rfl
  have hg : ∀ (τ' : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.sieve_map_definition P n (τ' • a) = poly_ring τ' a := fun τ' a => by rw [hrd]; rfl
  let V : product_finite_type → Unit × (L ≃ₐ[ℚ] L) → ZMod m := fun o i => w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) (X o))
  have hV : measurable_wrt V X := fun ω ω' h => congrArg (fun x (i : Unit × (L ≃ₐ[ℚ] L)) => w.sieve_map_definition P n (i.2 • lift_vec_to_O (w.basis_poly_term 1) x)) h
  obtain ⟨E, trunc_error_bound, equidist_seq, h_coord_pair⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.exists_uniform_disagreeing hXZ hV h_e_eq_zero
  have key : ∀ o, lift_vec_to_O (w.basis_poly_term 1) (X o) =
      lift_vec_to_O (w.basis_poly_term 1) (F () o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power () o j : ℕ) : ℤ) • w.basis_poly_term 1 j →
      (fun i : Unit × (L ≃ₐ[ℚ] L) => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F i.1 o) i.2) = V o := by
    intro o ho
    funext i
    obtain ⟨u, τ'⟩ := i
    cases u
    show basis_evaluation_map (w.basis_poly_term 1) poly_ring (F () o) τ' = w.sieve_map_definition P n (τ' • lift_vec_to_O (w.basis_poly_term 1) (X o))
    rw [hg, ho, map_add, map_zsmul, ring_hom_map_basis_expansion]
    simp only [basis_evaluation_map, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  have h0 : probability_x (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F i.1 o) i.2) ≠ V o) ≤
      (Fintype.card w.D : ℝ) * (m : ℝ) / q :=
    calc probability_x (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F i.1 o) i.2) ≠ V o)
        ≤ probability_x (fun o => lift_vec_to_O (w.basis_poly_term 1) (X o) ≠
            lift_vec_to_O (w.basis_poly_term 1) (F () o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power () o j : ℕ) : ℤ) • w.basis_poly_term 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ _ := hpr ()
  refine ⟨fun i o => E o i, ⟨by convert trunc_error_bound, fun α τ' => ?_⟩, ?_⟩
  · cases α
    calc probability_x (fun o => E o ((), τ') ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 X o))
        ≤ probability_x (fun o => E o ≠ V o) := measureReal_mono (fun o ho h => ho (congrFun h ((), τ')))
      _ ≤ _ := h_coord_pair
      _ ≤ _ := h0
  · exact equidist_seq.mono (fun ω ω' h => congrArg Prod.fst h) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self Z)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
