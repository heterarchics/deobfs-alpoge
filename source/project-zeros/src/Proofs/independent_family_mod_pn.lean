module

public import Proofs.approximation_map_existence_3
public import Proofs.inner_product_quadratic_bounds
public import Proofs.independence_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_mod_pn
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_independent_family_mod_pn (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {Ω v : ℕ} [NeZero Ω] [NeZero v] {X : product_finite_type → vec_mod_q w.D (Ω * v)} (hX : uniform_random_variable X) (hm : (P : ℕ) ^ n ≤ Ω) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Ω) E (fun _ => w.twisted_module_map 1 X) ∧
        Indep (fun o i => E i o) fun o => (omega_v_equiv_split w.D Ω v (X o)).2 := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hU, -, hUV⟩ := omega_v_split_independence hX
  have loc_instance_2 : Loc fun o => (omega_v_equiv_split w.D Ω v (X o)).2 := hUV.2.1
  obtain ⟨E', h_k_exists_2, h_evasion_condition⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds.existence_of_decomposing_map w hP n hm hU loc_instance_2 hUV
  let g : (w.D → Fin v) → (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := fun k i =>
    w.sieve_map_definition P n (i.2 • ∑ c, (((Ω * (k c).val : ℕ) : ℤ)) • w.basis_poly_term 1 c)
  obtain ⟨h_trans_3, h_unipotent⟩ := Indep.rel_update h_k_exists_2.1 h_evasion_condition fun k => Equiv.addRight (g k)
  refine ⟨fun i o => E' i o + g ((omega_v_equiv_split w.D Ω v (X o)).2) i, ⟨h_trans_3, fun α τ' => ?_⟩, h_unipotent⟩
  refine le_trans (entropy_monotone_in_event ?_) (h_k_exists_2.2 α τ')
  intro o kernel_nonzero_2 heq
  apply kernel_nonzero_2
  show E' (α, τ') o + g ((omega_v_equiv_split w.D Ω v (X o)).2) (α, τ') = w.sieve_map_definition P n (τ' • lift_vec_to_O (w.basis_poly_term 1) (X o))
  rw [heq, omega_v_split_basis_coord (w.basis_poly_term 1) (X o), smul_add, map_add]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_mod_pn
