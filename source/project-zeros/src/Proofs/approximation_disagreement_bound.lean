module

public import Proofs.automorphism_energy
public import Proofs.crt_independence_lift
public import Proofs.independent_family_props
public import Proofs.outer_measure_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.approximation_disagreement
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_disagreement_bound_approximation_disagreement (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' N : ℕ} [NeZero q] [NeZero q']
    [NeZero (N * (q / N))] (h_log_le_transfer : N ≤ q) (X : product_finite_type → vec_mod_q w.D q') (set_mapped_x : κ → product_finite_type → vec_mod_q w.D q)
    (hU : uniform_random_variable (shifted_pair X fun o k => set_mapped_x k o)) :
    ∃ h_approx_bound_26 : κ → product_finite_type → vec_mod_q w.D (N * (q / N)), uniform_random_variable (shifted_pair X fun o k => h_approx_bound_26 k o) ∧
      probability_x (fun o => ∃ k j, ((h_approx_bound_26 k o j).val : ℕ) ≠ (set_mapped_x k o j).val) ≤
        Fintype.card κ * Fintype.card w.D * (N : ℝ) / q := by
  classical
  have valuation_bound_submodule_2 : N ≠ 0 := fun h => NeZero.ne (N * (q / N)) (by simp [h])
  have integral_valued_implies_bounded_denominator : N * (q / N) ≤ q := Nat.mul_div_le q N
  obtain ⟨Θ, hΘ, kernel_nonzero_2, f, hf⟩ := sieve_data_structure_spectral_character_approximation.universal_projection_map_downward (D := κ × w.D) integral_valued_implies_bounded_denominator
  let Y : product_finite_type → vec_mod_q (κ × w.D) q := fun o p => set_mapped_x p.1 o p.2
  let edge_valuation_dichotomy : product_finite_type → vec_mod_q w.D q' × vec_mod_q (κ × w.D) q := fun o => (X o, Y o)
  have h_z_nonneg : uniform_random_variable edge_valuation_dichotomy :=
    independent_family_measure.indep_equiv_map hU (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod q)).symm)
  obtain ⟨W, hW, h_surj_4⟩ := sieve_data_structure_spectral_character_approximation.exists_independent_witness (σ := Unit) (fun _ => edge_valuation_dichotomy) (fun _ => h_z_nonneg.1) Θ
  have hE : uniform_random_variable (fun o (_ : Unit) => edge_valuation_dichotomy o) :=
    independent_family_measure.indep_equiv_map h_z_nonneg (Equiv.funUnique Unit (vec_mod_q w.D q' × vec_mod_q (κ × w.D) q)).symm
  have h_bound_87 := entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_pair_uniform hE hW h_surj_4
  let e2 : (Unit → vec_mod_q w.D q' × vec_mod_q (κ × w.D) q) × Θ ≃ (vec_mod_q (κ × w.D) q × Θ) × vec_mod_q w.D q' :=
    { toFun := fun a => (((a.1 ()).2, a.2), (a.1 ()).1)
      invFun := fun b => (fun _ => (b.2, b.1.1), b.1.2)
      left_inv := fun a => Prod.ext (funext fun u => by cases u; rfl) rfl
      right_inv := fun b => rfl }
  have hYW : uniform_random_variable (shifted_pair (shifted_pair Y W) X) := independent_family_measure.indep_equiv_map h_bound_87 e2
  obtain ⟨hu, hpr⟩ := hf Y W X hYW
  refine ⟨fun k o j => f (Y o) (W o) (k, j), ?_, ?_⟩
  · exact independent_family_measure.indep_equiv_map hu ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod (N * (q / N))))))
  · have homogeneous_form_eval_diophantine_approximation_main_2 : (fun o => ∃ k j, ((f (Y o) (W o) (k, j)).val : ℕ) ≠ (set_mapped_x k o j).val) =
        (fun o => ∃ p : κ × w.D, (f (Y o) (W o) p).val ≠ (Y o p).val) := by
      funext o
      exact propext ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    refine hpr.trans ?_
    rw [Fintype.card_prod]
    have pos_power_term : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have infimum_related_value : (q : ℝ) - (N : ℝ) * ((q / N : ℕ) : ℝ) ≤ N := by
      have h1 : q % N + N * (q / N) = q := Nat.mod_add_div q N
      have h2 : q % N < N := Nat.mod_lt q (Nat.pos_of_ne_zero valuation_bound_submodule_2)
      have h3 : ((q % N : ℕ) : ℝ) + (N : ℝ) * ((q / N : ℕ) : ℝ) = q := by exact_mod_cast h1
      have h4 : ((q % N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2.le
      linarith
    push_cast
    refine div_le_div_of_nonneg_right ?_ pos_power_term.le
    exact mul_le_mul_of_nonneg_left infimum_related_value (by positivity)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.approximation_disagreement
