module
public import Proofs.graded_element_construction
public import Proofs.measure_lift_carry_bounds
public import Proofs.uniform_random_variable_equiv
public import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)

def field_theta_lift (θ : hp_decomp) : uniform_ball w.D (algebraic_closure_Q_in_C (.inr signed_divisors.j)) :=
  open Classical in if h : ∃ o, signed_divisors.T₁ o = θ then signed_divisors.U (.inr signed_divisors.j) h.choose else 0

theorem field_theta_lift_spec (o : saturation_set) : field_theta_lift signed_divisors (signed_divisors.T₁ o) = signed_divisors.U (.inr signed_divisors.j) o := by
  have h : ∃ o', signed_divisors.T₁ o' = signed_divisors.T₁ o := ⟨o, rfl⟩
  unfold field_theta_lift
  rw [dif_pos h]
  exact signed_divisors.measurable_on_inr signed_divisors.j _ _ h.choose_spec

def field_valuation_correction (v : ℤ) (θ : witt_vector_root_data × hp_decomp) : uniform_ball w.D N :=
  basis_repr_to_zmod (w.ext_galois_basis 1) N ((v : 𝓞 L) * inv_apply_2 (w.ext_galois_basis 1) (field_theta_lift signed_divisors θ.2))

theorem field_X_decomposition (v : ℤ) : def_height_bounds_and_constructions_4 signed_divisors v = fun o => signed_divisors.X o + field_valuation_correction signed_divisors v (signed_divisors.T₀ o, signed_divisors.T₁ o) := by
  funext o
  simp only [def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, add_basis_repr_to_zmod, field_valuation_correction, main_construction_data_additive_combinatorics_sieve.twisted_module_map, field_theta_lift_spec]

theorem polynomial_y_is_valid (v : ℤ) : proper_analytic_action_data (def_height_bounds_and_constructions_4 signed_divisors v) := by
  have h : proper_analytic_action_data (pair_height_add signed_divisors.X fun o => (signed_divisors.T₀ o, signed_divisors.T₁ o)) := signed_divisors.equiv_extension_preserves_injectivity
  rw [field_X_decomposition]
  exact (h.add_shift (field_valuation_correction signed_divisors v)).prod_fst_x

theorem basis_scaled_element_weight_bound {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (boolean_component_weight : |v| ≤ (k : ℤ) + 2) (x : uniform_ball D q) :
    basis_repr_max_nat_abs b ((v : O) * inv_apply_2 b x) ≤ (k + 2) * q := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * inv_apply_2 b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, inv_apply_2, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact boolean_component_weight
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem evaluation_nonvanishing_bound (v : ℤ) {k : ℕ} (boolean_component_weight : |v| ≤ (k : ℤ) + 2) :
    probability_x (fun o => w.twisted_module_map 1 (def_height_bounds_and_constructions_4 signed_divisors v) o ≠ w.twisted_module_map 1 signed_divisors.X o + (v : 𝓞 L) * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℕ)) : ℝ) / N := by
  have h : proper_analytic_action_data (pair_height_add signed_divisors.X fun o => (signed_divisors.T₀ o, signed_divisors.T₁ o)) := signed_divisors.equiv_extension_preserves_injectivity
  have hi : Indep signed_divisors.X fun o => (v : 𝓞 L) * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o := by
    refine modular_update_probability.indep_of_measurable_left h.indep_2 fun o o' h_support_finite_7 => ?_
    have h1 : signed_divisors.T₁ o = signed_divisors.T₁ o' := congrArg Prod.snd h_support_finite_7
    have h2 := signed_divisors.measurable_on_inr signed_divisors.j o o' h1
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h2]
  exact lift_carry_failure_bound (w.ext_galois_basis 1) h.prod_fst_x hi fun o => basis_scaled_element_weight_bound (w.ext_galois_basis 1) v boolean_component_weight _

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
