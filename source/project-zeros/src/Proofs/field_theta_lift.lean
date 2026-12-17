module
public import Proofs.graded_element_construction
public import Proofs.measure_lift_carry_bounds
public import Proofs.uniform_random_var_equiv
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)

def field_theta_lift (θ : hp_decomp) : vec_mod_q w.D (reindexed_Q (.inr theta_automorphic_forms.j)) :=
  open Classical in if h : ∃ o, theta_automorphic_forms.T₁ o = θ then theta_automorphic_forms.U (.inr theta_automorphic_forms.j) h.choose else 0

theorem field_theta_lift_spec (o : product_finite_type) : field_theta_lift theta_automorphic_forms (theta_automorphic_forms.T₁ o) = theta_automorphic_forms.U (.inr theta_automorphic_forms.j) o := by
  have h : ∃ o', theta_automorphic_forms.T₁ o' = theta_automorphic_forms.T₁ o := ⟨o, rfl⟩
  unfold field_theta_lift
  rw [dif_pos h]
  exact theta_automorphic_forms.measurable_on_inr theta_automorphic_forms.j _ _ h.choose_spec

def field_valuation_correction (v : ℤ) (θ : witt_vector_root_data × hp_decomp) : vec_mod_q w.D N :=
  basis_repr_to_zmod (w.basis_poly_term 1) N ((v : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (field_theta_lift theta_automorphic_forms θ.2))

theorem field_X_decomposition (v : ℤ) : def_height_bounds_and_constructions_4 theta_automorphic_forms v = fun o => theta_automorphic_forms.X o + field_valuation_correction theta_automorphic_forms v (theta_automorphic_forms.T₀ o, theta_automorphic_forms.T₁ o) := by
  funext o
  simp only [def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, add_basis_repr_to_zmod, field_valuation_correction, main_construction_data_additive_combinatorics_sieve.twisted_module_map, field_theta_lift_spec]

theorem polynomial_y_is_valid (v : ℤ) : uniform_random_variable (def_height_bounds_and_constructions_4 theta_automorphic_forms v) := by
  have h : uniform_random_variable (shifted_pair theta_automorphic_forms.X fun o => (theta_automorphic_forms.T₀ o, theta_automorphic_forms.T₁ o)) := theta_automorphic_forms.unit_interval_measure
  rw [field_X_decomposition]
  exact (h.add_shift (field_valuation_correction theta_automorphic_forms v)).fst_2

theorem basis_scaled_element_weight_bound {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (boolean_component_weight : |v| ≤ (k : ℤ) + 2) (x : vec_mod_q D q) :
    basis_repr_max_nat_abs b ((v : O) * lift_vec_to_O b x) ≤ (k + 2) * q := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * lift_vec_to_O b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, lift_vec_to_O, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact boolean_component_weight
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem evaluation_nonvanishing_bound (v : ℤ) {k : ℕ} (boolean_component_weight : |v| ≤ (k : ℤ) + 2) :
    probability_x (fun o => w.twisted_module_map 1 (def_height_bounds_and_constructions_4 theta_automorphic_forms v) o ≠ w.twisted_module_map 1 theta_automorphic_forms.X o + (v : 𝓞 L) * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * reindexed_Q (.inr theta_automorphic_forms.j) : ℕ)) : ℝ) / N := by
  have h : uniform_random_variable (shifted_pair theta_automorphic_forms.X fun o => (theta_automorphic_forms.T₀ o, theta_automorphic_forms.T₁ o)) := theta_automorphic_forms.unit_interval_measure
  have hi : Indep theta_automorphic_forms.X fun o => (v : 𝓞 L) * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o := by
    refine modular_update_probability.indep_of_measurable_left h.indep_2 fun o o' h_support_finite_8 => ?_
    have h1 : theta_automorphic_forms.T₁ o = theta_automorphic_forms.T₁ o' := congrArg Prod.snd h_support_finite_8
    have h2 := theta_automorphic_forms.measurable_on_inr theta_automorphic_forms.j o o' h1
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h2]
  exact lift_carry_failure_bound (w.basis_poly_term 1) h.fst_2 hi fun o => basis_scaled_element_weight_bound (w.basis_poly_term 1) v boolean_component_weight _

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
