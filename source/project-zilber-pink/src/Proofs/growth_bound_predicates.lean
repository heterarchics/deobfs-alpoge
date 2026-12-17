import Proofs.bounded_existence_chains
import Proofs.sc_iterate_growth

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.H.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data Matrix fast_growing_bounds_algebraic.K
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out)
variable {s : Sc} {i j n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}
def root_system_parameters (s : Sc) (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c, sc_reaches_class s c j ∧ P c
def valuation_bound_from_resultant_hom (D : data_bundle_almost_complex_lattice_automorphic) := gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : algebraic_structure_statement => h D
def predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_3 (D : data_bundle_almost_complex_lattice_automorphic) := gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : linear_independent_divisibility => h D
def predicate_via_H_on_resultant_eval_hom (D : data_bundle_almost_complex_lattice_automorphic) := gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : H.lie_ideal_nerette_bound => h D
def predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_4 (D : data_bundle_almost_complex_lattice_automorphic) := gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : smooth_function_bound_prop => h D
def predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_5 (D : data_bundle_almost_complex_lattice_automorphic) := gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : vanishing_propagation_prop => h D
def opaque_predicate_via_fin_product (n : ℕ) := gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_linear_independence_and_determinant => h (Fin n × Fin n)
theorem sum_of_coefficients (s : Sc) (K : ℝ) (a k : ℕ) [h : sc_reaches_class s (a + k) i] (e : K ≤ a := by push_cast; rfl) :
    root_system_parameters s i fun c => ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := ⟨_, h, poly_eval_comp e k⟩
structure Z (s : Sc) (D : data_bundle_almost_complex_lattice_automorphic) : Prop extends h_structure D s.R where
  proj_second_component : shift_le_out s.R (transpose_relation D.L ℝ) ∧ shift_le_out s.R (transpose_relation D.L ℝ)⁻¹
  derivation_vanishes_on_k0 : shift_le_out s.R (transpose_relation D.L ℂ) ∧ shift_le_out s.R (transpose_relation D.L ℂ)⁻¹
  w : shift_le_out s.R (int_to_real_matrix ((transpose_relation D.L ℤ).det • (transpose_relation D.L ℤ).adjugate))
  dt : sc_reaches_class s (transpose_relation D.L ℤ).det.natAbs 0
theorem Z.q_nonneg (z : Z s D) : sc_reaches_class s D.n 0 := ⟨z.sz.1⟩
theorem sum_bounded_by_next_growth {a b c : ℕ} (p : a ≤ s.tower_10_pow_100 j) (q : b ≤ s.tower_10_pow_100 j) (r : c ≤ s.tower_10_pow_100 j) : a + (b + c) ≤ s.tower_10_pow_100 (j + 1) :=
  le_trans (by omega) (count_in_set s (3 * s.tower_10_pow_100 j) _)
section
variable {X K : Type} [NormedField K] {w : X → ℝ → Prop} {m : X → ℝ} {M M' : X → sq_matrix n K}
variable (s w m) in
def bounded_at_stage (j : ℕ) (M : X → sq_matrix n K) : Prop := growth_bound_def w m (s.tower_10_pow_100 j) M
theorem bounded_at_stage.up (h : bounded_at_stage s w m i M) (j : ℕ) (l : i ≤ j := by omega) : bounded_at_stage s w m j M := growth_bound_def.up h (s.up l)
theorem bounded_at_stage.b_matrix_equality_from_gamma [sc_reaches_class s n 0] (h : bounded_at_stage s w 1 i M) (k : bounded_at_stage s w m j M') : bounded_at_stage s w m (max i j + 1) fun x => M x * M' x :=
  (growth_bound_def.b_matrix_equality_from_gamma h k).up (sum_bounded_by_next_growth (count_in_set s n _) s.up s.up)
theorem bounded_at_stage.r [sc_reaches_class s n 0] (h : bounded_at_stage s w m i M) (k : bounded_at_stage s w 1 j M') : bounded_at_stage s w m (max i j + 1) fun x => M x * M' x :=
  (growth_bound_def.r h k).up (sum_bounded_by_next_growth (count_in_set s n _) s.up s.up)
theorem bounded_at_stage.add (h : bounded_at_stage s w m i M) (k : bounded_at_stage s w m j M') : bounded_at_stage s w m (max i j + 1) fun x => M x + M' x :=
  (growth_bound_def.add h k).up (sum_bounded_by_next_growth (count_in_set s 2 _) s.up s.up)
theorem bounded_at_stage.sub_2 (h : bounded_at_stage s w m i M) (k : bounded_at_stage s w m j M') : bounded_at_stage s w m (max i j + 1) fun x => M x - M' x :=
  (growth_bound_def.sub_2 h k).up (sum_bounded_by_next_growth (count_in_set s 2 _) s.up s.up)
theorem bounded_at_stage.neg_2 (h : bounded_at_stage s w m i M) : bounded_at_stage s w m i fun x => -M x := growth_bound_def.neg_2 h
theorem bounded_at_stage.transpose_2 (h : bounded_at_stage s w m i M) : bounded_at_stage s w m i fun x => (M x)ᵀ := growth_bound_def.transpose_2 h
theorem bounded_at_stage.smul (h : bounded_at_stage s w m i M) (r : K) (e : ‖r‖ ≤ (2 : ℕ) := by norm_num) : bounded_at_stage s w m (i + 1) fun x => r • M x :=
  (growth_bound_def.smul r e h).up (count_in_set s _ _)
theorem bounded_at_stage.const {C : sq_matrix n K} (h : shift_le_out s.R C) : bounded_at_stage s w 1 0 fun _ => C := growth_bound_def.const h
theorem bounded_at_stage.one_2 : bounded_at_stage s w 1 0 fun _ => (1 : sq_matrix n K) := growth_bound_def.one_2.up (Nat.zero_le _)
theorem bounded_at_stage.projection_2 (h : ∀ x B, w x B → shift_le_out B (M x)) : bounded_at_stage s w 1 0 M := (growth_bound_def.projection_2 h).up (count_in_set s 1 _)
theorem bounded_at_stage.wt (h : ∀ x B, w x B → shift_le_out (m x) (M x)) : bounded_at_stage s w m 0 M := (growth_bound_def.wt h).up (Nat.zero_le _)
theorem bounded_at_stage.val_adjugate (z : Z s D) {v : X → vec_2 D.n K} (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ s.R ∨ ‖v x‖ ≤ B) :
    bounded_at_stage s w 1 3 fun x => ad D.L K (v x) :=
  have := z.q_nonneg
  have r : (1 : ℝ) ≤ s.R := Nat.one_le_cast.2 (count_in_set s 1 0)
  (growth_bound_def.val_adjugate z.sz s.R fun x B b p => (h x B b p).elim (·.trans (by nlinarith)) (·.trans (by nlinarith))).up
    (count_in_set s (D.n * (s.tower_10_pow_100 0 * s.tower_10_pow_100 0) + 1) 3)
end
end fast_growing_bounds_algebraic.H.G
