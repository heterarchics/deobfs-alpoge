import Proofs.monotone_bound_predicate
import Proofs.bounded_resolution
import Proofs.factorial_invertibility_bound
import Proofs.weight_lattice_factorization
import Proofs.valuation_height_bounds_3

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 fast_growing_bounds_algebraic.Y
theorem ring_hom_equiv_iterate_growth_monotonicity {R R' : ℕ} {z : ℂ} (h : vanishing_ideal_cone_geometry R z) (l : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Int.ofNat_le.2 l), h.2.2.2⟩
theorem exp_series_summable_small_norm {n R R' : ℕ} {L : structure_alt_jac n} (h : choice_admissibility L R) (l : R ≤ R') : choice_admissibility L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
def extract_witness_from_existential_bounded_field_degree_framework {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
class sc_extended_class extends Sc where
  valuation_ring_hom_implies_coordinate_condition : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s K N}, matrix_degree_bounded.tale_data_structure C s K N → bound_predicate
  standard_derivative_on_ratfunc : data_bundle_almost_complex_lattice_automorphic → bound_predicate
  lc : zeta_measure_structure → data_bundle_almost_complex_lattice_automorphic → bound_predicate
  left_right_mul : ∀ S D R, (lc S D).p R → (S.C D).r 3 ≤ R ∧ vanishing_ideal_cone_geometry R ((S.C D).ζ 3)
instance : has_bound_predicate ℂ := ⟨fun z => ⟨(vanishing_ideal_cone_geometry · z), ring_hom_equiv_iterate_growth_monotonicity⟩⟩
instance (n : ℕ) : has_bound_predicate (structure_alt_jac n) := ⟨fun L => ⟨choice_admissibility L, exp_series_summable_small_norm⟩⟩
instance (D : data_bundle_almost_complex_lattice_automorphic) : has_bound_predicate D.galois_descent_data_approximation_admissibility := ⟨fun C => theta_function_properties_trace_identities_and_valuation_bounds (C.r 3)⟩
instance : has_bound_predicate (IntermediateField ℚ ℂ) := ⟨fun E => .of_exists_and_bound fun R => ∃ ζ, vanishing_ideal_cone_geometry R ζ ∧ E = .adjoin ℚ {ζ}⟩
instance (n l : ℕ) : has_bound_predicate (frobenius_lift_framework.graded_structure n l) := ⟨fun H => theta_function_properties_trace_identities_and_valuation_bounds H.L⟩
instance : has_bound_predicate matrix_degree_bounded.CoefficientData := ⟨fun s => theta_function_properties_trace_identities_and_valuation_bounds s.L⟩
instance : has_bound_predicate approx_condition_A := ⟨fun s => theta_function_properties_trace_identities_and_valuation_bounds s.s⟩
variable [sc_extended_class] {S : bound_predicate} {i j k R : ℕ}
instance : has_bound_predicate data_bundle_almost_complex_lattice_automorphic := ⟨fun D => (bound_predicate.of_exists_and_bound (bounded_integral_element_bounded_integrality D)).tower_le_prod (sc_extended_class.standard_derivative_on_ratfunc D)⟩
instance {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (s K N) : has_bound_predicate (matrix_degree_bounded.tale_data_structure C s K N) := ⟨sc_extended_class.valuation_ring_hom_implies_coordinate_condition⟩
instance {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) : has_bound_predicate (local_data_structure_weight_decomposition_proximity D C) := ⟨fun g => (theta_function_properties_trace_identities_and_valuation_bounds g.toapprox_condition_A).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds g.H₀).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds g.P₀).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds g.N₀).tower_le_prod
  (.all fun a : g.𝒢 => theta_function_properties_trace_identities_and_valuation_bounds a.1))))⟩
def good_point_structure_analytic_rigidity_jet_transfer (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) : bound_predicate := sc_extended_class.lc S D

theorem A_leq_bound_bounded_field_degree_framework (k R : ℕ) : A k R ≤ integral_matrix k R := (ack_mono_right 6 : Monotone (ack 6)).iterate_le_of_le Sc.le k R
theorem at_2 (R : ℕ) : growth_param_conditions (integral_matrix 2 R) := (shift_le_out.self_2 (S := .top) (a := 65536)).le R trivial
theorem infl_bound_via_A (j R : ℕ) : A j (integral_matrix 2 R) ≤ integral_matrix (j + 2) R := (A_leq_bound_bounded_field_degree_framework j _).trans (shift_add_growth_bound_predicates j 2 R).ge
theorem index_shift {T U : bound_predicate} (j : ℕ) (h : ∀ R, growth_param_conditions R → T.p R → U.p (A j R)) [x : shift_le_out S T i] : shift_le_out S U (Nat.add (Nat.add j 2) i) :=
  ⟨fun R s => U.mono (h _ (at_2 _) (T.mono (x.le R s) (bound_A_monotone 2 _))) ((infl_bound_via_A j _).trans (shift_add_growth_bound_predicates (j + 2) i R).ge)⟩
theorem filter_add_step {β : Type} {F : β → bound_predicate} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, growth_param_conditions R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : root_system_parameters S k F P :=
  .of_exists_and_bound o fun R s => (h _ (at_2 R) (S.mono s (bound_A_monotone 2 R))).imp fun c h => ⟨(F c).mono h.1 ((infl_bound_via_A j R).trans (tower_index_monotone Le.le le_rfl)), h.2⟩
theorem double_family {β γ : Type} {F : β → bound_predicate} {G : γ → bound_predicate} {P : β → γ → Prop} (j : ℕ) (o : ∃ c d, P c d)
    (h : ∀ R, growth_param_conditions R → S.p R → ∃ c, (F c).p (A j R) ∧ ∃ d, (G d).p (A j R) ∧ P c d) [Le (Nat.add j 2) k] :
    root_system_parameters S k F fun c => root_system_parameters S k G (P c) := by
  obtain ⟨c, a, b⟩ := (filter_add_step (S := S) (k := k) (F := fun x : β × γ => (F x.1).tower_le_prod (G x.2)) (P := fun x => P x.1 x.2) j
    (let ⟨c, d, h⟩ := o; ⟨(c, d), h⟩) fun R b s => let ⟨c, u, d, v, w⟩ := h R b s; ⟨(c, d), ⟨u, v⟩, w⟩).ex
  exact .intro c.1 (b := ⟨fun R s => (a.le R s).1⟩) (.intro c.2 (b := ⟨fun R s => (a.le R s).2⟩) b)
theorem bounded_search_A1 {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {P : ℕ → Prop} (o : ∃ c, P c) (h : algebraic_group_decomposition.Sc R H.L → 99 ≤ R → ∃ c ≤ algebraic_group_decomposition.structure_equiv_lift R j, P c) (b : growth_param_conditions R)
    (s : ((theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds H))).p R) (e : j < 99 := by decide) : ∃ c : ℕ, (theta_function_properties_trace_identities_and_valuation_bounds c).p (A 1 R) ∧ P c :=
  (h s.2.2 (algebraic_group_decomposition.R_at_least_99 b)).imp fun _ h => ⟨h.1.trans (algebraic_group_decomposition.partial_sum_bound_by_A b (e.trans_le (algebraic_group_decomposition.R_at_least_99 b))), h.2⟩
theorem x_9_is_monotone : fast_growing_structure (A 9) := ⟨(ack_mono_right 6 : Monotone (ack 6)).iterate 9, fun _ => le_rfl⟩
theorem bounded_existence_with_order {X : Prop} {P} {e : X = algebraic_group_decomposition.holds_free_lattice_evaluation P} (o : X) (h : algebraic_group_decomposition.state_type_bounded_approximation_arrays (A 9) X e) [Le 11 k] (n l : ℕ) (H : frobenius_lift_framework.graded_structure n l) (σ : algebraic_group_decomposition.Std H) :
    root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds H).tower_le_prod S))) k theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ Λ, P H c Λ :=
  filter_add_step 9 ((e ▸ o) n l H σ) fun R b s => h n l H σ R b s.2.2.1
theorem finite_set_bound_addition {α : Type} {T : α → bound_predicate} {P : α → ℕ → Prop} {s : Set α} (f : s.Finite) (h : ∀ a, root_system_parameters (T a) j theta_function_properties_trace_identities_and_valuation_bounds (P a))
    (b : ∀ a ∈ s, shift_le_out S (T a) i) : root_system_parameters S (Nat.add j i) theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ a ∈ s, ∃ c' ≤ c, P a c' :=
  .intro (f.toFinset.sup fun a => (h a).choose) (b := ⟨fun R t => Finset.sup_le fun a m =>
    have := b a (f.mem_toFinset.1 m); (shift_le_out.le_of_le_R (U := T a) (i := j) (T := theta_function_properties_trace_identities_and_valuation_bounds (h a).choose)).le R t⟩) fun a m =>
    ⟨_, Finset.le_sup (f := fun a => (h a).choose) (f.mem_toFinset.2 m), (h a).choose_spec_2⟩
theorem sup_adjusted_value {α : Type} [has_bound_predicate α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i)
    [h : ∀ a, shift_le_out (S.tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds a)) (theta_function_properties_trace_identities_and_valuation_bounds (c a)) j] : root_system_parameters S (Nat.add j i) theta_function_properties_trace_identities_and_valuation_bounds fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (bound_A_monotone i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (shift_add_growth_bound_predicates j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem nat_mul_exp_sub_one_le {β γ : Type} {F : β → bound_predicate} {G : γ → bound_predicate} {P : β → γ → Prop} (h : root_system_parameters S k F fun c => root_system_parameters S k G (P c)) :
    ∃ c, shift_le_x S (F c) k ∧ ∃ d, shift_le_x S (G d) k ∧ P c d := h.ex.imp fun _ h => ⟨h.1, h.2.ex⟩
instance {α : Type} [Fintype α] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card α + 1)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (Option α))) i :=
  .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card α + 1)) fun _ h => Fintype.card_option.trans_le h
section
variable {n : ℕ} {L : structure_alt_jac n} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds L) i]
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds L.c) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds L) fun _ h a b c => Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2 a b c)
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (transpose_relation L ℤ).det) (Nat.add (Nat.add 1 2) i) := index_shift (T := theta_function_properties_trace_identities_and_valuation_bounds L) 1 fun _ b h =>
  ((algebraic_group_decomposition.determinant_height_bound_factorial_bound_arithmetic_structure (algebraic_group_decomposition.R_at_least_99 b) h.1 (algebraic_group_decomposition.Sc.transpose_relation h)).iterated_power_tower_bounded_height_finiteness (k := 2) (algebraic_group_decomposition.R_at_least_99 b) (by nlinarith [algebraic_group_decomposition.R_at_least_99 b])).trans
    (algebraic_group_decomposition.partial_sum_bound_by_A b ((by decide : 2 < 99).trans_le (algebraic_group_decomposition.R_at_least_99 b)))
end
section
variable {D : data_bundle_almost_complex_lattice_automorphic} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds D) i]
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds D.L) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds D) fun _ ⟨⟨_, l, h⟩, _⟩ => exp_series_summable_small_norm h.2.1 l
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds D.n) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds D.L) fun _ h => h.1
end
instance {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds C) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (C.r 3)) i := x
instance {Z : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} [shift_le_out S (good_point_structure_analytic_rigidity_jet_transfer Z D) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Z.C D)) i := .tower_step_of_pointwise (T := good_point_structure_analytic_rigidity_jet_transfer Z D) fun _ h => (sc_extended_class.left_right_mul _ _ _ h).1
instance {Z : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} [shift_le_out S (good_point_structure_analytic_rigidity_jet_transfer Z D) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds ((Z.C D).ζ 3)) i := .tower_step_of_pointwise (T := good_point_structure_analytic_rigidity_jet_transfer Z D) fun _ h => (sc_extended_class.left_right_mul _ _ _ h).2
instance {z : ℂ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds z) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (IntermediateField.adjoin ℚ {z})) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds z) fun R h => ⟨R, le_rfl, z, h, rfl⟩
def matrix_analytic_at : Prop := root_system_parameters .top (tower_10_pow_100 1) theta_function_properties_trace_identities_and_valuation_bounds (extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element => h)
instance {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds H) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds H.L) i := x
section
variable {s : approx_condition_A} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s) i]
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.s) i := x
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.H) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds s) fun _ h => show choice_admissibility s.H.L _ from s.hH.2.1 ▸ h
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.l) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds s) fun _ h => (algebraic_group_decomposition.l_le_N s.hH.1).trans h.1
end
section
variable {s : matrix_degree_bounded.CoefficientData} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s) i]
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.N) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds s) fun _ h => h.1
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.L) i := x
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.m) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds s.N) fun _ h => le_trans (by
  simpa using (Fintype.card_congr s.low).trans_le (Fintype.card_subtype_le _)) h
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {g : local_data_structure_weight_decomposition_proximity D C} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds g) i]
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds g.toapprox_condition_A) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds g) fun _ h => h.1
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds g.N₀) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds g) fun _ h => h.2.2.2.1
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds g.r) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds g.N₀) fun _ h => (Nat.le_of_dvd g.eq_on_X_from_aeq.2.1 ((dvd_mul_left _ _).trans g.eq_on_X_from_aeq.2.2.1)).trans h
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds g.H₀) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds g) fun _ h => h.2.1
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds g.l₀) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds g.H₀) fun _ h => (algebraic_group_decomposition.l_le_N g.approximation_main_estimate.1).trans h.1
instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds g.P₀) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds g) fun _ h => h.2.2.1
theorem g_mem_implies_well_founded {a} (m : a ∈ g.𝒢) : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds g) fun _ h => h.2.2.2.2 ⟨a, m⟩

end fast_growing_bounds_algebraic.bounded_field_degree_framework
