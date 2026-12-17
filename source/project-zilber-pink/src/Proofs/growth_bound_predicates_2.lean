import Proofs.fast_growing_bounds_algebraic
import Proofs.fast_growing_bounds_algebraic_2
import Proofs.eventually_at_top_filter
import Proofs.descent_approximation
import Proofs.bounded_commuting_symplectic

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
open almost_complex_lattice_automorphic Matrix
open almost_complex_lattice_automorphic.W (integrality_conditions_main over_morphism_component_properties)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs algebra_homomorphism_data quaternion_structure good_action_structure main_hypothesis_bundle_derivations_valuations_frobenius exists_good_decomposition_basis_existence_decomposition)
def extract_witness_from_existential_bounded_field_degree_framework {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def slice_u {X : Prop} {P : ℕ → Prop} (_ : X → matrix_quadratic_form_bounds.chain_threshold_structure P) := P
def extract_binary_predicate {X : Prop} {P : ℕ → ℕ → Prop} (_ : X → matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∃ c, P M c) := P
instance instance_for_growth_bound_predicates_2 (n : ℕ) : has_bound_predicate (structure_alt_jac n) := ⟨fun L => (theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds L.c)⟩
instance instance_for_growth_bound_predicates_3 : has_bound_predicate data_bundle_almost_complex_lattice_automorphic := ⟨fun D => .of_exists_and_bound fun R => growth_param_conditions R ∧ choice_admissibility D.L R ∧ coordinate_integrality ℝ R D.y₀⟩
def lift_family_to {σ K : Type} [CommRing K] (x : σ → K) : bound_predicate := ⟨fun R => ∀ i, vanishing_ideal_cone_geometry R (x i), fun h l i =>
  let ⟨P, a, b, c, d⟩ := h i; ⟨P, a, b.trans l, fun j => (c j).trans (by exact_mod_cast l), d⟩⟩
def def_growth_bound_predicates_2 (D : data_bundle_almost_complex_lattice_automorphic) : bound_predicate := .of_exists_and_bound fun R => ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.root_data_structure D.L J E A ⊤),
  Lie.matrix_entrywise_bounded_analytic E ∧ P.normalization_structure ∧ Aᵀ = A ∧ 2 ≤ r ∧ E ≤ IntermediateField.adjoin ℚ {z ∈ E | vanishing_ideal_cone_geometry R z} ∧ ∀ i, (lift_family_to (P.e i)).p R ∧ (lift_family_to (P.f i)).p R
abbrev is_algebraic_relation (D : data_bundle_almost_complex_lattice_automorphic) : bound_predicate := (theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (def_growth_bound_predicates_2 D)
abbrev polynomial_closure (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) : bound_predicate := (is_algebraic_relation D).tower_le_prod ((lift_family_to y).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds t))
abbrev definable_by_bounded_degree_polynomials {n : ℕ} (H : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin n) (Fin H.n) ℚ) (c : vec_2 n ℝ) : bound_predicate := (theta_function_properties_trace_identities_and_valuation_bounds H).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds φ).tower_le_prod (lift_family_to c))
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {m k : ℕ} (ρ : Fin D.n → sq_matrix m ℚ) (ψ a : sq_matrix m ℚ)
def def_growth_bound_predicates_3 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : sq_matrix m ℚ) : bound_predicate := .of_exists_and_bound fun R => ∃ Ψ : sq_matrix m (MvPolynomial (Fin m × Fin m) ℚ),
  (∀ i j, analytic_path_structure R (Ψ i j)) ∧ extract_witness_from_existential_bounded_field_degree_framework (fun h : good_action_structure ρ ψ a 0 φ e => h.ext) Ψ
abbrev construct_step_element (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : sq_matrix m ℚ) : bound_predicate := (theta_function_properties_trace_identities_and_valuation_bounds e).tower_le_prod (def_growth_bound_predicates_3 ρ ψ a φ e)
variable (y : vec_2 D.n ℝ) (z : sq_matrix m ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (e : Fin 2 → sq_matrix m ℚ)
abbrev bounded_representation_data : bound_predicate := (polynomial_closure D y t).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds ρ).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds ψ).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds a).tower_le_prod ((lift_family_to fun p : _ × _ => z p.1 p.2).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds e))))))
def inductive_step_condition_growth_bound_predicates (Q : bound_predicate → Prop) : Prop := quaternion_structure ρ ψ a y z t e ∧ Q (bounded_representation_data ρ ψ a y z t e) ∧ ∀ i, ∃ H φ c y' t', algebra_homomorphism_data D (t i) H φ c ∧ matrix_determinant_diophantine_approximation.involutive_structure H y' t' ∧
  Q ((polynomial_closure H y' t').tower_le_prod (definable_by_bounded_degree_polynomials H φ c)) ∧ ∀ j, ∃ H' φ' c' e', algebra_homomorphism_data H (t' j) H' φ' c' ∧ e' * e i = e' ∧ (∀ b ∈ commutes_with_all_tovs ρ a φ, b * map_ofReal_formula e' = map_ofReal_formula e' * b) ∧
    good_action_structure ρ ψ a (integrality_conditions_main φ y' + c) (φ * φ') e' ∧ Q ((definable_by_bounded_degree_polynomials H' φ' c').tower_le_prod (construct_step_element ρ ψ a (φ * φ') e'))
end
def reachable_set_growth_bound_predicates (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) : bound_predicate := .of_exists_and_bound fun R => ∃ m ρ ψ a z e, inductive_step_condition_growth_bound_predicates (m := m) ρ ψ a y z t e (·.p R)
abbrev vanishing_on_ideal (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) : bound_predicate := (polynomial_closure D y t).tower_le_prod (reachable_set_growth_bound_predicates D y t)
def global_reachable_set (D : data_bundle_almost_complex_lattice_automorphic) : bound_predicate := .of_exists_and_bound fun R => ∃ y t, main_hypothesis_bundle_derivations_valuations_frobenius D y t ∧ (vanishing_on_ideal D y t).p R
def local_reachable_set {H : data_bundle_almost_complex_lattice_automorphic} (s : sq_matrix H.n ℚ) : bound_predicate := .of_exists_and_bound fun R => ∃ H' φ' c', algebra_homomorphism_data H s H' φ' c' ∧ (definable_by_bounded_degree_polynomials H' φ' c').p R
instance product_reachability_instance {D : data_bundle_almost_complex_lattice_automorphic} {t} : has_bound_predicate (descent_approximation_framework.structure_equiv_lift D t) := ⟨fun W => .all fun i => ((polynomial_closure (W.H i) (W.y i) (W.s i)).tower_le_prod (definable_by_bounded_degree_polynomials (W.H i) (W.φ i) (W.c i))).tower_le_prod
  (.all fun j => local_reachable_set (W.s i j))⟩
variable [Sc] {S T U : bound_predicate} {i j k : ℕ} {β : Type} {F : β → bound_predicate} {P Q : β → Prop}
theorem one_point_case_split_teichmuller_lift_aggregation {X : (bound_predicate → Prop) → Prop} (m : ∀ Q Q' : bound_predicate → Prop, (∀ T, Q T → Q' T) → X Q → X Q') (o : X fun _ => True) :
    X (shift_le_x (.of_exists_and_bound fun R => X (·.p R)) · 0) := by
  classical
  by_cases h : ∃ R, X (·.p R)
  · exact m _ _ (fun T t => ⟨fun R ⟨r, l, x⟩ => T.mono t ((Nat.find_min' h x).trans l)⟩) (Nat.find_spec h)
  · exact m _ _ (fun T _ => ⟨fun R ⟨r, _, x⟩ => (h ⟨r, x⟩).elim⟩) o
theorem base_case_satisfies_condition {D y t} (h : main_hypothesis_bundle_derivations_valuations_frobenius D y t) : ∃ m ρ ψ a z e, inductive_step_condition_growth_bound_predicates (m := m) ρ ψ a y z t e (shift_le_x (reachable_set_growth_bound_predicates D y t) · 0) :=
  one_point_case_split_teichmuller_lift_aggregation (X := fun Q => ∃ m ρ ψ a z e, inductive_step_condition_growth_bound_predicates (m := m) ρ ψ a y z t e Q) (fun _ _ q ⟨m, ρ, ψ, a, z, e, d, s, u⟩ => ⟨m, ρ, ψ, a, z, e, d, q _ s, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, h3, v⟩ := u i; ⟨H, φ, c, y', t', h1, h2, q _ h3, fun j =>
      let ⟨H', φ', c', e', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := v j; ⟨H', φ', c', e', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, q _ integer_null_vector_existence_result⟩⟩⟩)
  (let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d, trivial, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1, h2, trivial, fun j => let ⟨H', φ', c', e', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := v j; ⟨H', φ', c', e', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, trivial⟩⟩⟩)
theorem global_reachability_result {D} (h : exists_good_decomposition_basis_existence_decomposition D) : ∃ y t, main_hypothesis_bundle_derivations_valuations_frobenius D y t ∧ shift_le_x (global_reachable_set D) (vanishing_on_ideal D y t) 0 :=
  one_point_case_split_teichmuller_lift_aggregation (X := fun Q => ∃ y t, main_hypothesis_bundle_derivations_valuations_frobenius D y t ∧ Q (vanishing_on_ideal D y t)) (fun _ _ q ⟨y, t, a, b⟩ => ⟨y, t, a, q _ b⟩) (let ⟨y, t, a⟩ := h; ⟨y, t, a, trivial⟩)
theorem local_reachability_result {H : data_bundle_almost_complex_lattice_automorphic} {s} (h : ∃ H' φ' c', algebra_homomorphism_data H s H' φ' c') : ∃ H' φ' c', algebra_homomorphism_data H s H' φ' c' ∧ shift_le_x (local_reachable_set s) (definable_by_bounded_degree_polynomials H' φ' c') 0 :=
  one_point_case_split_teichmuller_lift_aggregation (X := fun Q => ∃ H' φ' c', algebra_homomorphism_data H s H' φ' c' ∧ Q (definable_by_bounded_degree_polynomials H' φ' c')) (fun _ _ q ⟨x, y, t, a, b⟩ => ⟨x, y, t, a, q _ b⟩)
    (let ⟨x, y, t, a⟩ := h; ⟨x, y, t, a, trivial⟩)
theorem shift_le_x.b_matrix_equality_from_gamma (b : shift_le_x S (T.tower_le_prod U) i) : shift_le_x S T i := ⟨fun R s => (b.le R s).1⟩
theorem shift_le_x.r (b : shift_le_x S (T.tower_le_prod U) i) : shift_le_x S U i := ⟨fun R s => (b.le R s).2⟩
instance (priority := 90) shift_le_out.index_var {V : bound_predicate} [x : shift_le_x V (T.tower_le_prod U) i] {W : bound_predicate} [z : monotone_predicate_le (T.tower_le_prod U) W] [y : shift_le_out S V j] : shift_le_out S W (Nat.add i j) :=
  ⟨fun R s => W.mono (z.le _ (x.le _ (y.le R s))) (shift_add_growth_bound_predicates i j R).ge⟩
instance shift_le_out.lie_algebra_map_abbrev {D : data_bundle_almost_complex_lattice_automorphic} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds D) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds D.L) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds D) fun _ ⟨_, l, h⟩ =>
  ⟨h.2.1.1.trans l, fun a b c => le_trans (Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2.1.2 a b c)) l⟩
instance shift_le_out.bounded_of_succ {D : data_bundle_almost_complex_lattice_automorphic} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds D) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds D.n) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds D.L) fun _ h => h.1
instance shift_le_out.cluster_set_def {n : ℕ} {L : structure_alt_jac n} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds L) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds L.c) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds L) fun _ h => h.2
theorem shift_le_x.eq {α : Type} [has_bound_predicate α] {a b : α} (h : a = b) : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds b) (theta_function_properties_trace_identities_and_valuation_bounds a) 0 := ⟨fun _ e => h ▸ e⟩
instance (priority := 70) shift_le_out.lam {α γ : Type} [has_bound_predicate γ] {f : α → γ} [x : ∀ z, shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (f z)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (no_index f)) i := ⟨fun R s z => (x z).le R s⟩
instance shift_le_out.all {α : Type} {f : α → bound_predicate} [x : ∀ z, shift_le_out S (f z) i] : shift_le_out S (.all f) i := ⟨fun R s z => (x z).le R s⟩
instance shift_le_out.bounded_of_fin_le {n : ℕ} {s : Fin n} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.1) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds n) fun _ h => s.2.le.trans h
instance shift_le_out.bounded_option_card {ι : Type} [Fintype ι] [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card ι + 1)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (Option ι))) i :=
  .tower_step_of_pointwise (x := x) fun _ h => (Fintype.card_option (α := ι)).trans_le h
instance shift_le_out.r_le_f_r {n a : ℕ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (eventually_at_top_filter fun c => n ≤ c + a) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds n) fun _ h _ m => le_add_right (le_trans h m)
instance shift_le_out.mul_bound_bounded_arithmetic_instances_2 {a b : ℤ} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a.natAbs * b.natAbs)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a * b)) i := .tower_step_of_pointwise (x := x) fun _ h => (Int.natAbs_mul a b).trans_le h
instance shift_le_out.bounded_nat_cast_int {a : ℕ} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (no_index (OfNat.ofNat a : ℤ))) i := x
theorem Q_leq_hom_subgroup (q : ℚ) : |q| ≤ q.num.natAbs := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
instance shift_le_out.bounded_ceil {q : ℚ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds q) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds ⌈q⌉₊) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds q) fun _ h =>
  Nat.ceil_le.2 ((le_abs_self q).trans ((Q_leq_hom_subgroup q).trans (Nat.cast_le.2 h.1)))
instance shift_le_out.map_to_real_x {q : ℚ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds q) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (q : ℝ)) i := .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds q) fun R h =>
  show |(q : ℝ)| ≤ R by exact_mod_cast (Q_leq_hom_subgroup q).trans (Nat.cast_le.2 h.1)
instance shift_le_out.bounded_mul_growth_bound_predicates {p q : ℚ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds p) i] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds q) j] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (p * q)) (Nat.add 1 (Nat.add i j)) := .tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds p) (U := theta_function_properties_trace_identities_and_valuation_bounds q) fun R h h' =>
  ⟨le_trans (by rw [Rat.mul_num]; exact (Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_mul _ _).le) ((Nat.mul_le_mul h.1 h'.1).trans (nat_poly_bound_growth_bound_predicates R).2.1),
    (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)).trans ((Nat.mul_le_mul h.2 h'.2).trans (nat_poly_bound_growth_bound_predicates R).2.1)⟩
theorem bounded_on (c : ℕ → ℕ) (n : ℕ) : root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds ((Finset.range (n + 1)).sup c)) 0 theta_function_properties_trace_identities_and_valuation_bounds (· ∈ upperBounds (c '' Set.Iic n)) :=
  ⟨(Finset.range (n + 1)).sup c, by rintro _ ⟨m, l, rfl⟩; exact Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
theorem bounded_choice_functional {P : ℕ → ℕ → Prop} (h : ∀ m, root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds m) k theta_function_properties_trace_identities_and_valuation_bounds (P m)) (n : ℕ) : root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds n) k theta_function_properties_trace_identities_and_valuation_bounds fun c₀ => ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c b hc using fun m => (h m).ex
  exact .intro ((Finset.range (n + 1)).sup c) (b := ⟨fun R s => Finset.sup_le fun m l => (b m).le R
    ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans s)⟩) fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩
theorem root_system_parameters.search_elimination (f : ∀ c, P c → Q c) (h : root_system_parameters S k F P) : ∃ c, Q c := h.exists_witness_bounded_search_witness.imp f
theorem root_system_parameters.le {b : ℕ} {P : ℕ → Prop} (h : ∃ c ≤ b, P c) : root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds b) 0 theta_function_properties_trace_identities_and_valuation_bounds P := let ⟨c, l, h⟩ := h; .intro c (b := .relation_monotone_zero_level l) h
theorem base_case_searchable (R : ℕ) : growth_param_conditions (integral_matrix 2 R) := (shift_le_out.self_2 (S := .top) (a := 65536)).le R trivial
theorem infl_bound_via_A (j R : ℕ) : A j R ≤ integral_matrix j R := Monotone.iterate_le_of_le (ack_mono_right 6) Sc.le j R
theorem root_system_parameters.tower_one_lower_bound (o : ∃ c, P c) (h : ∀ R, growth_param_conditions R → S.p R → ∃ c, (F c).p (integral_matrix j R) ∧ P c) : root_system_parameters S (Nat.add j 2) F P :=
  .of_exists_and_bound o fun R s => shift_add_growth_bound_predicates j 2 R ▸ h _ (base_case_searchable R) (S.mono s (bound_A_monotone 2 R))
theorem root_system_parameters.search_step_with_A (o : ∃ c, P c) (h : ∀ R, growth_param_conditions R → S.p R → ∃ c, (F c).p (A j R) ∧ P c) : root_system_parameters S (Nat.add j 2) F P :=
  .tower_one_lower_bound o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (infl_bound_via_A j R), x.2⟩
theorem rho_structure.of_exists_and_bound {f : ℕ → ℕ} (h : ∃ c, ∀ X, 2 ≤ X → f X ≤ X ^ c) : rho_structure f := exists_implies_eventually_at_top h
theorem ceiling_search (x : ℝ) : root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds x) 0 theta_function_properties_trace_identities_and_valuation_bounds fun n : ℕ => x ≤ n := ⟨⌈x⌉₊, Nat.le_ceil x⟩
theorem strict_upper_bound_search (x : ℝ) : root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds x) 9 theta_function_properties_trace_identities_and_valuation_bounds fun n : ℕ => x < n := ⟨⌈x⌉₊ + 1, (Nat.le_ceil x).trans_lt (by simp)⟩
theorem power_upper_bound_search (x : ℝ) : root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds x) 0 theta_function_properties_trace_identities_and_valuation_bounds fun n : ℕ => x < 2 ^ n := ⟨⌈x⌉₊, (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
def chain_threshold_structure (k : ℕ) (S : bound_predicate) (P : ℕ → Prop) : Prop := root_system_parameters S k theta_function_properties_trace_identities_and_valuation_bounds fun M₀ : ℕ => 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
theorem chain_threshold_structure.tower_le_prod {P Q : ℕ → Prop} (a : chain_threshold_structure i S P) (b : chain_threshold_structure j T Q) : chain_threshold_structure (Nat.add 1 (Nat.add i j)) (S.tower_le_prod T) fun M => P M ∧ Q M := by
  obtain ⟨x, u, x0, a⟩ := a.ex
  obtain ⟨y, v, y0_in_domain_X, b⟩ := b.ex
  have : shift_le_out (S.tower_le_prod T) (theta_function_properties_trace_identities_and_valuation_bounds x) i := ⟨fun R s => u.le R s.1⟩
  have : shift_le_out (S.tower_le_prod T) (theta_function_properties_trace_identities_and_valuation_bounds y) j := ⟨fun R s => v.le R s.2⟩
  exact .intro (x * y) (b := ⟨(shift_le_out.mul (i := i) (j := j)).le⟩) ⟨Nat.mul_pos x0 y0_in_domain_X, fun M m d =>
    ⟨a M m ((Nat.dvd_mul_right x y).trans d), b M m ((Nat.dvd_mul_left y x).trans d)⟩⟩
def self_referential_property : Prop := ∀ g, root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds g) (tower_10_pow_100 1) covering_condition_weight_decomposition_proximity (extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_quadratic_form_bounds.self_referential_property => h g)
def divisibility_base_property : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure (tower_10_pow_100 1) ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (covering_condition_weight_decomposition_proximity c)) fun M => 4 ∣ M ∧ ∃ 𝒯, matrix_quadratic_form_bounds.Base g M c 𝒯
def self_referential_minimal_divisor : Prop := ∀ g, chain_threshold_structure (tower_10_pow_100 1) (theta_function_properties_trace_identities_and_valuation_bounds g) (slice_u fun h : matrix_quadratic_form_bounds.self_referential_minimal_divisor => h g)
def self_referential_minimal_divisor_alt : Prop := ∀ g, chain_threshold_structure (tower_10_pow_100 1) (theta_function_properties_trace_identities_and_valuation_bounds g) (slice_u fun h : matrix_quadratic_form_bounds.self_referential_minimal_divisor_alt => h g)
def number_theoretic_transfer : Prop := ∀ g, chain_threshold_structure (tower_10_pow_100 1) (theta_function_properties_trace_identities_and_valuation_bounds g) fun M => root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds M)) (tower_10_pow_100 1) theta_function_properties_trace_identities_and_valuation_bounds (extract_binary_predicate (fun h : matrix_quadratic_form_bounds.gaussian_sum_period_domain.number_theoretic_transfer => h g) M)
instance self_referential_property.coe : Coe self_referential_property matrix_quadratic_form_bounds.self_referential_property := ⟨fun h g => (h g).exists_witness_bounded_search_witness⟩
instance divisibility_base_property.coe : Coe divisibility_base_property matrix_quadratic_form_bounds.divisibility_base_property := ⟨fun h g c p => (h g c p).exists_witness_bounded_search_witness⟩
instance self_referential_minimal_divisor_alt.coe : Coe self_referential_minimal_divisor_alt matrix_quadratic_form_bounds.self_referential_minimal_divisor_alt := ⟨fun h g => (h g).exists_witness_bounded_search_witness⟩
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
