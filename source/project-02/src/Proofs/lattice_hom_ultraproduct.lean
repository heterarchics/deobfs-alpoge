module

public import Proofs.cone_subtype_instance
public import Proofs.isometry_preservation
public import Proofs.staircase_indicator_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)

abbrev degree_bound_structure : Type := ℕ → S.A.M.Sub Unit

theorem exists_nonempty_module_structure : ∃ (N : Type) (_ : valued_complete_lattice N), Nonempty (valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation R.U (fun _ => S.A.M.Sub Unit) N) :=
  valued_complete_lattice.exists_nonempty_module_structure R.U _ 1 fun _ => S.A.mass.le

def target_type_from_choose_construction : Type := S.exists_nonempty_module_structure.choose

instance : valued_complete_lattice S.target_type_from_choose_construction := S.exists_nonempty_module_structure.choose_spec.choose

def lattice_hom_data : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation R.U (fun _ => S.A.M.Sub Unit) S.target_type_from_choose_construction := S.exists_nonempty_module_structure.choose_spec.choose_spec.some

abbrev mk_word : LatticeHom S.degree_bound_structure S.target_type_from_choose_construction := S.lattice_hom_data.cls

theorem lattice_hom_map_sup (T T' : S.degree_bound_structure) : S.mk_word (T ⊔ T') = S.mk_word T ⊔ S.mk_word T' := S.mk_word.map_sup' _ _

theorem lattice_hom_map_inf (T T' : S.degree_bound_structure) : S.mk_word (T ⊓ T') = S.mk_word T ⊓ S.mk_word T' := S.mk_word.map_inf' _ _

def preimage_2 (T : S.target_type_from_choose_construction) : S.degree_bound_structure := (S.lattice_hom_data.surj T).choose

theorem lattice_hom_section (T : S.target_type_from_choose_construction) : S.mk_word (S.preimage_2 T) = T := (S.lattice_hom_data.surj T).choose_spec

def scaled_sequence (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def pair_shift (x : S.X) : step_function_structure_entropy_decomposition_determinant S.target_type_from_choose_construction := S.lattice_hom_data.limit_of_bounded_antitone (S.scaled_sequence (S.rep x))

structure bounded_degree_condition_witness_weighted_valuation (T : S.degree_bound_structure) : Prop where
  word : ∀ i, S.A.sub_module_closure_inductive (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def shifted_scaled_element (T : S.degree_bound_structure) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (T i)).is_unit_translation (-(⌊(S.lam i : ℝ) * finite_strict_complete_distance.neg_log (T i)⌋ : ℤ))

open Classical in
def norm_of_finset (T : S.degree_bound_structure) : S.X := if h : ∃ x : S.X, S.homogeneous_eval_membership_relation (S.shifted_scaled_element T) x.1 then h.choose else 0

def sup_value (T : S.degree_bound_structure) : ℝ := ultrafilter_limit_ennreal R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : ultrafilter_growth_data) : place_type_measure_minkowski_constructions := .inf (u₀ R)

def pairing_with_nu (x z : S.X) : ℝ := S.local_form_existence.eval_right_branch (P₀ R) x (S.local_form_existence.ν (P₀ R) z)

def pairing_with_nu_definition (z : S.X) (T : S.degree_bound_structure) : ℝ := S.sup_value T + S.pairing_with_nu (S.norm_of_finset T) z

def stewart_theorem_identity (z : S.X) (T : S.degree_bound_structure) : Prop := S.bounded_degree_condition_witness_weighted_valuation T ∧ S.pairing_with_nu_definition z T = 0

def integral_closure_inclusion_hom (T T' : S.degree_bound_structure) : ℝ :=
  ultrafilter_limit_ennreal R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ (T i) (T' i)) / (S.lam i * R.J i)

def truncated_log_weighted_sum (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ support_function_set m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.map_stab ℓ U) ((S.A.pl ℓ).T.shift_join (φ * m.factorization ℓ) (S.A.map_stab ℓ U'))).toReal

def edge_length (u : ℕ → ℕ) (g : ℝ) (T T' : S.degree_bound_structure) : ℝ :=
  ultrafilter_limit_ennreal R.U fun i => S.truncated_log_weighted_sum (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev def_family_of_subgroups : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure structure_T_V_tendsto_convergence (T : S.degree_bound_structure) (V : S.def_family_of_subgroups) : Prop where
  tm : S.bounded_degree_condition_witness_weighted_valuation T
  of_target : Tendsto (fun p : ℕ × Nat.Primes => valued_lattice.join_meet_val_diff (S.A.red p.2 (T p.1)) (V p)) R.density_zero_filter_primes (𝓝 0)

end ramification_data_hahn_series_order_ramification

def def_step_comparable {L : Type*} [valued_complete_lattice L] (y y' : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end entropy_decomposition_determinant.measure_minkowski_constructions
