module
public import Proofs.cone_subtype_instance
public import Proofs.isometry_distance_preservation
public import Proofs.indicator_offset_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

abbrev neighborhood_structure : Type := ℕ → S.A.M.Sub Unit

theorem ultraproduct_existence :
    ∃ (N : Type) (_ : valued_complete_lattice N), Nonempty (valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation R.U (fun _ => S.A.M.Sub Unit) N) := by
  obtain ⟨N, ⟨U⟩⟩ := finite_strict_complete_distance.ultraproduct_existence R.U (fun _ => S.A.M) _ fun _ => le_rfl
  exact ⟨_, inferInstance, ⟨U.ultraproduct_submodule_lattice_hom Unit⟩⟩

def target_type_from_choose_construction : Type := S.ultraproduct_existence.choose

instance : valued_complete_lattice S.target_type_from_choose_construction := S.ultraproduct_existence.choose_spec.choose

def choose_sub_module_element : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation R.U (fun _ => S.A.M.Sub Unit) S.target_type_from_choose_construction :=
  S.ultraproduct_existence.choose_spec.choose_spec.some

abbrev zmod_char_group_homomorphism : LatticeHom S.neighborhood_structure S.target_type_from_choose_construction := S.choose_sub_module_element.cls

theorem ultraproduct_map_preserves_sup (T T' : S.neighborhood_structure) : S.zmod_char_group_homomorphism (T ⊔ T') = S.zmod_char_group_homomorphism T ⊔ S.zmod_char_group_homomorphism T' :=
  map_sup _ _ _

theorem ultraproduct_map_preserves_inf (T T' : S.neighborhood_structure) : S.zmod_char_group_homomorphism (T ⊓ T') = S.zmod_char_group_homomorphism T ⊓ S.zmod_char_group_homomorphism T' :=
  map_inf _ _ _

def bound_witness (T : S.target_type_from_choose_construction) : S.neighborhood_structure := (S.choose_sub_module_element.surj T).choose

theorem map_left_inverse (T : S.target_type_from_choose_construction) : S.zmod_char_group_homomorphism (S.bound_witness T) = T :=
  (S.choose_sub_module_element.surj T).choose_spec

def scaled_sequence (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def pair_shift (x : S.X) : step_function_structure_entropy_decomposition_determinant S.target_type_from_choose_construction := S.choose_sub_module_element.ultralimit (S.scaled_sequence (S.rep x))

structure bounded_degree_condition_witness_weighted_valuation (T : S.neighborhood_structure) : Prop where
  word : ∀ i, S.A.sub_module_closure_inductive (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def shifted_scaled_element (T : S.neighborhood_structure) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (T i)).translate_step (-(⌊(S.lam i : ℝ) * finite_strict_complete_distance.theta_log_map (T i)⌋ : ℤ))

open Classical in
def definable_x (T : S.neighborhood_structure) : S.X := if h : ∃ x : S.X, S.structure_lt_m (S.shifted_scaled_element T) x.1 then h.choose else 0

def digit_weighted_with_piecewise_gamma (T : S.neighborhood_structure) : ℝ := ultrafilter_limit_ennreal R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : ultrafilter_growth_data) : transcendental_witness := .inf (u₀ R)

def pairing_with_nu (x z : S.X) : ℝ := S.choose_bounded_ideal_data.eval_right_branch (P₀ R) x (S.choose_bounded_ideal_data.ν (P₀ R) z)

def pairing_with_nu_definition (z : S.X) (T : S.neighborhood_structure) : ℝ := S.digit_weighted_with_piecewise_gamma T + S.pairing_with_nu (S.definable_x T) z

def stewart_theorem_identity (z : S.X) (T : S.neighborhood_structure) : Prop := S.bounded_degree_condition_witness_weighted_valuation T ∧ S.pairing_with_nu_definition z T = 0

def exists_isometry_embedding_qbar_to_C (T T' : S.neighborhood_structure) : ℝ :=
  ultrafilter_limit_ennreal R.U fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ (T i) (T' i)) / (S.lam i * R.J i)

def truncated_log_weighted_sum (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ support_function_set m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.conjugate_tau ℓ U)
      ((S.A.pl ℓ).T.holds_for_small_eta (φ * m.factorization ℓ) (S.A.conjugate_tau ℓ U'))).toReal

def level_bound (u : ℕ → ℕ) (g : ℝ) (T T' : S.neighborhood_structure) : ℝ :=
  ultrafilter_limit_ennreal R.U fun i => S.truncated_log_weighted_sum (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev def_family_of_subgroups : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure tendsto_residual_condition (T : S.neighborhood_structure) (V : S.def_family_of_subgroups) : Prop where
  tm : S.bounded_degree_condition_witness_weighted_valuation T
  Z_satisfies_relation : Tendsto (fun p : ℕ × Nat.Primes => valued_lattice.D1_lt_d (S.A.red p.2 (T p.1)) (V p))
    R.density_zero_filter_primes (𝓝 0)

end mirror_pair_structure

def step_comparability {L : Type*} [valued_complete_lattice L] (y y' : step_function_structure_entropy_decomposition_determinant L) : Prop :=
  ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end entropy_decomposition_determinant.measure_minkowski_constructions
