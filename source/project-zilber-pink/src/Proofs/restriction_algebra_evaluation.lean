import Mathlib
import Proofs.derivation_lift_frame_structure
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix Filter Topology Complex
open galois_descent_framework (matrix_inverse_data analytic_at_point_galois_descent_framework)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition membership_preserved_on_X analytic_on_chart_iff analytic_implies_continuous_galois_analytic_approximation analytic_invariant_under_group group_action_preserves_subset zero_mem_V)

namespace nonempty_field_extension

structure good_element_structure_graded_factorization_step : Prop where
  it : galois_descent_framework.analytic_function_axioms
  minimal_bound_implies_main : galois_descent_framework.structure_full_axioms
  cast_to_complex : galois_descent_framework.trivial_spectrum
  cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property
  embed_to_r_vector : matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_matrix_properties

variable (D : data_bundle_almost_complex_lattice_automorphic)
def real_span_lie : (vec_2 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) where
  toFun f y := f y.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[irreducible] def R : Subalgebra ℂ (D.X → ℂ) := (symplectic_family_condition D).map (real_span_lie D)
theorem mem_R_iff {F : D.X → ℂ} : F ∈ R D ↔ ∃ f ∈ symplectic_family_condition D, real_span_lie D f = F := by unfold R; exact Subalgebra.mem_map
def evaluation_map_composed (p : D.X) : R D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (R D).val
variable {D}
theorem evaluation_applies (p : D.X) (F : R D) : evaluation_map_composed D p F = F.1 p := rfl
def lift (F : R D) : vec_2 D.n ℝ → ℂ := ((mem_R_iff D).1 F.2).choose
theorem element_membership_via_commutator (F : R D) : lift F ∈ D.tempered_analytic_functions := ((mem_R_iff D).1 F.2).choose_spec.1
theorem lift_apply_x (F : R D) (p : D.X) : lift F p.1 = F.1 p := congrFun ((mem_R_iff D).1 F.2).choose_spec.2 p
def mk (f : vec_2 D.n ℝ → ℂ) (m : f ∈ D.tempered_analytic_functions) : R D := ⟨real_span_lie D f, (mem_R_iff D).2 ⟨f, m, rfl⟩⟩
theorem mk_apply_2 (f : vec_2 D.n ℝ → ℂ) (m : f ∈ D.tempered_analytic_functions) (p : D.X) : (mk f m).1 p = f p.1 := rfl
theorem ext_restriction_algebra_evaluation_2 {F G : R D} (h : ∀ p : D.X, F.1 p = G.1 p) : F = G := Subtype.ext (funext h)

theorem jet_implies (h : good_element_structure_graded_factorization_step) {F : vec_2 D.n ℝ → ℂ} (m : F ∈ D.tempered_analytic_functions) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : analytic_at_point_galois_descent_framework D F y :=
  (h.it D F).1.1 m.1 y hy
theorem eq_on_nhds_implies_eq (h : good_element_structure_graded_factorization_step) {F G : vec_2 D.n ℝ → ℂ} (m : F ∈ D.tempered_analytic_functions) (m' : G ∈ D.tempered_analytic_functions) {y : vec_2 D.n ℝ} (hy : y ∈ D.X)
    (e : F =ᶠ[𝓝[D.X] y] G) : ∀ x ∈ D.X, F x = G x :=
  (h.it D F).2.2 G _ (fun _ h' => ⟨h', self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun _ h' => ⟨jet_implies h m h', jet_implies h m' h'⟩) y hy e
theorem zero_mem_domain : (0 : vec_2 D.n ℝ → ℂ) ∈ D.tempered_analytic_functions := (symplectic_family_condition D).zero_mem

theorem sum_mul_product_identity {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    (a + b) * (g * g') = f * g' + f' * g := by rw [← e, ← e']; ring
theorem product_mul_identity {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    a * b * (g * g') = f * f' := by rw [← e, ← e']; ring
theorem quotient_rule_equality {K : Type} [Field K] {f g f' g' relation_monotone_zero_level dg df' height_bound_transfer_abstract : K} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (c : f' * g = f * g') (col_dot_symm : f' * dg + g * df' = f * height_bound_transfer_abstract + g' * relation_monotone_zero_level) :
    (df' * g' - f' * height_bound_transfer_abstract) / g' ^ 2 = (relation_monotone_zero_level * g - f * dg) / g ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 hg') (pow_ne_zero 2 hg)]
  linear_combination (g * g') * col_dot_symm - (dg * g' + height_bound_transfer_abstract * g) * c
theorem sum_quotient_rule {K : Type} [Field K] {f g f' g' relation_monotone_zero_level dg df' height_bound_transfer_abstract : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * height_bound_transfer_abstract + g' * relation_monotone_zero_level + (f' * dg + g * df')) * (g * g') - (f * g' + f' * g) * (g * height_bound_transfer_abstract + g' * dg)) / (g * g') ^ 2 =
      (relation_monotone_zero_level * g - f * dg) / g ^ 2 + (df' * g' - f' * height_bound_transfer_abstract) / g' ^ 2 := by
  field_simp; ring
theorem product_quotient_rule {K : Type} [Field K] {f g f' g' relation_monotone_zero_level dg df' height_bound_transfer_abstract : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * df' + f' * relation_monotone_zero_level) * (g * g') - (f * f') * (g * height_bound_transfer_abstract + g' * dg)) / (g * g') ^ 2 =
      f / g * ((df' * g' - f' * height_bound_transfer_abstract) / g' ^ 2) + f' / g' * ((relation_monotone_zero_level * g - f * dg) / g ^ 2) := by
  field_simp; ring
theorem scalar_mul_quotient_rule {L : Type} [Field L] (k f g relation_monotone_zero_level dg : L) :
    (k * relation_monotone_zero_level * g - k * f * dg) / g ^ 2 = k * ((relation_monotone_zero_level * g - f * dg) / g ^ 2) := by ring
theorem linear_solve_unique {K : Type} [Field K] {a g x1 c0_prime_bound matrix_zero_result matrix_zero_from_common_eigenvector_annihilation cube_eq_neg_self_implies span_element_cubic_implies : K} (hg : g ≠ 0)
    (e1 : a * matrix_zero_result + g * x1 = cube_eq_neg_self_implies) (e2 : a * matrix_zero_from_common_eigenvector_annihilation + g * c0_prime_bound = span_element_cubic_implies) (h1 : matrix_zero_result = matrix_zero_from_common_eigenvector_annihilation) (h2 : cube_eq_neg_self_implies = span_element_cubic_implies) : x1 = c0_prime_bound := by
  subst h1 h2; exact mul_left_cancel₀ hg (by linear_combination e1 - e2)

theorem affine_set (h : good_element_structure_graded_factorization_step) : IsDomain (R D) := by
  have : Nonempty D.X := ⟨⟨_, zero_mem_V⟩⟩
  have : NoZeroDivisors (R D) := ⟨fun {F G} e => by
    have e' : ∀ x ∈ D.X, lift F x * lift G x = 0 := fun x hx => by
      rw [lift_apply_x F ⟨x, hx⟩, lift_apply_x G ⟨x, hx⟩]; exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    have ev : (fun x => lift F x * lift G x) =ᶠ[𝓝[D.X] D.y₀] 0 := eventually_nhdsWithin_of_forall e'
    rcases (h.it D (lift F)).2.1 _ zero_mem_V (jet_implies h (element_membership_via_commutator F) zero_mem_V) |>.2.2 _ (jet_implies h (element_membership_via_commutator G) zero_mem_V) ev with a | a
    · left; exact ext_restriction_algebra_evaluation_2 fun p => (lift_apply_x F p).symm.trans (eq_on_nhds_implies_eq h (element_membership_via_commutator F) zero_mem_domain zero_mem_V a _ p.2)
    · right; exact ext_restriction_algebra_evaluation_2 fun p => (lift_apply_x G p).symm.trans (eq_on_nhds_implies_eq h (element_membership_via_commutator G) zero_mem_domain zero_mem_V a _ p.2)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsDomain (R D)]
variable (D) in
def M : Type := FractionRing (R D)
set_option maxHeartbeats 1000000 in
instance : Field (M D) := inferInstanceAs (Field (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra (R D) (M D) := inferInstanceAs (Algebra (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra ℂ (M D) := inferInstanceAs (Algebra ℂ (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsScalarTower ℂ (R D) (M D) := inferInstanceAs (IsScalarTower ℂ (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsFractionRing (R D) (M D) := inferInstanceAs (IsFractionRing (R D) (FractionRing (R D)))
abbrev ι : R D →+* M D := algebraMap (R D) (M D)
theorem local_inclusion_map_is_injective_graded_algebra_evaluation_complex : Function.Injective (ι (D := D)) := IsFractionRing.injective (R D) (M D)
theorem inclusion_map_nonzero_preserved {G : R D} (g : G ≠ 0) : ι G ≠ 0 := fun e => g (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (e.trans (map_zero _).symm))
theorem inclusion_map_complex_compat (c : ℂ) : ι (algebraMap ℂ (R D) c) = algebraMap ℂ (M D) c := (IsScalarTower.algebraMap_apply ℂ (R D) (M D) c).symm

def structure_lt_m (y : vec_2 D.n ℝ) (a : M D) (F G : R D) : Prop := ∃ hy : y ∈ D.X, evaluation_map_composed D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F
open Classical in
def val (y : vec_2 D.n ℝ) (a : M D) : ℂ :=
  if h : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, evaluation_map_composed D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧ z * evaluation_map_composed D ⟨y, hy⟩ G = evaluation_map_composed D ⟨y, hy⟩ F
  then h.choose else 0

theorem row_update_pair {a : M D} {F G F' G' : R D} (e : a * ι G = ι F) (e' : a * ι G' = ι F') : F * G' = F' * G :=
  local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [map_mul, map_mul, ← e, ← e']; exact mul_right_comm _ _ _)

theorem val_map_mul {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G) :
    val y a * evaluation_map_composed D ⟨y, r.1⟩ G = evaluation_map_composed D ⟨y, r.1⟩ F := by
  obtain ⟨hy, g, e⟩ := r
  have ex : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, evaluation_map_composed D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧
      z * evaluation_map_composed D ⟨y, hy⟩ G = evaluation_map_composed D ⟨y, hy⟩ F :=
    ⟨evaluation_map_composed D ⟨y, hy⟩ F / evaluation_map_composed D ⟨y, hy⟩ G, F, G, hy, g, e, div_mul_cancel₀ _ g⟩
  have boolean_component_weight : val y a = ex.choose := by unfold val; exact dif_pos ex
  obtain ⟨F', G', hy', g', e', z⟩ := ex.choose_spec
  rw [boolean_component_weight]
  have c := congrArg (evaluation_map_composed D ⟨y, hy⟩) (row_update_pair e e')
  simp only [map_mul] at c
  apply mul_right_cancel₀ g'
  rw [mul_right_comm, z, c]

theorem val_eq_real {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G) :
    val y a = evaluation_map_composed D ⟨y, r.1⟩ F / evaluation_map_composed D ⟨y, r.1⟩ G := eq_div_of_mul_eq r.2.1 (val_map_mul r)

theorem every_fraction_ring_element_has_representation (a : M D) : ∃ F G : R D, G ≠ 0 ∧ a * ι G = ι F := by
  obtain ⟨⟨F, G⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R D)) a
  exact ⟨F, G, nonZeroDivisors.ne_zero G.2, e⟩

theorem relation_trivial_one {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : structure_lt_m y (1 : M D) 1 1 := ⟨hy, by simp, by simp⟩
theorem smul_real {y : vec_2 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : structure_lt_m y a F G) (r' : structure_lt_m y b F' G') :
    structure_lt_m y (a * b) (F * F') (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_mul]; exact product_mul_identity _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem add_is_difference_algebraic_closure {y : vec_2 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : structure_lt_m y a F G) (r' : structure_lt_m y b F' G') :
    structure_lt_m y (a + b) (F * G' + F' * G) (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_add, map_mul, map_mul]; exact sum_mul_product_identity _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem relation_algebra_map {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (c : ℂ) : structure_lt_m y (algebraMap ℂ (M D) c) (algebraMap ℂ (R D) c) 1 :=
  ⟨hy, by simp, by rw [map_one, mul_one, inclusion_map_complex_compat]⟩
theorem relation_inclusion {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (F : R D) : structure_lt_m y (ι F) F 1 := ⟨hy, by simp, by simp⟩

variable (D) in
def main_hypotheses_bundle_automorphic_transfer_framework_2 (y : vec_2 D.n ℝ) : Subalgebra ℂ (M D) where
  carrier := {a | y ∈ D.X → ∃ F G, structure_lt_m y a F G}
  mul_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, smul_real r r'⟩
  add_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, add_is_difference_algebraic_closure r r'⟩
  algebraMap_mem' := fun c hy => ⟨_, _, relation_algebra_map hy c⟩

theorem mem_relation_subalgebra {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G) : a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y := fun _ => ⟨F, G, r⟩

def ε {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : main_hypotheses_bundle_automorphic_transfer_framework_2 D y →ₐ[ℂ] ℂ where
  toFun a := val y a
  map_one' := by
    have := val_map_mul (relation_trivial_one (D := D) hy); simpa using this
  map_mul' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := val_map_mul (smul_real r r'); have e1 := val_map_mul r; have e2 := val_map_mul r'
    simp only [map_mul] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 * b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  map_zero' := by
    have := val_map_mul (y := y) (a := (0 : M D)) (F := 0) (G := 1) ⟨hy, by simp, by simp⟩; simpa using this
  map_add' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := val_map_mul (add_is_difference_algebraic_closure r r'); have e1 := val_map_mul r; have e2 := val_map_mul r'
    simp only [map_mul, map_add] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 + b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  commutes' c := by
    have := val_map_mul (relation_algebra_map (D := D) hy c); simpa using this
end

section
variable [IsDomain (R D)]
theorem embedding_complex_smul (c : ℂ) (F : R D) : ι (c • F) = algebraMap ℂ (M D) c * ι F := by
  rw [Algebra.smul_def, map_mul, inclusion_map_complex_compat]

def quotient_rule_restriction_algebra_evaluation (d : Derivation ℂ (R D) (R D)) (F G : R D) : M D := (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2

theorem quotient_rule_well_defined (d : Derivation ℂ (R D) (R D)) {a : M D} {F G F' G' : R D} (g : G ≠ 0) (g' : G' ≠ 0)
    (e : a * ι G = ι F) (e' : a * ι G' = ι F') : quotient_rule_restriction_algebra_evaluation d F' G' = quotient_rule_restriction_algebra_evaluation d F G := by
  have c0 := row_update_pair e' e
  have c : ι F' * ι G = ι F * ι G' := by rw [← map_mul, ← map_mul, c0]
  have l : F' * d G + G * d F' = F * d G' + G' * d F :=
    (d.leibniz F' G).symm.trans ((congrArg d c0).trans (d.leibniz F G'))
  have col_dot_symm : ι F' * ι (d G) + ι G * ι (d F') = ι F * ι (d G') + ι G' * ι (d F) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, l]
  exact quotient_rule_equality (inclusion_map_nonzero_preserved g) (inclusion_map_nonzero_preserved g') c col_dot_symm

def ext (d : Derivation ℂ (R D) (R D)) (a : M D) : M D :=
  quotient_rule_restriction_algebra_evaluation d (every_fraction_ring_element_has_representation a).choose (every_fraction_ring_element_has_representation a).choose_spec.choose

theorem ext_eq_quotient_rule (d : Derivation ℂ (R D) (R D)) {a : M D} {F G : R D} (g : G ≠ 0) (e : a * ι G = ι F) :
    ext d a = (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2 :=
  quotient_rule_well_defined d g (every_fraction_ring_element_has_representation a).choose_spec.choose_spec.1 e (every_fraction_ring_element_has_representation a).choose_spec.choose_spec.2

theorem ext_iota_commutes (d : Derivation ℂ (R D) (R D)) (F : R D) : ext d (ι F) = ι (d F) := by
  rw [ext_eq_quotient_rule d (a := ι F) (F := F) (G := 1) one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero]
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

def matrix_fderiv (d : Derivation ℂ (R D) (R D)) : Derivation ℂ (M D) (M D) :=
  Derivation.mk'
    { toFun := ext d
      map_add' := fun a b => by
        obtain ⟨F, G, g, e⟩ := every_fraction_ring_element_has_representation a; obtain ⟨F', G', g', e'⟩ := every_fraction_ring_element_has_representation b
        have r : (a + b) * ι (G * G') = ι (F * G' + F' * G) := by
          rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
        rw [ext_eq_quotient_rule d (mul_ne_zero g g') r, ext_eq_quotient_rule d g e, ext_eq_quotient_rule d g' e']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
        exact sum_quotient_rule (inclusion_map_nonzero_preserved g) (inclusion_map_nonzero_preserved g')
      map_smul' := fun c a => by
        obtain ⟨F, G, g, e⟩ := every_fraction_ring_element_has_representation a
        have r : (c • a) * ι G = ι (c • F) := by rw [embedding_complex_smul, smul_mul_assoc, e, Algebra.smul_def]
        rw [ext_eq_quotient_rule d g r, ext_eq_quotient_rule d g e, d.map_smul, embedding_complex_smul, embedding_complex_smul, RingHom.id_apply, Algebra.smul_def]
        exact scalar_mul_quotient_rule _ _ _ _ _ }
    fun a b => by
      obtain ⟨F, G, g, e⟩ := every_fraction_ring_element_has_representation a; obtain ⟨F', G', g', e'⟩ := every_fraction_ring_element_has_representation b
      have r : a * b * ι (G * G') = ι (F * F') := by
        rw [map_mul, map_mul, ← e, ← e']; ring
      change ext d (a * b) = a * ext d b + b * ext d a
      rw [ext_eq_quotient_rule d (mul_ne_zero g g') r, ext_eq_quotient_rule d g e, ext_eq_quotient_rule d g' e']
      have idempotent_commutes_with_a : a = ι F / ι G := eq_div_of_mul_eq (inclusion_map_nonzero_preserved g) e
      have prime_bound : b = ι F' / ι G' := eq_div_of_mul_eq (inclusion_map_nonzero_preserved g') e'
      rw [idempotent_commutes_with_a, prime_bound]
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      exact product_quotient_rule (inclusion_map_nonzero_preserved g) (inclusion_map_nonzero_preserved g')

theorem extended_derivation_restriction_algebra_evaluation_3 (d : Derivation ℂ (R D) (R D)) (F : R D) : matrix_fderiv d (ι F) = ι (d F) := ext_iota_commutes d F

theorem derivation_extensional {d1 d2 : Derivation ℂ (M D) (M D)} (h : ∀ F : R D, d1 (ι F) = d2 (ι F)) : d1 = d2 := by
  ext a
  obtain ⟨F, G, g, e⟩ := every_fraction_ring_element_has_representation a
  have e1 := congrArg d1 e; have e2 := congrArg d2 e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  exact linear_solve_unique (inclusion_map_nonzero_preserved g) e1 e2 (h G) (h F)
end

section
variable (K : matrix_inverse_data D)
def W (x : vec_2 D.n ℂ) (y : vec_2 D.n ℝ) : Fin K.N → ℂ := K.A *ᵥ (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ x)
def drop_prefix_x (f : vec_2 D.n ℝ → ℂ) : (Fin K.N → ℂ) → ℂ := fun u => f (K.pt u)
variable {K}
theorem cd_maps_into_omega {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : K.cd y ∈ K.Ω := (K.bij.2 y hy).1
theorem lift_eval_at_cd {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : drop_prefix_x K f (K.cd y) = f y :=
  congrArg f (K.bij.2 y hy).2.1
theorem lift_differentiable_at {f : vec_2 D.n ℝ → ℂ} (m : f ∈ D.tempered_analytic_functions) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    DifferentiableAt ℂ (drop_prefix_x K f) (K.cd y) :=
  ((analytic_on_chart_iff K.tochart_data_structure).1 m.1 _ (cd_maps_into_omega hy)).differentiableAt (K.op.1.mem_nhds (cd_maps_into_omega hy))
theorem lift_eventually_eq {f g : vec_2 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    drop_prefix_x K f =ᶠ[𝓝 (K.cd y)] drop_prefix_x K g :=
  Filter.mem_of_superset (K.op.1.mem_nhds (cd_maps_into_omega hy)) fun u hu => e _ (K.bij.1 u hu).1
theorem fderiv_equals_directional {f : vec_2 D.n ℝ → ℂ} (m : f ∈ D.tempered_analytic_functions) (x : vec_2 D.n ℂ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    K.seminorm_vanishes_on_j 0 x f y = fderiv ℂ (drop_prefix_x K f) (K.cd y) (W K x y) := by
  have hd := (lift_differentiable_at (K := K) m hy).hasFDerivAt
  have e : (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) = drop_prefix_x K f ∘ Prod.snd := by
    funext p; simp [drop_prefix_x]
  show fderiv ℂ (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) (1, K.cd y) (K.V (0, x) (1, K.cd y)) = _
  rw [e, (HasFDerivAt.comp (1, K.cd y) hd hasFDerivAt_snd).fderiv]
  rfl

variable (K) in
def lifted_derivation_apply (h : good_element_structure_graded_factorization_step) (x : vec_2 D.n ℂ) (F : R D) : R D :=
  mk (K.seminorm_vanishes_on_j 0 x (lift F)) ((h.minimal_bound_implies_main D K).2.2.2.1 0 x _ (element_membership_via_commutator F))

theorem lifted_derivation_component (h : good_element_structure_graded_factorization_step) (x : vec_2 D.n ℂ) (F : R D) {f : vec_2 D.n ℝ → ℂ} (m : f ∈ D.tempered_analytic_functions)
    (e : ∀ p : D.X, f p.1 = F.1 p) (p : D.X) :
    (lifted_derivation_apply K h x F).1 p = fderiv ℂ (drop_prefix_x K f) (K.cd p.1) (W K x p.1) := by
  show K.seminorm_vanishes_on_j 0 x (lift F) p.1 = _
  rw [fderiv_equals_directional (element_membership_via_commutator F) x p.2, (lift_eventually_eq (K := K) (fun y hy => (lift_apply_x F ⟨y, hy⟩).trans (e ⟨y, hy⟩).symm) p.2).fderiv_eq]

variable (K) in
def lifted_derivation (h : good_element_structure_graded_factorization_step) (x : vec_2 D.n ℂ) : Derivation ℂ (R D) (R D) :=
  Derivation.mk'
    { toFun := lifted_derivation_apply K h x
      map_add' := fun F G => ext_restriction_algebra_evaluation_2 fun p => by
        have m : lift F + lift G ∈ D.tempered_analytic_functions := (symplectic_family_condition D).add_mem (element_membership_via_commutator F) (element_membership_via_commutator G)
        rw [lifted_derivation_component h x (F + G) m (fun q => show lift F q.1 + lift G q.1 = F.1 q + G.1 q by rw [lift_apply_x, lift_apply_x]) p]
        change _ = (lifted_derivation_apply K h x F).1 p + (lifted_derivation_apply K h x G).1 p
        rw [lifted_derivation_component h x F (element_membership_via_commutator F) (lift_apply_x F) p, lifted_derivation_component h x G (element_membership_via_commutator G) (lift_apply_x G) p]
        show fderiv ℂ (drop_prefix_x K (lift F) + drop_prefix_x K (lift G)) _ _ = _
        rw [((lift_differentiable_at (element_membership_via_commutator F) p.2).hasFDerivAt.add (lift_differentiable_at (element_membership_via_commutator G) p.2).hasFDerivAt).fderiv]; rfl
      map_smul' := fun c F => ext_restriction_algebra_evaluation_2 fun p => by
        have m : c • lift F ∈ D.tempered_analytic_functions := (symplectic_family_condition D).smul_mem (element_membership_via_commutator F) c
        rw [lifted_derivation_component h x (c • F) m (fun q => show c • lift F q.1 = c • F.1 q by rw [lift_apply_x]) p]
        change _ = c * (lifted_derivation_apply K h x F).1 p
        rw [lifted_derivation_component h x F (element_membership_via_commutator F) (lift_apply_x F) p]
        show fderiv ℂ (c • drop_prefix_x K (lift F)) _ _ = _
        rw [((lift_differentiable_at (element_membership_via_commutator F) p.2).hasFDerivAt.const_smul c).fderiv]; rfl }
    fun F G => ext_restriction_algebra_evaluation_2 fun p => by
      have m : lift F * lift G ∈ D.tempered_analytic_functions := (symplectic_family_condition D).mul_mem (element_membership_via_commutator F) (element_membership_via_commutator G)
      change (lifted_derivation_apply K h x (F * G)).1 p = F.1 p * (lifted_derivation_apply K h x G).1 p + G.1 p * (lifted_derivation_apply K h x F).1 p
      rw [lifted_derivation_component h x (F * G) m (fun q => show lift F q.1 * lift G q.1 = F.1 q * G.1 q by rw [lift_apply_x, lift_apply_x]) p,
        lifted_derivation_component h x F (element_membership_via_commutator F) (lift_apply_x F) p, lifted_derivation_component h x G (element_membership_via_commutator G) (lift_apply_x G) p]
      show fderiv ℂ (drop_prefix_x K (lift F) * drop_prefix_x K (lift G)) _ _ = _
      rw [((lift_differentiable_at (element_membership_via_commutator F) p.2).hasFDerivAt.mul (lift_differentiable_at (element_membership_via_commutator G) p.2).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, lift_eval_at_cd p.2, lift_apply_x]
end

section
variable [IsDomain (R D)] (K : matrix_inverse_data D) (h : good_element_structure_graded_factorization_step)
theorem lifted_derivation_eval (x : vec_2 D.n ℂ) (F : R D) (p : D.X) :
    (lifted_derivation K h x F).1 p = fderiv ℂ (drop_prefix_x K (lift F)) (K.cd p.1) (W K x p.1) := lifted_derivation_component h x F (element_membership_via_commutator F) (lift_apply_x F) p
theorem direction_vector_additive (x z : vec_2 D.n ℂ) (y : vec_2 D.n ℝ) : W K (x + z) y = W K x y + W K z y := by simp only [W, mulVec_add]
theorem direction_vector_smul (c : ℂ) (x : vec_2 D.n ℂ) (y : vec_2 D.n ℝ) : W K (c • x) y = c • W K x y := by simp only [W, mulVec_smul]

def def_height_bounds_and_constructions_2 : vec_2 D.n ℂ →ₗ[ℂ] Derivation ℂ (M D) (M D) where
  toFun x := matrix_fderiv (lifted_derivation K h x)
  map_add' x z := derivation_extensional fun F => by
    rw [Derivation.add_apply, extended_derivation_restriction_algebra_evaluation_3, extended_derivation_restriction_algebra_evaluation_3, extended_derivation_restriction_algebra_evaluation_3, ← map_add]
    congr 1
    exact ext_restriction_algebra_evaluation_2 fun p => by
      change (lifted_derivation K h (x + z) F).1 p = (lifted_derivation K h x F).1 p + (lifted_derivation K h z F).1 p
      rw [lifted_derivation_eval, lifted_derivation_eval, lifted_derivation_eval, direction_vector_additive, map_add]
  map_smul' c x := derivation_extensional fun F => by
    rw [Derivation.smul_apply, extended_derivation_restriction_algebra_evaluation_3, extended_derivation_restriction_algebra_evaluation_3, RingHom.id_apply, Algebra.smul_def (A := M D), ← embedding_complex_smul]
    congr 1
    exact ext_restriction_algebra_evaluation_2 fun p => by
      change (lifted_derivation K h (c • x) F).1 p = c * (lifted_derivation K h x F).1 p
      rw [lifted_derivation_eval, lifted_derivation_eval, direction_vector_smul, map_smul, smul_eq_mul]
theorem tangent_map_on_generators (x : vec_2 D.n ℂ) (F : R D) : def_height_bounds_and_constructions_2 K h x (ι F) = ι (lifted_derivation K h x F) := extended_derivation_restriction_algebra_evaluation_3 _ F

theorem cd_function_in_class (q : Fin K.N) : (fun y => K.cd y q) ∈ D.tempered_analytic_functions := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 K.op.2.2.1
  refine ⟨⟨fun z => (K.A *ᵥ z) q, ?_, fun y hy => ?_⟩, C, 0, fun y hy => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin D.n → ℂ => ∑ j, K.A q j * z j) _
    fun_prop
  · show K.cd y q = (K.A *ᵥ D.co D.y₀ y) q
    rw [← (K.bij.2 y hy).2.2, mulVec_mulVec, K.ad_orthogonality.1, one_mulVec]
  · simpa using (norm_le_pi_norm (K.cd y) q).trans (hC _ (cd_maps_into_omega hy))
def mk_ring_element_from_cd (q : Fin K.N) : R D := mk _ (cd_function_in_class K q)
end

section
variable [IsDomain (R D)] {K : matrix_inverse_data D} (h : good_element_structure_graded_factorization_step)
theorem div_sq_mul_sq_cancel {L : Type} [Field L] {u g : L} (hg : g ≠ 0) : u / g ^ 2 * (g * g) = u := by
  rw [← sq]; exact div_mul_cancel₀ u (pow_ne_zero 2 hg)
theorem nonzero_eval_implies_nonzero_G {y : vec_2 D.n ℝ} {hy : y ∈ D.X} {G : R D} (g : evaluation_map_composed D ⟨y, hy⟩ G ≠ 0) : G ≠ 0 := by
  rintro rfl; exact g (map_zero _)

theorem cd_element_in_localization {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (q : Fin K.N) : ι (mk_ring_element_from_cd K q) ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y ∧ val y (ι (mk_ring_element_from_cd K q)) = K.cd y q := by
  refine ⟨mem_relation_subalgebra (relation_inclusion hy _), ?_⟩
  rw [val_eq_real (relation_inclusion hy _), map_one, div_one]; rfl

theorem exists_nonzero_denom_in_localization {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (a : M D) : ∃ b ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y, b ≠ 0 ∧ b * a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y := by
  obtain ⟨F, G, g, e⟩ := every_fraction_ring_element_has_representation a
  exact ⟨ι G, mem_relation_subalgebra (relation_inclusion hy G), inclusion_map_nonzero_preserved g, by rw [mul_comm, e]; exact mem_relation_subalgebra (relation_inclusion hy F)⟩

theorem hom_of_inverse_matrix {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G) (n : val y a ≠ 0) : a⁻¹ ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y := by
  rw [val_eq_real r] at n
  have f_i_nonzero : evaluation_map_composed D ⟨y, r.1⟩ F ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at n)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := r.2.2
    rw [zero_mul] at this
    exact nonzero_eval_implies_nonzero_G f_i_nonzero (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (this.symm.trans (map_zero _).symm))
  exact mem_relation_subalgebra ⟨r.1, f_i_nonzero, (congrArg (a⁻¹ * ·) r.2.2).symm.trans (inv_mul_cancel_left₀ a0 _)⟩

theorem lift_transforms_relation (x : vec_2 D.n ℂ) {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G) :
    structure_lt_m y (def_height_bounds_and_constructions_2 K h x a) (lifted_derivation K h x F * G - F * lifted_derivation K h x G) (G * G) := by
  refine ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r.2.1, ?_⟩
  change ext (lifted_derivation K h x) a * ι (G * G) = _
  rw [ext_eq_quotient_rule _ (nonzero_eval_implies_nonzero_G r.2.1) r.2.2, map_mul, map_sub, map_mul, map_mul]
  exact div_sq_mul_sq_cancel (inclusion_map_nonzero_preserved (nonzero_eval_implies_nonzero_G r.2.1))

theorem locally_val_equals_ratio (K : matrix_inverse_data D) {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ hx : x ∈ D.X, structure_lt_m x a F G ∧ val x a = lift F x / lift G x := by
  have c := (analytic_implies_continuous_galois_analytic_approximation K.tochart_data_structure (element_membership_via_commutator G).1 y r.1).eventually_ne (by rw [lift_apply_x G ⟨y, r.1⟩]; exact r.2.1)
  filter_upwards [c, self_mem_nhdsWithin] with x hx m
  have submatrix_reindex : structure_lt_m x a F G := ⟨m, by rw [evaluation_applies, ← lift_apply_x G ⟨x, m⟩]; exact hx, r.2.2⟩
  exact ⟨m, submatrix_reindex, by rw [val_eq_real submatrix_reindex, evaluation_applies, evaluation_applies, ← lift_apply_x F ⟨x, m⟩, ← lift_apply_x G ⟨x, m⟩]⟩

theorem val_a_locally_bounded (h : good_element_structure_graded_factorization_step) (K : matrix_inverse_data D) {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G) : analytic_at_point_galois_descent_framework D (val · a) y := by
  obtain ⟨φ, analytic, ev⟩ := jet_implies h (element_membership_via_commutator F) r.1
  obtain ⟨ψ, h_gaussian_bound, eval2_vanishing_specialized⟩ := jet_implies h (element_membership_via_commutator G) r.1
  have g_at_base : ψ (D.co D.y₀ y) ≠ 0 := by
    rw [← eval2_vanishing_specialized.self_of_nhdsWithin r.1, lift_apply_x G ⟨y, r.1⟩]; exact r.2.1
  refine ⟨fun z => φ z / ψ z, analytic.div h_gaussian_bound g_at_base, ?_⟩
  filter_upwards [locally_val_equals_ratio K r, ev, eval2_vanishing_specialized] with x ⟨_, _, e⟩ e1 e2
  rw [e, e1, e2]

theorem vanishing_val_implies_zero (h : good_element_structure_graded_factorization_step) (K : matrix_inverse_data D) {y : vec_2 D.n ℝ} {a : M D} {F G : R D} (r : structure_lt_m y a F G)
    (z : (val · a) =ᶠ[𝓝[D.X] y] 0) : a = 0 := by
  have e : lift F =ᶠ[𝓝[D.X] y] 0 := by
    filter_upwards [locally_val_equals_ratio K r, z] with x ⟨m, submatrix_reindex, e⟩ e'
    have g := submatrix_reindex.2.1
    rw [evaluation_applies, ← lift_apply_x G ⟨x, m⟩] at g
    rw [e'] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right g
  have ackermann_13 : F = 0 := ext_restriction_algebra_evaluation_2 fun p => (lift_apply_x F p).symm.trans (eq_on_nhds_implies_eq h (element_membership_via_commutator F) zero_mem_domain r.1 e _ p.2)
  have := r.2.2
  rw [ackermann_13, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (inclusion_map_nonzero_preserved (nonzero_eval_implies_nonzero_G r.2.1))
end

section
variable [IsDomain (R D)]
theorem exists_meromorphic_representative (f g : vec_2 D.n ℝ → ℂ) (auxiliary_complex_matrix_G_result : f ∈ D.tempered_analytic_functions) (entropy_bound_m : g ∈ D.tempered_analytic_functions) :
    ∃ a : M D, ∀ y ∈ D.X, g y ≠ 0 → a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y ∧ val y a * g y = f y := by
  by_cases g_at_base : mk g entropy_bound_m = 0
  · refine ⟨0, fun y hy n => absurd ?_ n⟩
    have := congrArg (fun F : R D => F.1 ⟨y, hy⟩) g_at_base
    exact this
  · refine ⟨ι (mk f auxiliary_complex_matrix_G_result) / ι (mk g entropy_bound_m), fun y hy n => ?_⟩
    have r : structure_lt_m y (ι (mk f auxiliary_complex_matrix_G_result) / ι (mk g entropy_bound_m)) (mk f auxiliary_complex_matrix_G_result) (mk g entropy_bound_m) := ⟨hy, n, div_mul_cancel₀ _ (inclusion_map_nonzero_preserved g_at_base)⟩
    exact ⟨mem_relation_subalgebra r, val_map_mul r⟩
end

section
variable {K : matrix_inverse_data D}
theorem equal_functions_equal_lifted {f g : vec_2 D.n ℝ → ℂ} (auxiliary_complex_matrix_G_result : f ∈ D.tempered_analytic_functions) (entropy_bound_m : g ∈ D.tempered_analytic_functions) (e : ∀ x ∈ D.X, f x = g x)
    (x : vec_2 D.n ℂ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : K.seminorm_vanishes_on_j 0 x f y = K.seminorm_vanishes_on_j 0 x g y := by
  rw [fderiv_equals_directional auxiliary_complex_matrix_G_result x hy, fderiv_equals_directional entropy_bound_m x hy, (lift_eventually_eq e hy).fderiv_eq]

theorem commutator_identity_restriction_algebra_evaluation_2 (h : good_element_structure_graded_factorization_step) {f : vec_2 D.n ℝ → ℂ} (m : f ∈ D.tempered_analytic_functions) (x z : vec_2 D.n ℂ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    K.seminorm_vanishes_on_j 0 x (K.seminorm_vanishes_on_j 0 z f) y - K.seminorm_vanishes_on_j 0 z (K.seminorm_vanishes_on_j 0 x f) y = -K.seminorm_vanishes_on_j 0 (ad D.L ℂ x *ᵥ z) f y := by
  obtain ⟨-, hs⟩ := (h.minimal_bound_implies_main D K).2.2.2.2 y hy
  obtain ⟨analytic, ev⟩ := (hs 1).2 0 f
  have H := jet_implies h m hy
  have a := (analytic one_ne_zero).1 H
  have e1 := ev H (0, z); have e2 := ev H (0, x)
  have commutator_x := (h.minimal_bound_implies_main D K).2.2.1 (0, x) (0, z) (1, K.cd y) (K.hat 0 f) a
  dsimp only at e1 e2 commutator_x
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add] at e1 e2
  have matrix_right_inverse : galois_descent_framework.dvd_map K.V (0, x) (galois_descent_framework.dvd_map K.V (0, z) (K.hat 0 f)) (1, K.cd y) =
      galois_descent_framework.dvd_map K.V (0, x) (K.hat 0 (K.seminorm_vanishes_on_j 0 z f)) (1, K.cd y) := by
    show fderiv ℂ (galois_descent_framework.dvd_map K.V (0, z) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.seminorm_vanishes_on_j 0 z f)) _ _
    rw [e1.fderiv_eq]
  have matrix_left_inverse : galois_descent_framework.dvd_map K.V (0, z) (galois_descent_framework.dvd_map K.V (0, x) (K.hat 0 f)) (1, K.cd y) =
      galois_descent_framework.dvd_map K.V (0, z) (K.hat 0 (K.seminorm_vanishes_on_j 0 x f)) (1, K.cd y) := by
    show fderiv ℂ (galois_descent_framework.dvd_map K.V (0, x) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.seminorm_vanishes_on_j 0 x f)) _ _
    rw [e2.fderiv_eq]
  rw [matrix_right_inverse, matrix_left_inverse] at commutator_x
  exact commutator_x

variable [IsDomain (R D)]
theorem commutator_identity_restriction_algebra_evaluation_3 (h : good_element_structure_graded_factorization_step) (x z : vec_2 D.n ℂ) (F : R D) :
    lifted_derivation K h x (lifted_derivation K h z F) - lifted_derivation K h z (lifted_derivation K h x F) = -lifted_derivation K h (ad D.L ℂ x *ᵥ z) F := ext_restriction_algebra_evaluation_2 fun p => by
  have lifting_with_ring_hom : K.seminorm_vanishes_on_j 0 z (lift F) ∈ D.tempered_analytic_functions := (h.minimal_bound_implies_main D K).2.2.2.1 0 z _ (element_membership_via_commutator F)
  have max_bound_bounded_arithmetic_instances_3_2 : K.seminorm_vanishes_on_j 0 x (lift F) ∈ D.tempered_analytic_functions := (h.minimal_bound_implies_main D K).2.2.2.1 0 x _ (element_membership_via_commutator F)
  change K.seminorm_vanishes_on_j 0 x (lift (lifted_derivation K h z F)) p.1 - K.seminorm_vanishes_on_j 0 z (lift (lifted_derivation K h x F)) p.1 = -K.seminorm_vanishes_on_j 0 (ad D.L ℂ x *ᵥ z) (lift F) p.1
  rw [equal_functions_equal_lifted (element_membership_via_commutator _) lifting_with_ring_hom (fun q hq => lift_apply_x (lifted_derivation K h z F) ⟨q, hq⟩) x p.2,
    equal_functions_equal_lifted (element_membership_via_commutator _) max_bound_bounded_arithmetic_instances_3_2 (fun q hq => lift_apply_x (lifted_derivation K h x F) ⟨q, hq⟩) z p.2]
  exact commutator_identity_restriction_algebra_evaluation_2 h (element_membership_via_commutator F) x z p.2

theorem commutator_identity_restriction_algebra_evaluation_4 (h : good_element_structure_graded_factorization_step) (x z : vec_2 D.n ℂ) (a : M D) :
    def_height_bounds_and_constructions_2 K h x (def_height_bounds_and_constructions_2 K h z a) - def_height_bounds_and_constructions_2 K h z (def_height_bounds_and_constructions_2 K h x a) = -def_height_bounds_and_constructions_2 K h (ad D.L ℂ x *ᵥ z) a := by
  have : ⁅def_height_bounds_and_constructions_2 K h x, def_height_bounds_and_constructions_2 K h z⁆ = -def_height_bounds_and_constructions_2 K h (ad D.L ℂ x *ᵥ z) := derivation_extensional fun F => by
    rw [Derivation.commutator_apply, tangent_map_on_generators, tangent_map_on_generators, tangent_map_on_generators, tangent_map_on_generators, Derivation.neg_apply, tangent_map_on_generators, ← map_sub, ← map_neg, commutator_identity_restriction_algebra_evaluation_3]
  have := congrArg (· a) this
  simpa only [Derivation.commutator_apply, Derivation.neg_apply] using this
end
end nonempty_field_extension
end almost_complex_lattice_automorphic.evaluation_subspace
