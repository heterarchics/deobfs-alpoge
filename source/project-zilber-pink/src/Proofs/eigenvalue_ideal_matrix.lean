import Proofs.lattice_frame_cone
import Proofs.adic_lift_augmentation_ideal
import Proofs.adic_fixed_point_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
open MvPowerSeries almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.L Matrix Ideal.Quotient Topology
open Filter hiding mk

variable {D : data_bundle_almost_complex_lattice_automorphic} {differential_matrix_data : D.galois_descent_data_approximation_admissibility} {s : approx_condition_A} {K : IntermediateField ℚ ℂ} {N k : ℕ} {g : matrix_degree_bounded.tale_data_structure differential_matrix_data s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ ψ' : g.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ} {Y Y' G : sq_matrix s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)}
theorem h_mu_property {B : Type} [CommRing B] (j : ℂ →+* B) : hypothesis_structure_nonzero_weights s.H s.μ B :=
  hypothesis_structure_nonzero_weights.map (A := ℚ) ⟨s.hH.1.transpose_relation.isUnit, by norm_num, fun i => by
    have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ (j.comp (algebraMap ℚ ℂ))
theorem weight_dot_product_equals_neg_one (j : Fin s.s.m) : s.H.wt (s.s.low j).1 ⬝ᵥ s.μ = -1 := by
  have := s.hH.2.2 (s.s.low j).1; rw [(s.s.low j).2] at this; simpa [add_eq_zero_iff_eq_neg] using this
section
variable {B : Type} [CommRing B] {I I' : Ideal B} {n : ℕ} {P Q : sq_matrix n B}
theorem product_in_matrix_ideal (a : P ∈ I.matrix _) (b : Q ∈ I'.matrix _) : P * Q ∈ (I * I').matrix _ := fun i j =>
  show ∑ l, P i l * Q l j ∈ I * I' from sum_mem fun l _ => Ideal.mul_mem_mul (a i l) (b l j)
theorem ad_in_matrix_ideal {v : vec_2 s.s.N B} (a : ∀ c, v c ∈ I) : ad s.H.L B v ∈ I.matrix _ := fun i j =>
  ad_formula_weight_support_and_adic_conditions v i j ▸ sum_mem fun c _ => Ideal.mul_mem_right _ _ (a c)
end
theorem difference_in_ideal_matrix (h : Y.map constantCoeff = Y'.map constantCoeff) : Y - Y' ∈ (irrelevant_ideal σ ℂ).matrix _ := fun i j =>
  image_membership_equiv.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ h i j)))
omit [Fintype σ] in
theorem one_maps_to_one_adic_lift_augmentation_ideal : (1 : sq_matrix s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)).map constantCoeff = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable (g) in
def subring_def (δ : Derivation ℂ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) (ψ : g.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (Y : sq_matrix s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) : Prop :=
  Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
theorem derivation_condition_preserved_under_comp (h : ∀ i, subring_def g (pderiv i) ψ Y) {η : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ} (l : commutes_with_ad η) (δ : Derivation ℂ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ)) :
    subring_def g δ (η.comp ψ) (Y.map η) := by
  have : (Y.map η).map δ = ∑ i, δ (η (X i)) • (Y.map (pderiv i)).map η := Matrix.ext fun a b => by
    rw [Matrix.sum_apply]; exact l.error_bound_for_injective_evaluation δ _
  unfold subring_def at h ⊢
  simp only [this, h, Matrix.map_mul, ← map_ad_map, ← smul_mul_assoc, ← ad_smul_linear_bilinear_symplectic_bounds, ← Finset.sum_mul, ← ad_finset_sum]
  congr 2; funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul,
    fun j => l.error_bound_for_injective_evaluation δ (ψ (g.t j)), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem partial_deriv_implies_general_deriv (h : ∀ i, subring_def g (pderiv i) ψ Y) (δ : Derivation ℂ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) : subring_def g δ ψ Y :=
  derivation_condition_preserved_under_comp h (η := .id _) ⟨fun _ => rfl, fun _ => rfl⟩ δ
theorem difference_in_ideal_power_adic_lift_augmentation_ideal_3 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ irrelevant_ideal σ ℂ) (t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ irrelevant_ideal σ ℂ ^ k) (r) :
    ψ r - ψ' r ∈ irrelevant_ideal σ ℂ ^ k :=
  ring_hom_equality_mod_nilpotent g.etale_and_subring (MvPolynomial.ringHom_ext (by simp [o]) fun j => by simpa using Ideal.Quotient.eq.2 (t j)) h r
theorem le_one_of_le_enum (kappa_injective : k ≠ 0) (h : ∀ r, ψ r - ψ' r ∈ irrelevant_ideal σ ℂ ^ k) (one_le_y_x : Y.map constantCoeff = 1) (y : Y - Y' ∈ (irrelevant_ideal σ ℂ ^ k).matrix _)
    (e : subring_def g (euler_operator σ) ψ Y) (e' : subring_def g (euler_operator σ) ψ' Y') :
    Y - Y' - ad s.H.L _ (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) ∈ (irrelevant_ideal σ ℂ ^ (k + 1)).matrix _ := by
  unfold subring_def at e e'
  have a : ∀ c, (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ irrelevant_ideal σ ℂ ^ k := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)
  have b : ∀ c, (∑ j, euler_operator σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) c ∈ irrelevant_ideal σ ℂ := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (euler_operator_maps_to_augmentation_ideal _)
  have c : ∀ c, ((∑ j, euler_operator σ (ψ (g.t j)) • fun c => ψ (g.A j c)) - (∑ j, euler_operator σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) -
      (k : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) • ∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ irrelevant_ideal σ ℂ ^ (k + 1) := fun c => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_mem fun j _ => (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (ψ (g.A j c)) _ (euler_operator_ideal_shift (h (g.t j))))
      (ideal_mul_power_increments (euler_operator_maps_to_augmentation_ideal (ψ' (g.t j))) (h (g.A j c))))
    rw [map_sub]; ring
  have d : (Y - Y').map (euler_operator σ) - (k : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) • (Y - Y') ∈ (irrelevant_ideal σ ℂ ^ (k + 1)).matrix _ := fun i j => euler_operator_ideal_shift (y i j)
  have a' := product_in_matrix_ideal (ad_in_matrix_ideal a) (difference_in_ideal_matrix (one_le_y_x.trans one_maps_to_one_adic_lift_augmentation_ideal.symm))
  have b' := product_in_matrix_ideal (ad_in_matrix_ideal b) y
  have c' := product_in_matrix_ideal (I' := ⊤) (Q := Y) (ad_in_matrix_ideal c) fun _ _ => trivial
  rw [← pow_succ] at a'; rw [← pow_succ'] at b'; rw [Ideal.mul_top, ad_subtractive_simultaneous_diagonalization_lie, ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds] at c'
  rw [Matrix.map_sub _ (map_sub _), e, e'] at d
  intro i j
  refine (Ideal.unit_mul_mem_iff_mem _ (map_natCast (C : ℂ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) k ▸ (Nat.cast_ne_zero.2 kappa_injective).isUnit.map C)).1
    ((congrArg (· ∈ _) ?_).mp (add_mem (sub_mem (add_mem (b' i j) (c' i j)) (d i j)) (Ideal.mul_mem_left _ (k : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (a' i j))))
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem approximate_function (kappa_injective : k ≠ 0) (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ irrelevant_ideal σ ℂ ^ k) (one_le_y_x : Y.map constantCoeff = 1)
    (y : Y - Y' ∈ (irrelevant_ideal σ ℂ ^ k).matrix _) (e : subring_def g (euler_operator σ) ψ Y) (e' : subring_def g (euler_operator σ) ψ' Y')
    (f : strict_weight_vanishing s.H s.μ ((Y - Y').map (mk (irrelevant_ideal σ ℂ ^ (k + 1))))) :
    (∀ r, ψ r - ψ' r ∈ irrelevant_ideal σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (irrelevant_ideal σ ℂ ^ (k + 1)).matrix _ := by
  have a := le_one_of_le_enum kappa_injective h one_le_y_x y e e'
  rw [show (Y - Y').map (mk _) = (ad s.H.L _ _).map (mk _) from Matrix.ext fun i j => Ideal.Quotient.eq.2 (a i j), ← map_ad_map] at f
  have u := ((isUnit_iff_isUnit_det _).2 g.global_lift_condition).map ((mk (irrelevant_ideal σ ℂ ^ (k + 1))).comp ψ).mapMatrix
  have t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ irrelevant_ideal σ ℂ ^ (k + 1) := fun j => eq_zero_iff_mem.1 (congrFun (vecMul_injective_of_isUnit u
    (a₁ := fun j => mk _ (ψ (g.t j) - ψ' (g.t j))) (a₂ := 0) ((funext fun i => by_contra fun n => by
      have : 0 ≤ s.H.wt _ ⬝ᵥ s.μ := (h_mu_property ((mk _).comp C)).e2_matrix_product (iff_nonneg.1 f) (s.s.low i).1 fun z => n (by
        simpa [vecMul, dotProduct] using z)
      have := weight_dot_product_equals_neg_one i; omega).trans (zero_vecMul _).symm)) j)
  refine ⟨difference_in_ideal_power_adic_lift_augmentation_ideal_3 o (fun r => Ideal.pow_le_self kappa_injective (h r)) t, sub_add_cancel (Y - Y') _ ▸ add_mem a (ad_in_matrix_ideal fun c => ?_)⟩
  rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (t j)
theorem is_lift_unique (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, constantCoeff (ψ r) = constantCoeff (ψ' r)) (y : Y.map constantCoeff = 1)
    (y' : Y'.map constantCoeff = 1) (e : subring_def g (euler_operator σ) ψ Y) (e' : subring_def g (euler_operator σ) ψ' Y') (u : G.map constantCoeff = 1)
    (f : strict_weight_vanishing s.H s.μ (Y * G)) (f' : strict_weight_vanishing s.H s.μ (Y' * G)) : ψ = ψ' := by
  have : ∀ k, (∀ r, ψ r - ψ' r ∈ irrelevant_ideal σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (irrelevant_ideal σ ℂ ^ (k + 1)).matrix _ := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact ⟨fun r => image_membership_equiv.2 (by rw [map_sub, h, sub_self]), difference_in_ideal_matrix (y.trans y'.symm)⟩
    | succ k ih =>
      refine approximate_function k.succ_ne_zero o ih.1 y ih.2 e e' fun i j l => eq_zero_iff_mem.2 ?_
      have := product_in_matrix_ideal ih.2 (difference_in_ideal_matrix (one_maps_to_one_adic_lift_augmentation_ideal.trans u.symm)) i j
      rwa [← pow_succ, mul_sub, mul_one, sub_mul, Matrix.sub_apply, Matrix.sub_apply (Y * G), f i j l, f' i j l, sub_self,
        sub_zero] at this
  exact RingHom.ext fun r => sub_eq_zero.1 (krull_intersection_zero exists_compl_x fun k => Ideal.pow_le_pow_right k.le_succ ((this k).1 r))
omit [Fintype σ] in
theorem ex_map_constant_coeff_eq_one {W : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)} (h : ∀ i, constantCoeff (W i) = 0) : (ex s.H W).map constantCoeff = 1 := by
  rw [(h_mu_property (s := s) C).ex_base_change, show constantCoeff ∘ W = 0 from funext h]; simp [ex, ad_zero_simultaneous_diagonalization_lie]
theorem power_series_uniqueness_instance : power_series_uniqueness_field_extension_approximation := fun _ _ _ _ _ _ _ _ _ h o ⟨_, y, f, e⟩ ⟨_, y', f', e'⟩ =>
  is_lift_unique (σ := Unit) o h y y' (partial_deriv_implies_general_deriv (fun _ => e) _) (partial_deriv_implies_general_deriv (fun _ => e') _)
    (ex_map_constant_coeff_eq_one fun _ => (map_mul _ _ _).trans (mul_eq_zero_of_left (constantCoeff_X ()) _)) f f'

def matrix_entrywise_analytic_complex_structure_analytic_matrices : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg
def ev (z : ℂ) : matrix_entrywise_analytic_complex_structure_analytic_matrices →+* ℂ := (Pi.evalRingHom _ z).comp matrix_entrywise_analytic_complex_structure_analytic_matrices.subtype
def cons_bit : ℂ →+* matrix_entrywise_analytic_complex_structure_analytic_matrices := (Pi.constRingHom ℂ ℂ).codRestrict matrix_entrywise_analytic_complex_structure_analytic_matrices fun _ => analyticAt_const
def deriv_analytic (a : matrix_entrywise_analytic_complex_structure_analytic_matrices) : matrix_entrywise_analytic_complex_structure_analytic_matrices := ⟨deriv a.1, AnalyticAt.deriv a.2⟩
def spec_condition_a : matrix_entrywise_analytic_complex_structure_analytic_matrices →+ PowerSeries ℂ := .mk' (fun a => PowerSeries.mk fun n => iteratedDeriv n a.1 0 / n.factorial) fun a b =>
  PowerSeries.ext fun n => by simp [iteratedDeriv_add (AnalyticAt.contDiffAt a.2) (AnalyticAt.contDiffAt b.2), add_div]
theorem power_series_coeff_formula_adic_lift_augmentation_ideal (a : matrix_entrywise_analytic_complex_structure_analytic_matrices) (n : ℕ) : PowerSeries.coeff n (spec_condition_a a) = iteratedDeriv n a.1 0 / n.factorial := by simp [spec_condition_a]
theorem power_series_injective_on_germ {a b : matrix_entrywise_analytic_complex_structure_analytic_matrices} (h : ∀ᶠ z in 𝓝 0, ev z a = ev z b) : spec_condition_a a = spec_condition_a b := PowerSeries.ext fun n => by
  rw [power_series_coeff_formula_adic_lift_augmentation_ideal, power_series_coeff_formula_adic_lift_augmentation_ideal, EventuallyEq.iteratedDeriv_eq (f := a.1) (g := b.1) n h]
theorem deriv_matches_power_series_derivative (a : matrix_entrywise_analytic_complex_structure_analytic_matrices) : spec_condition_a (deriv_analytic a) = PowerSeries.derivative (spec_condition_a a) := PowerSeries.ext fun n => by
  rw [PowerSeries.coeff_derivative, power_series_coeff_formula_adic_lift_augmentation_ideal, power_series_coeff_formula_adic_lift_augmentation_ideal, iteratedDeriv_succ', Nat.factorial_succ, deriv_analytic]; push_cast; field_simp
theorem constant_coeff_is_evaluation (a : matrix_entrywise_analytic_complex_structure_analytic_matrices) : PowerSeries.constantCoeff (spec_condition_a a) = ev 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, power_series_coeff_formula_adic_lift_augmentation_ideal]; simp [ev]
theorem const_maps_to_C (c : ℂ) : spec_condition_a (cons_bit c) = PowerSeries.C c := PowerSeries.derivative.ext (by
  rw [← deriv_matches_power_series_derivative, show deriv_analytic (cons_bit c) = 0 from Subtype.ext (deriv_const' c), map_zero, PowerSeries.derivative_C]) (constant_coeff_is_evaluation _)
def T : matrix_entrywise_analytic_complex_structure_analytic_matrices →+* PowerSeries ℂ where
  __ := spec_condition_a
  map_one' := const_maps_to_C 1
  map_mul' a b := PowerSeries.ext fun n => show PowerSeries.coeff n (spec_condition_a (a * b)) = PowerSeries.coeff n (spec_condition_a a * spec_condition_a b) by
    induction n generalizing a b with
    | zero => simp [constant_coeff_is_evaluation]
    | succ n ih =>
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, ← deriv_matches_power_series_derivative, Derivation.leibniz, ← deriv_matches_power_series_derivative, ← deriv_matches_power_series_derivative,
        power_series_injective_on_germ (b := a * deriv_analytic b + b * deriv_analytic a), map_add, map_add, ih, ih, map_add, smul_eq_mul, smul_eq_mul]
      filter_upwards [AnalyticAt.eventually_analyticAt a.2, AnalyticAt.eventually_analyticAt b.2] with z u v
      exact (deriv_mul u.differentiableAt v.differentiableAt).trans ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))
theorem T_injective_iff_agree_near_zero {a b : matrix_entrywise_analytic_complex_structure_analytic_matrices} : T a = T b ↔ ∀ᶠ z in 𝓝 0, ev z a = ev z b := ⟨fun h => by
  have := AnalyticAt.hasFPowerSeriesAt (a - b).2
  rw [show (fun n => _) = 0 from funext fun n => (power_series_coeff_formula_adic_lift_augmentation_ideal (a - b) n).symm.trans (by
    rw [show spec_condition_a (a - b) = 0 from (map_sub T a b).trans (sub_eq_zero.2 h)]; rfl),
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).2 rfl] at this
  exact this.eventually_eq_zero.mono fun z => sub_eq_zero.1, power_series_injective_on_germ⟩
theorem T_const_eq_power_series_const (c : ℂ) : T (cons_bit c) = PowerSeries.C c := const_maps_to_C c
def one_point_measure_def : matrix_entrywise_analytic_complex_structure_analytic_matrices := ⟨id, analyticAt_id⟩
theorem T_identity_eq_power_series_X : T one_point_measure_def = PowerSeries.X := PowerSeries.derivative.ext ((deriv_matches_power_series_derivative one_point_measure_def).symm.trans (by
  rw [show deriv_analytic one_point_measure_def = 1 from Subtype.ext deriv_id', PowerSeries.derivative_X]; exact map_one T))
  ((constant_coeff_is_evaluation _).trans PowerSeries.constantCoeff_X.symm)
theorem T_germ_eq_power_series {φ S} (h : power_series_expansion_field_extension_approximation φ S) : T ⟨φ, h.1⟩ = S := PowerSeries.ext fun n => (power_series_coeff_formula_adic_lift_augmentation_ideal _ n).trans (h.2 n).symm
theorem germ_from_analytic_element {φ} {a : matrix_entrywise_analytic_complex_structure_analytic_matrices} (h : ∀ᶠ z in 𝓝 0, ev z a = φ z) : power_series_expansion_field_extension_approximation φ (T a) :=
  ⟨AnalyticAt.congr a.2 h, fun n => (power_series_coeff_formula_adic_lift_augmentation_ideal a n).trans (by rw [EventuallyEq.iteratedDeriv_eq (f := a.1) n h])⟩

variable {x : g.R →+* ℂ} {y : vec_2 D.n ℝ} {E : period_domain_seminorm_axiom_bundle s D} {w : ℂ → vec_2 D.n ℝ} {Z : vec_2 s.s.N ℂ}
theorem frame_at_zero_iff : analytic_path_structure s E 0 y ↔ y ∈ D.X ∧ matrix_degree_bounded.Frame s.s y E := by simp [analytic_path_structure, ex, ad_zero_simultaneous_diagonalization_lie]
theorem implies_frame_at_zero (h : g.is_pull_family x y E) : analytic_path_structure s E 0 y := frame_at_zero_iff.2 ⟨(g.fr x y E h).1, (g.fr x y E h).2.1⟩
theorem theta_nonzero_and_deriv (h : g.is_pull_family x y E) : differential_matrix_data.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = matrix_quadratic_form_bounds.F.proportional_entries_from (differential_matrix_data.θ 3) g.i y j :=
  have n : differential_matrix_data.θ 3 y g.i ≠ 0 := fun z => (differential_matrix_data.base 3 three_pos dvd_rfl).1.model.ne y (g.fr x y E h).1 (funext fun j => by
    rw [← (g.fr x y E h).2.2.1 j, z, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n ((g.fr x y E h).2.2.1 j)⟩
theorem height_inv_le (h : analytic_path_structure s E 0 y) : ∃ S : Matrix (Fin D.n) (Fin s.s.N) ℂ, E * S = 1 := by
  obtain ⟨S, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq
    ((frame_at_zero_iff.1 h).2.1.trans (Module.finrank_fin_fun ℂ).symm))
  exact ⟨LinearMap.toMatrix' S, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact e)⟩
theorem exp_neg_exp_identity {B : Type} [CommRing B] (j : ℂ →+* B) {Z : vec_2 s.s.N B} (h : ad s.H.L B Z ^ 3 = 0) : ex s.H (-Z) * ex s.H Z = 1 := by
  have t : (Ring.inverse (2 : B) * 2) • ad s.H.L B Z ^ 2 = ad s.H.L B Z ^ 2 := by rw [(h_mu_property (s := s) j).iterate_R_ge_two, one_smul]
  rw [ex, ex, ad_negation_simultaneous_diagonalization_lie, neg_sq]
  generalize ad s.H.L B Z = a, Ring.inverse (2 : B) = c at h t
  have h4 : a ^ 2 * a ^ 2 = 0 := by rw [← pow_add, pow_succ, h, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm, h4]
  simp only [← pow_succ, ← pow_succ', ← sq]
  linear_combination (norm := module) t
theorem analytic_extension_of_frame (h : g.is_pull_family x y E) (w_is_grade_zero : w 0 = y) (m : ∀ᶠ z in 𝓝 0, w z ∈ D.X) (analytic : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0) :
    ∃ (ξ : ℂ → g.R →+* ℂ) (F : ℂ → period_domain_seminorm_axiom_bundle s D), ξ 0 = x ∧ F 0 = E ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.is_pull_family (ξ z) (w z) (F z) ∧
      (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
        ((ad s.s.L ℂ (∑ j, deriv (ξ · (g.t j)) z • fun c' => ξ z (g.A j c')) * F z) c k) z := by
  by_cases c : ∀ᶠ z in 𝓝 0, w z = y
  · exact ⟨fun _ => x, fun _ => E, rfl, rfl, c.mono fun z e => ⟨e ▸ h, fun _ => differentiableAt_const _, fun c k => by
      simpa [ad_zero_simultaneous_diagonalization_lie] using hasDerivAt_const z _⟩⟩
  obtain ⟨ε, e0, b⟩ := Metric.eventually_nhds_iff_ball.1 (m.and analytic.eventually_analyticAt)
  have e1 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0.ne'
  have l : ∀ t : ℂ, ε * t ∈ Metric.ball (0 : ℂ) ε ↔ t ∈ Metric.ball (0 : ℂ) 1 := fun t => by simp [abs_of_pos e0, e0]
  obtain ⟨z, n, r⟩ := ((not_eventually.1 c).and_eventually (Metric.ball_mem_nhds 0 e0)).exists
  obtain ⟨ξ, F, a0, a1, a⟩ := g.analytic_at_coefficient x y E (fun t => w (ε * t)) h ⟨fun i t m => ((differentiableAt_pi.1
    (b _ ((l t).2 m)).2.differentiableAt i).comp t (differentiableAt_id.const_mul _)).differentiableWithinAt,
    fun t m => (b _ ((l t).2 m)).1, (ε : ℂ)⁻¹ * z, (l _).1 (by rwa [mul_inv_cancel_left₀ e1]), by
      simpa only [mul_inv_cancel_left₀ e1, mul_zero, w_is_grade_zero] using n⟩ (by rw [mul_zero, w_is_grade_zero])
  refine ⟨fun z => ξ ((ε : ℂ)⁻¹ * z), fun z => F ((ε : ℂ)⁻¹ * z), by simpa using a0, by simpa using a1,
    (((continuous_const_mul (ε : ℂ)⁻¹).tendsto' 0 0 (mul_zero _)).eventually a).mono fun z ⟨u, v, d⟩ =>
    ⟨by rwa [mul_inv_cancel_left₀ e1] at u, fun r => (v r).comp z (differentiableAt_id.const_mul _), fun c k => ?_⟩⟩
  refine ((d c k).comp z (hasDerivAt_const_mul (ε : ℂ)⁻¹)).congr_deriv ?_
  simp only [fun r => deriv_comp_mul_left (ε : ℂ)⁻¹ (ξ · r) z, smul_assoc, ← Finset.smul_sum, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul,
    Matrix.smul_apply]
  exact mul_comm _ _
theorem exponential_map_implies_power_series_existence (from_conditions_q_submodule_and_formal_series : exponential_map_uniqueness_condition) : power_series_existence_with_meromorphic_condition := fun D differential_matrix_data s K N g x y E Z w h l => by
  obtain ⟨u, -, -, -, b⟩ := from_conditions_q_submodule_and_formal_series D s E y (implies_frame_at_zero h)
  obtain ⟨ξ, F, rfl, rfl, a⟩ := analytic_extension_of_frame h (u _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :)) (l.2.mono fun _ => And.left) ((b Z l.1).2 w l).1
  obtain ⟨S, e⟩ := height_inv_le (implies_frame_at_zero h)
  let Ξ : g.R →+* matrix_entrywise_analytic_complex_structure_analytic_matrices := (RingHom.pi ξ).codRestrict matrix_entrywise_analytic_complex_structure_analytic_matrices fun r =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 (a.mono fun z k => k.2.1 r)
  have d := a.mono fun z k i j => HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (k.2.2 i c).mul_const (S c j)
  let Y : sq_matrix s.s.N matrix_entrywise_analytic_complex_structure_analytic_matrices := of fun i j => ⟨fun z => (F z * S) i j,
    Complex.analyticAt_iff_eventually_differentiableAt.2 (d.mono fun z k => (k i j).differentiableAt)⟩
  have y : ∀ z, Y.map (ev z) = F z * S := fun _ => rfl
  refine ⟨T.comp Ξ, fun r => constant_coeff_is_evaluation _, fun c => (T_injective_iff_agree_near_zero.2 (a.mono fun z k => ((g.all _).1 ⟨_, _, k.1⟩ c).trans
    ((g.all _).1 ⟨_, _, h⟩ c).symm)).trans (T_const_eq_power_series_const _), ⟨Y.map T, (Matrix.ext fun i j => constant_coeff_is_evaluation _).trans e, fun i j o => ?_,
    Matrix.ext fun i j => (deriv_matches_power_series_derivative _).symm.trans ?_⟩, fun j => germ_from_analytic_element (a.mono fun z k => (theta_nonzero_and_deriv k.1).2 j)⟩
  · rw [show (fun i => PowerSeries.X * PowerSeries.C (Z i)) = T ∘ fun i => one_point_measure_def * cons_bit (Z i) from funext fun i => by simp [T_identity_eq_power_series_X, T_const_eq_power_series_const],
      ← (h_mu_property (s := s) cons_bit).ex_base_change, ← Matrix.map_mul]
    refine (T_injective_iff_agree_near_zero.2 ((a.and l.2).mono fun z k => ?_)).trans (map_zero T)
    obtain ⟨q, -, f, r⟩ := (from_conditions_q_submodule_and_formal_series D s _ _ (frame_at_zero_iff.2 k.2)).2.2.1 _ (implies_frame_at_zero k.1.1)
    rw [map_zero, ← map_apply (f := ev z), Matrix.map_mul, (h_mu_property (s := s) cons_bit).ex_base_change, y, show F z * S = q * ex s.H (-(z • Z)) from
      (congrArg (· * S) r).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _ ((Matrix.mul_assoc _ _ _).trans
        ((congrArg _ e).trans (mul_one _))))), mul_assoc, show ev z ∘ (fun i => one_point_measure_def * cons_bit (Z i)) = z • Z from rfl, exp_neg_exp_identity (.id ℂ) (by
        rw [ad_smul_linear_bilinear_symplectic_bounds, smul_pow, l.1, smul_zero]), mul_one, f i j o]
  · refine (power_series_injective_on_germ (b := (ad s.H.L matrix_entrywise_analytic_complex_structure_analytic_matrices (∑ j, deriv_analytic (Ξ (g.t j)) • fun c => Ξ (g.A j c)) * Y) i j) (d.mono fun z k =>
      (k i j).deriv.trans ?_)).trans (congrFun₂ ((Matrix.map_mul (f := T)).trans ?_) i j)
    · rw [← map_apply (f := ev z), Matrix.map_mul, ← map_ad_map, y, ← Matrix.mul_assoc, mul_apply, s.hH.2.1]
      congr! 5; funext c; simp only [Finset.sum_apply, Function.comp_apply, map_sum]; rfl
    · rw [← map_ad_map]; congr 2; funext c
      simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (deriv_matches_power_series_derivative _)

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
