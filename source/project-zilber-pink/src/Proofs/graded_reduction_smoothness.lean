module
public import Proofs.cofactor_field_derivations
public import Proofs.graded_presentation_atlas
public import Proofs.nakayama_differential_complex

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def adjoin_inverse_eval (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def finite_product_gaussian_theta_transformations {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem finsupp_single_sum_in_chart_scheme_span (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : finite_product_gaussian_theta_transformations y β ∈ span_power B y m := by
  induction m with
  | zero => simp [finite_product_gaussian_theta_transformations, span_power, Submodule.one_eq_span]
  | succ m ih =>
    rw [finite_product_gaussian_theta_transformations, Fin.prod_univ_castSucc, span_power, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure geometric_data_bundle (g : ℕ) where
  base_type : Type
  base_type_2 : Type
  Open : Type
  complex_structure_matrix : Type
  Frame : Type
  Member : Type
  [h_fintype_12 : Fintype base_type]
  [h_linear_order : LinearOrder base_type]
  [h_fintype_instance : Fintype base_type_2]
  [h_fintype_open : Fintype Open]
  [h_fintype_monic : Fintype complex_structure_matrix]
  [inst_fintype_frame : Fintype Frame]
  [h_fintype_member : Fintype Member]
  [member_dec_eq : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : base_type → K
  nonzero_determinant_implies_nonzero_x : ∀ a, coord a ≠ 0
  scale_coord_eq : ∀ a, scale (coord a) = coord a
  origin : base_type
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  scale_den_power_two : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  grading_map : base_type_2 → Fin g → K
  volume : K
  minor : (Fin g → base_type_2) → R
  natural_number_field : ℕ
  degree_field : ℕ
  scale_commutes_deriv : ∀ j f, scale (deriv j f) = deriv j (scale f)
  scale_power_relation : ∀ e j, scale (grading_map e j) = 2 ^ natural_number_field * grading_map e j
  scale_volume_eq : scale volume = 2 ^ degree_field * volume
  graded_localization : ∀ k, structure_data_graded_localization_algebra (adjoin_inverse_eval K (den k)) base_type_2 g coord
  deriv_eq_3 : ∀ k j f, (graded_localization k).deriv j f = deriv j f
  h_invariant : ∀ k, (graded_localization k).grading_map = grading_map
  volume_eq : ∀ k, (graded_localization k).volume = volume
  minor_eq : ∀ k E, (graded_localization k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (adjoin_inverse_eval K (den k)) (p_adic_lift_bound (adjoin_inverse_eval K (den k)) coord c)
  faithful : ∀ k c, (graded_localization k).kaehler_condition c
  adjusted_value : ∀ k, algebraically_independent_graded_localization_algebra (adjoin_inverse_eval K (den k)) coord
  order : ℕ
  vanishing_under_ideal_membership : ∀ k (B' : Type) [CommRing B'] [Algebra (adjoin_inverse_eval K (den k)) B'] (q m : ℕ), order ≤ m →
    hahn_series_homogeneous.nakayama_inductive_step
      (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := adjoin_inverse_eval K (den k)) coord)) (Unit →₀ B'))
      (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := adjoin_inverse_eval K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (adjoin_inverse_eval K (den k)) (span_power (adjoin_inverse_eval K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (adjoin_inverse_eval K (den k)) (span_power (adjoin_inverse_eval K (den k)) coord order) = rank + 1
  witt_vector_coefficient_evaluation : complex_structure_matrix → (Fin (order + 2) → base_type) → R
  helper_composition_qt : ℕ
  forall_l_gamma : ∀ l γ,
    scale (algebraMap R K (witt_vector_coefficient_evaluation l γ)) = 2 ^ helper_composition_qt * algebraMap R K (witt_vector_coefficient_evaluation l γ)
  form : ∀ k, complex_structure_matrix → span_power (adjoin_inverse_eval K (den k)) coord (order + 2) →ₗ[adjoin_inverse_eval K (den k)] adjoin_inverse_eval K (den k)
  form_eq : ∀ k l γ, form k l ⟨finite_product_gaussian_theta_transformations coord γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ = algebraMap R _ (witt_vector_coefficient_evaluation l γ)
  span_decomposition : ∀ k, ∃ s : complex_structure_matrix → span_power (adjoin_inverse_eval K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  option_condition : ℕ
  independent : ∀ k (A : Type) [Field A] (x : adjoin_inverse_eval K (den k) →+* A), (option_condition : A) ≠ 0 → ∃ β : Fin rank → Fin order → base_type,
    LinearIndependent A fun b (l : (Fin g → base_type_2) × Fin g × complex_structure_matrix) => x (form k l.2.2
      ⟨_, (graded_localization k).field_preserves_ideal_up_to_power nonzero_determinant_implies_nonzero_x l.1 l.2.1 origin
        (finsupp_single_sum_in_chart_scheme_span _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : adjoin_inverse_eval K (den k) →+* A),
    ∃ e : p_adic_lift_bound (adjoin_inverse_eval K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  dim_nat : ℕ
  scale_frame_eq : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  scale_jacobian_eq : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ dim_nat * algebraMap R K (jacobian f)
  formally_smooth : ∀ k, Algebra.FormallySmooth ℤ (adjoin_inverse_eval K (den k))
  comm_ring_polynomial_derivative_structure : ∀ k f, descent_data_frobenius_lifting.kaehler_derivation_splitting ℤ (fun i => algebraMap R (adjoin_inverse_eval K (den k)) (frame f i))
    (algebraMap R (adjoin_inverse_eval K (den k)) (jacobian f))

attribute [instance] geometric_data_bundle.h_fintype_12 geometric_data_bundle.h_linear_order geometric_data_bundle.h_fintype_instance
  geometric_data_bundle.h_fintype_open geometric_data_bundle.h_fintype_monic geometric_data_bundle.inst_fintype_frame geometric_data_bundle.h_fintype_member
  geometric_data_bundle.member_dec_eq

namespace geometric_data_bundle

variable {g : ℕ} (F : geometric_data_bundle R K g)

structure reduction_map_structure (k : Type) [Field k] where
  Red : Type
  [inst_comm_ring : CommRing Red]
  [h_is_domain : IsDomain Red]
  [algebra_instance : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [adjusted_value : GradedAlgebra grade]
  adjoin_range_eq_top : Algebra.adjoin k (Set.range red) = ⊤
  red_in_teichmuller_prod : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  h_option_nonzero : (F.option_condition : k) ≠ 0
  h_red_den_ne_zero : ∀ i, red (F.den i) ≠ 0
  jacobian_nonzero : ∀ f, red (F.jacobian f) ≠ 0
  dvr_characterization_of_range : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (adjoin_inverse_eval K (F.den i)) L],
    (∀ r, algebraMap (adjoin_inverse_eval K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[adjoin_inverse_eval K (F.den i)] (⟨_, ratio_in_valuation_ring_graded_localization_algebra F.coord a c⟩ : p_adic_lift_bound (adjoin_inverse_eval K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[adjoin_inverse_eval K (F.den i)] p_adic_lift_bound (adjoin_inverse_eval K (F.den i)) F.coord c)

attribute [instance] reduction_map_structure.inst_comm_ring reduction_map_structure.h_is_domain reduction_map_structure.algebra_instance reduction_map_structure.adjusted_value

def point_sum_identities {k : Type} [Field k] (ρ : F.reduction_map_structure k) : descent_data_frobenius_lifting.torsion_valuation_setup k where
  Base := R
  Red := ρ.Red
  refined_local_solution_data := F.base_type
  Func := Fin F.order → F.base_type
  complex_structure_matrix := (Fin g → F.base_type_2) × Fin g × F.complex_structure_matrix
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  aux_threshold := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  dim_nat := F.dim_nat
  jacobian_grade f := ρ.red_in_teichmuller_prod _ _ (F.scale_jacobian_eq f)
  graded_degree := 0
  helper_composition_qt := F.helper_composition_qt + F.degree_field + (g - 1 : ℤ) * F.natural_number_field
  degree_field := -F.degree_field

end geometric_data_bundle

def main_smoothness_statement : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : geometric_data_bundle R K g) (k : Type) [Field k] (ρ : F.reduction_map_structure k), Nonempty F.Open →
      ∃ 𝒜 : descent_data_frobenius_lifting.atlas_data (F.point_sum_identities ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.locally_factorable x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.place_good_condition x

end bounded_height_framework.gaussian_theta_transformations
