import Proofs.residue_valuation_evaluation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_inverse_bounds
open valuation_derivation_degree.V Module IsLocalRing residue_map_valuation_evaluation Filter
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F]

theorem quadratic_to_bilinear_apply (φ : F) (P : place_type_measure_minkowski_constructions k F) : (monomial_weight k φ)⁻ P = max (-P.to_fin_conversion φ) 0 := by
  rw [← valuation_of_element]; rfl

theorem valuation_inverse_zero {φ : F} {P : place_type_measure_minkowski_constructions k F} (h : P.1 φ ≤ 1) : (monomial_weight k φ)⁻ P = 0 := by
  have := (P.valuation_le_one_implies_int_val_nonneg φ).2 h
  rw [quadratic_to_bilinear_apply]; omega

theorem valuation_inverse_lower_bound_valuation_inverse_bounds {φ : F} {P : place_type_measure_minkowski_constructions k F} (h : ¬ P.1 φ ≤ 1) : 1 ≤ (monomial_weight k φ)⁻ P := by
  have := mt (P.valuation_le_one_implies_int_val_nonneg φ).1 h
  rw [quadratic_to_bilinear_apply]; omega

theorem eventually_in_shifted_set {φ y : F} (h : ∀ P : place_type_measure_minkowski_constructions k F, P.1 φ ≤ 1 → P.1 y ≤ 1) :
    ∀ᶠ n : ℤ in atTop, y ∈ bounded_element_submodule (n • (monomial_weight k φ)⁻) := by
  obtain ⟨E, schwarz_lemma_monotonicity, hE⟩ := exists_nonneg_divisor_containing_element (k := k) y
  have : ∀ᶠ n : ℤ in atTop, ∀ P ∈ E.support, E P ≤ n :=
    (eventually_all_finset _).2 fun P _ => eventually_ge_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with n hn n0 P
  change P.1 y ≤ WithZero.exp (n * (monomial_weight k φ)⁻ P)
  by_cases s : P.1 φ ≤ 1
  · simpa [valuation_inverse_zero s] using h P s
  · refine (hE P).trans (WithZero.exp_le_exp.2 (le_trans ?_ (le_mul_of_one_le_right n0 (valuation_inverse_lower_bound_valuation_inverse_bounds s))))
    by_cases z : P ∈ E.support
    · exact hn P z
    · rwa [Finsupp.notMem_support_iff.1 z]

theorem degree_eventually_grows {φ : F} (h : Transcendental k φ) (a : ℤ) :
    ∀ᶠ n : ℤ in atTop, a ≤ ((monomial_weight k φ)⁻ + n • (monomial_weight k φ)⁻).degree := by
  have := transcendental_finite_dimensional_valuation_derivation_degree h
  have : (1 : ℤ) ≤ (monomial_weight k φ)⁻.degree := by
    rw [transcendental_negative_degree h]; exact_mod_cast finrank_pos
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with n hn n0
  have := le_mul_of_one_le_right n0 this
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

theorem exists_point_with_bounded_evaluation [CharZero k] (left_kernel_of_one_minus_eps : combinatorial_structure_probabilistic_independence_bounds_2) (D : valuation_finsupp_type k F) (A : Finset (place_type_measure_minkowski_constructions k F)) {P : place_type_measure_minkowski_constructions k F} (hP : P ∉ A)
    (hd : 2 * (genus_2 k F : ℤ) + 1 + A.card ≤ D.degree) :
    ∃ y ∈ bounded_element_submodule D, P.1 y = WithZero.exp (D P - 1) ∧ ∀ R ∈ A, R.1 y ≤ WithZero.exp (D R - 1) := by
  have d1 : (D - ∑ R ∈ insert P A, scaled_y0 R).degree = D.degree - (A.card + 1) := by
    rw [map_sub, degree_of_residue_sum, Finset.card_insert_of_notMem hP]; rfl
  have d2 : (D - ∑ R ∈ insert P A, scaled_y0 R - scaled_y0 P).degree = D.degree - (A.card + 1) - 1 := by
    rw [map_sub, d1, Finsupp.degree_single]
  have e1 := (left_kernel_of_one_minus_eps k F).1 _ (le_of_le_of_eq (by omega) d1.symm)
  have e2 := (left_kernel_of_one_minus_eps k F).1 _ (le_of_le_of_eq (by omega) d2.symm)
  obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun le : bounded_element_submodule (D - ∑ R ∈ insert P A, scaled_y0 R) ≤
      bounded_element_submodule (D - ∑ R ∈ insert P A, scaled_y0 R - scaled_y0 P) => by
    have := Submodule.finrank_mono le
    unfold bounded_dimension at e1 e2
    omega
  refine ⟨y, frame_rank_monotone (fun R => ?_) h1, ?_, fun R hR => ?_⟩
  · rw [Finsupp.sub_apply, sum_of_residues_is_indicator]; split_ifs <;> omega
  · rw [valuation_equals_exp_of_membership_split h1 h2, Finsupp.sub_apply, sum_of_residues_is_indicator, ite_eq_left (Finset.mem_insert_self _ _)]
  · have := mem_bounded_iff_valuation_bound.1 h1 R
    rwa [Finsupp.sub_apply, sum_of_residues_is_indicator, ite_eq_left (Finset.mem_insert_of_mem hR)] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {U : ValuationSubring L}

theorem gen_le_valuation_bound {φ x : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) (hx : x ∈ gen W.toSubring {φ}) :
    x ∈ center_subring W f U := Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
  rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem algebraMap_mem_2 {a : K} (h : a ∈ W) : algebraMap K L a ∈ center_subring W f U :=
  (U.mem_or_inv_mem f).elim (fun e => gen_le_valuation_bound (.inl rfl) e (algebra_map_mem_gen h))
    fun e => gen_le_valuation_bound (.inr rfl) e (algebra_map_mem_gen h)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_inverse_bounds
