import Proofs.germ_height_bound
import Proofs.stalk_definedness_generic_point
import Proofs.exterior_power_kahler_uniqueness
import Proofs.derivation_jacobian_determinant

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.relation_1_preserves_property bounded_height_framework.V.extended_scheme_height_properties smooth_proper_scheme_over_field

namespace valuation_derivation_wronskian_2

private theorem valuation_of_inverse_ge_one {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1

private theorem field_inverse_ratio {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have h_extra_5 : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_extra_5
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul h_extra_5]

private theorem nonzero_on_dense_open {k : Type} [Field k] {V : smooth_proper_scheme_over_field k} {D : V.divisor_data}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.ratio_regular_on_affine U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem smul_sum_pointwise {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem dual_basis_recovery {K : Type} [Field K] [CharZero K] {n : ℕ}
    (shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    derivation_from_matrix_inverse (fun j => shift_deriv j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => shift_deriv.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • shift_deriv j := fun l => (shift_deriv.sum_repr (d l)).symm
  have h_span_insert : C * Matrix.of (fun a i => shift_deriv a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, smul_sum_pointwise] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
    · subst zero_set_degree_bound_degree_bounds_and_linear_dependence; simp
    · simp [zero_set_degree_bound_degree_bounds_and_linear_dependence, Ne.symm zero_set_degree_bound_degree_bounds_and_linear_dependence]
  have hinv : (Matrix.of fun a i => shift_deriv a (y i))⁻¹ = C := Matrix.inv_eq_left_inv h_span_insert
  unfold derivation_from_matrix_inverse
  rw [hinv, hsum l]

private theorem iterated_derivation_agreement {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    iterated_derivation δ L x = iterated_derivation δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (iterated_derivation δ L x) = δ' a (iterated_derivation δ' L x)
    rw [ih, h]

private theorem wronskian_product_formula {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : wronskian_determinant_diophantine_approximation_framework_2_2 δ u = wronskian_determinant_valuation_wronskian_derivation_main δ u / ∏ i, u i := by
  rw [← jacobian_determinant_quotient_formula, ← Matrix.det_transpose]
  rfl

private theorem exists_gaussian_embedding (hC : valuation_subring_point_existence) {k : Type} [Field k] [NumberField k]
    {V : smooth_proper_scheme_over_field k} {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, rationals_and_elements_in_valuation_subring O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    rationals_and_elements_in_valuation_subring.adjoin_subset_intermediate_field (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.variable_inclusion_map_substitution_polynomial_construction i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

private theorem valuation_membership_power {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ}
    (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {i : Fin (q + 1)} {A : V.divisor_data} {m : ℕ} {f σ : V.K}
    (hf : A.ratio_regular_on_affine (𝒜.U i) f) (hσ : A.pole_bounded_by_m m σ) (O : ValuationSubring V.K)
    (hO : rationals_and_elements_in_valuation_subring O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.adjoin_subset_intermediate_field (((𝒜.variable_inclusion_map_substitution_polynomial_construction i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.divisor_eqn_nonzero x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (stalk_image_subring x).mul_mem (hσ x) ((stalk_image_subring x).pow_mem (hf x hx).2.1 m)

end valuation_derivation_wronskian_2

open valuation_derivation_wronskian_2 in
theorem module_main_theorem_height_bound_roth_theorem : valuation_derivation_wronskian_2 := by
  intro hC k_div_r_nonneg hFE hCF hDF k _ _ V q s 𝒜 shift_deriv homogeneous_poly_deriv_at_zero
  refine ⟨exists_gaussian_embedding hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => valuation_membership_power 𝒜 hf hσ O hO⟩⟩
  have h_nonneg_expression : κ ≠ 0 := nonzero_on_dense_open hU hκ
  have phi_bound : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, c_choice, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • max_minors_matrix 𝒜.τ) κ O hU
      (𝒜.variable_inclusion_map_substitution_polynomial_construction i) hK hκ hO
    have group_convolution_form : κ⁻¹ * φ = c * wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) (𝒜.t i ∘ I) :=
      exterior_power_kahler_differential_uniqueness hFE (k_div_r_nonneg k V) shift_deriv homogeneous_poly_deriv_at_zero hc
    obtain ⟨hc0, heq⟩ := field_inverse_ratio h_nonneg_expression phi_bound group_convolution_form
    refine ⟨I, ?_⟩
    rw [show wronskian_determinant_valuation_wronskian_derivation_main shift_deriv (𝒜.t i ∘ I) = wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) (𝒜.t i ∘ I) from rfl, heq]
    exact valuation_of_inverse_ge_one O c_choice hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, c_choice, hc⟩, hu, boolean_component_weight⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • max_minors_matrix 𝒜.τ) κ h O hU (𝒜.variable_inclusion_map_substitution_polynomial_construction i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have group_convolution_form : κ⁻¹ * φ = c * wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) y :=
      exterior_power_kahler_differential_uniqueness hFE (k_div_r_nonneg k V) shift_deriv homogeneous_poly_deriv_at_zero hc
    obtain ⟨hc0, h_inverse_ratio⟩ := field_inverse_ratio h_nonneg_expression phi_bound group_convolution_form
    have h_j_def : wronskian_determinant_valuation_wronskian_derivation_main d' u = wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      vandermonde_derivations_determinant_identity homogeneous_poly_deriv_at_zero d' u
    have hjm : wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      basis_determinant_inverse homogeneous_poly_deriv_at_zero d' hd'
    have det_ratio_eq : wronskian_determinant_valuation_wronskian_derivation_main d' u = wronskian_determinant_valuation_wronskian_derivation_main d u := rfl
    rw [det_ratio_eq] at h_j_def
    have key : κ / φ * h * wronskian_determinant_diophantine_approximation_framework_2_2 (fun j => shift_deriv j) u = (h * wronskian_determinant_valuation_wronskian_derivation_main d u / ∏ a, u a) * c⁻¹ := by
      rw [wronskian_product_formula, ← h_inverse_ratio]
      linear_combination (-(κ / φ * h * wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) y))) * h_j_def
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact iterated_derivation_agreement (fun l x => by rw [dual_basis_recovery shift_deriv d' hd' l]; rfl) L h
    · rw [show wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv u = wronskian_determinant_diophantine_approximation_framework_2_2 (fun j => shift_deriv j) u from rfl, key, map_mul]
      exact one_le_mul boolean_component_weight (valuation_of_inverse_ge_one O c_choice hc0)

end bounded_height_framework.V.height_bound_roth_theorem
