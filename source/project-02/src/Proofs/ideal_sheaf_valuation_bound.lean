module
public import Proofs.geometric_height_statements
public import Proofs.exterior_power_kahler_uniqueness

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.generating_tuple_nonvanishing_and_valuation_bounds
open AlgebraicGeometry IsLocalRing bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

theorem nonzero_section_on_nonempty_open {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) : ∃ x ∈ U.1, ∃ f ∈ stalk_ideal_membership Y x, f ≠ 0 := by
  obtain ⟨U', hU'⟩ : ∃ U' : V.X.affineOpens, Y.ideal U' ≠ ⊥ := by
    by_contra! H
    exact hY (Scheme.IdealSheafData.ext (funext H))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
    fun hb => ha0 ((basicOpen_eq_bot_iff a).1 hb)
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, h_u_prime_3, hyU⟩ := nonempty_preirreducible_inter U'.1.isOpen U.1.isOpen
    ⟨z, V.X.basicOpen_le a hz⟩ ⟨x, hx⟩
  have : Nonempty U'.1 := ⟨⟨y, h_u_prime_3⟩⟩
  refine ⟨y, hyU, _, ⟨U', h_u_prime_3, a, ha, rfl⟩, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField V.X h_u_prime_3 a]
  exact fun h0 => ha0 (Scheme.germToFunctionField_injective V.X U'.1 (h0.trans (map_zero _).symm))

theorem generating_tuple_nonvanishing {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) {n : ℕ} {h : Fin n → V.K} (hh : generates_ideal_on_affine_open Y U h) : ∃ i, h i ≠ 0 := by
  obtain ⟨x, hx, f, hf, rational_in_zmultiples_implies_zero⟩ := nonzero_section_on_nonempty_open hY hU
  obtain ⟨c, -, rfl⟩ := (hh x hx f).1 hf
  by_contra! H
  simp [H] at rational_in_zmultiples_implies_zero

theorem ideal_sheaf_data_section_in_ideal {W : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X}
    (hx : x ∈ U.1) {n : ℕ} {j : Fin n → V.K} (hj : generates_ideal_on_affine_open W U j) (l : Fin n) : j l ∈ stalk_ideal_membership W x := by
  refine (hj x hx (j l)).2 ⟨fun i => if i = l then 1 else 0, fun i => ?_, by simp [ite_mul]⟩
  dsimp only
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem valuation_bound_by_maximal_generator {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1)
    {n : ℕ} {h : Fin n → V.K} (hh : generates_ideal_on_affine_open Y U h) {O : ValuationSubring V.K}
    (hO : ∀ f, formally_rational_at_point x f → f ∈ O) {i₀ : Fin n} (hi₀ : ∀ i, O.valuation (h i) ≤ O.valuation (h i₀))
    {f : V.K} (hf : f ∈ stalk_ideal_membership Y x) : O.valuation f ≤ O.valuation (h i₀) := by
  obtain ⟨c, hc, rfl⟩ := (hh x hx f).1 hf
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _ (hc i)))).trans (hi₀ i)

theorem wronskian_determinant_ratio_formula_generating_tuple_nonvanishing_and_valuation_bounds {K : Type} [Field K] [CharZero K] {m : ℕ} (d : Fin m → Derivation ℚ K K) (u : Fin m → K) :
    (Matrix.of fun a b => d b (u a) / u a).det = (∏ a, u a)⁻¹ * derivative_product d u := by
  rw [← Finset.prod_inv_distrib, derivative_product, ← Matrix.det_mul_column]
  congr 1
  ext a b
  simp [div_eq_inv_mul]

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.generating_tuple_nonvanishing_and_valuation_bounds

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open AlgebraicGeometry IsLocalRing bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum generating_tuple_nonvanishing_and_valuation_bounds

theorem geometric_height_chain_implication_geometric_height_bound_statements_2 : generating_tuple_nonvanishing_and_valuation_bounds := by
  intro intro_hypothesis_7 k_div_r_nonneg hFE h_intro_var2 k _ _ V U s n t τ shift_deriv K φ κ Y W c h j hU ht homogeneous_poly_deriv_at_zero hK hκ hM hY hW
  obtain ⟨log_height_nonneg_4, h_w_nonneg, h_nonzero_conductor⟩ := hM
  obtain ⟨i', hi'⟩ := generating_tuple_nonvanishing log_height_nonneg_4 hU hY
  refine ⟨⟨i', hi'⟩, generating_tuple_nonvanishing h_w_nonneg hU hW, fun l hl O hO h_nonvanish_4 => ?_⟩
  have intro_hypothesis : n_residue_valuation_subring k V.dim O := h_intro_var2 k V.K V.dim O hO
  let S : Subalgebra k V.K := { O.toSubring with algebraMap_mem' := intro_hypothesis.1 }
  have hreg : ∀ f, (∀ x ∈ U.1, formally_rational_at_point x f) → f ∈ O := fun f hf =>
    Algebra.adjoin_le (S := S) (by rintro _ ⟨i, rfl⟩; exact h_nonvanish_4.2 i) ((ht f).1 hf)
  obtain ⟨x, hxU, hdom⟩ := intro_hypothesis_7 k V U O hU hreg
  have h_stalk_ideal_eq : ∀ f, formally_rational_at_point x f → f ∈ O := by
    rintro f ⟨a, rfl⟩
    exact hdom.1 a
  have h_nonneg_expression : κ ≠ 0 := fun h0 => (hκ x hxU).1 (by simp [h0])
  have phi_bound : φ ≠ 0 := fun h0 => hK.1 (by simp [h0])
  have hη : has_exterior_form x (κ⁻¹ • φ • max_minors_matrix τ) := by
    rw [hK.2 x κ⁻¹]
    have := (hκ x hxU).2.2
    rwa [inv_div, div_eq_inv_mul] at this
  obtain ⟨u, g, f, h_witness_129, rational_in_zmultiples_implies_zero, eta_eq_indicator, integral_g_j⟩ :=
    h_nonzero_conductor x O intro_hypothesis h_stalk_ideal_eq hdom.2 _ hη (j l) (ideal_sheaf_data_section_in_ideal hxU hW l)
  have det_ratio_eq := relation_1_preserves_property.exterior_power_kahler_differential_uniqueness hFE (k_div_r_nonneg k V) shift_deriv homogeneous_poly_deriv_at_zero eta_eq_indicator
  have h_g_d_bound : κ⁻¹ * φ = g * (Matrix.of fun a b => shift_deriv b (u a) / u a).det := by
    rw [det_ratio_eq, wronskian_determinant_ratio_formula_generating_tuple_nonvanishing_and_valuation_bounds]
    ring
  set D := (Matrix.of fun a b => shift_deriv b (u a) / u a).det
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [h_nonneg_expression, phi_bound] at h_g_d_bound
  have : Nonempty (Fin n) := ⟨i'⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (h i)
  refine ⟨u, i₀, ?_⟩
  have house_one_le_one_house_function_and_theta_polynomials : κ / (φ * j l) * D * (j l * g) = 1 := by
    calc κ / (φ * j l) * D * (j l * g) = κ * (g * D) / φ := by field_simp
      _ = 1 := by rw [← h_g_d_bound]; field_simp
  have v_le_bound_expr : (κ / (φ * j l)) ^ c.den * h i₀ ^ c.num * D ^ c.den * (j l * g) ^ c.den = h i₀ ^ c.num := by
    calc _ = (κ / (φ * j l) * D * (j l * g)) ^ c.den * h i₀ ^ c.num := by ring
      _ = h i₀ ^ c.num := by rw [house_one_le_one_house_function_and_theta_polynomials, one_pow, one_mul]
  have hA : O.valuation ((j l * g) ^ c.den) ≠ 0 := by simp [hl, hg0]
  have h_deriv_ne : O.valuation ((j l * g) ^ c.den) ≤ O.valuation (h i₀ ^ c.num) := by
    have hsplit : (j l * g) ^ c.den = ((j l * g) ^ c.den / f ^ c.num) * f ^ c.num := by
      field_simp
    rw [hsplit, map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 integral_g_j)).trans ?_
    rw [map_pow, map_pow]
    exact pow_le_pow_left' (valuation_bound_by_maximal_generator hxU hY h_stalk_ideal_eq hi₀ h_witness_129) _
  rw [← v_le_bound_expr, map_mul] at h_deriv_ne
  have := mul_le_mul_left h_deriv_ne (O.valuation ((j l * g) ^ c.den))⁻¹
  rwa [mul_assoc, mul_inv_cancel₀ hA, mul_one] at this

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
