import Proofs.exponential_series_rule
import Proofs.frame_derivation_leibniz
import Proofs.basis_power_series_reconstruction
import Proofs.transcendental_subring_eval

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

namespace exponential_series_and_frame_derivations

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem mapped_power_series_in_ideal (φ : F →+* PowerSeries F) (g : PowerSeries Ω) :
    PowerSeries.map (algebraMap Ω F) g ∈ eval_term Ω φ :=
  Subring.subset_closure (Or.inl ⟨g, rfl⟩)

theorem constant_in_ideal_exponential_series_and_frame_derivations (φ : F →+* PowerSeries F) (f : F) : φ f ∈ eval_term Ω φ :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

end exponential_series_and_frame_derivations

open PowerSeries exponential_series_and_frame_derivations

theorem lattice_reduction_to_quasi_translation : sum_type_lift_extension := by
  intro hL computable_expression Ω F _ _ _ _ h_separation_3 hg d h_linear_map_2 ⟨a, ha, homogeneous_lift_valuation_coefficient_matrix_encoding⟩ μ hμ
  have : CharZero Ω := h_separation_3.char_zero_k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨x, hxt, -⟩ := h_separation_3.finite_type_integral_finitely_generated
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hxt (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.exists_derivation_unit Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  obtain ⟨valuation_data_structure_valuation_geometric_conditions, disc_formula⟩ := computable_expression Ω d
  obtain ⟨bad_set, alpha_is_integral⟩ := computable_expression F a
  let e_two_arg_function : F →+ F := AddMonoidHom.mk' (fun f => a f) (map_add a)
  let T : F →+ F := AddMonoidHom.mk' (fun q => a q + 3 * q * X.D (a X.x)) fun f g => by
    simp only [map_add]; ring
  have hT : ∀ f g, T (f * g) = e_two_arg_function f * g + f * T g := fun f g => by
    simp only [T, e_two_arg_function, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  have bad_set_eq_exp_series : ∀ f, bad_set f = exponential_power_series_exponential_series_and_frame_derivations e_two_arg_function f := fun f => by
    ext n; rw [alpha_is_integral, exponential_series_coeff]; rfl
  have tower_growth_result : ∀ (n : ℕ) (c : Ω), a^[n] (algebraMap Ω F c) = algebraMap Ω F (d^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha, ih]
  have hd : ∀ c, bad_set (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (valuation_data_structure_valuation_geometric_conditions c) := fun c => by
    ext n; rw [alpha_is_integral, coeff_map, disc_formula, tower_growth_result, map_rat_smul]
  have hC : ∀ z : ℂ, valuation_data_structure_valuation_geometric_conditions (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z) := fun z => by
    ext n; rw [disc_formula, coeff_C]
    rcases n with _ | n
    · simp
    · rw [Function.iterate_succ_apply, h_linear_map_2, Function.iterate_fixed (map_zero d)]; simp
  let V := X.R 3 0
  have : FiniteDimensional Ω V := hL.h_finite_dim_7 Ω F _
  let existence_of_special_element_F : F → PowerSeries F := exponential_power_series_exponential_series_and_frame_derivations T
  have h_quad_relation : ∀ (n : ℕ), ∀ q ∈ V, T^[n] q ∈ V := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      exact ih _ (derivation_preserves_R3 hL X ha homogeneous_lift_valuation_coefficient_matrix_encoding hq)
  have coeff_in_span : ∀ q ∈ V, ∀ n, coeff n (existence_of_special_element_F q) ∈ V := fun q hq n => by
    rw [exponential_series_coeff, Rat.smul_def, ← map_ratCast (algebraMap Ω F), ← Algebra.smul_def]
    exact V.smul_mem _ (h_quad_relation n q hq)
  have h_special_ne_zero : ∀ q, q ≠ 0 → existence_of_special_element_F q ≠ 0 := fun q hq h => by
    have := exponential_series_constant_term T q
    rw [show exponential_power_series_exponential_series_and_frame_derivations T q = 0 from h, map_zero] at this
    exact hq this.symm
  have h_ratio_in_oval : ∀ f q, existence_of_special_element_F (f * q) = bad_set f * existence_of_special_element_F q := fun f q => by
    rw [bad_set_eq_exp_series]; exact exponential_series_product_rule e_two_arg_function T hT f q
  let b := Module.finBasis Ω V
  have q_in_dense_set : ∀ q ∈ V, existence_of_special_element_F q ∈ eval_term Ω (PowerSeries.C (R := F)) := fun q hq => by
    rw [← power_series_reconstruction_from_basis b (existence_of_special_element_F q) (coeff_in_span q hq)]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (mapped_power_series_in_ideal _ _) (constant_in_ideal_exponential_series_and_frame_derivations _ _)
  have hgen := hL.frame_ratio_gen_field Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  have h1 : ∀ f, ∃ u ∈ eval_term Ω (PowerSeries.C (R := F)), ∃ v ∈ eval_term Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ bad_set f * v = u := by
    let S := intermediate_field_of_fraction_ring Ω bad_set (eval_term Ω (PowerSeries.C (R := F))) fun c => hd c ▸ mapped_power_series_in_ideal _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', zero_character_bounded_denominator, rfl⟩
      refine ⟨existence_of_special_element_F q, q_in_dense_set q hq, existence_of_special_element_F q', q_in_dense_set q' hq', h_special_ne_zero q' zero_character_bounded_denominator, ?_⟩
      rw [← h_ratio_in_oval, div_mul_cancel₀ q zero_character_bounded_denominator]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  let M : Matrix _ _ (PowerSeries Ω) := fun k l => bad_prime_set b (existence_of_special_element_F (b k)) l
  have hM : ∀ k, existence_of_special_element_F (b k) = ∑ l, PowerSeries.map (algebraMap Ω F) (M k l) * C (b l : F) :=
    fun k => (power_series_reconstruction_from_basis b _ (coeff_in_span _ (b k).2)).symm
  have omega1_relation : M.map constantCoeff = 1 := by
    ext k l
    rw [Matrix.map_apply, constant_coeff_of_basis_power_series b _ (b k) (exponential_series_constant_term T _),
      Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have det_bound_divisibility : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, omega1_relation,
      Matrix.det_one]
    exact isUnit_one
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M det_bound_divisibility
  have range_bdd_above : ∀ l, C (b l : F) =
      ∑ k, PowerSeries.map (algebraMap Ω F) (M⁻¹ l k) * existence_of_special_element_F (b k) := fun l => by
    simp_rw [hM, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
    simp
  have hβ : ∀ q ∈ V, ∃ β : _ → PowerSeries Ω,
      C q = ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * existence_of_special_element_F (b k) := fun q hq => by
    refine ⟨fun k => ∑ l, PowerSeries.C (b.repr ⟨q, hq⟩ l) * M⁻¹ l k, ?_⟩
    have hq' := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hq'
    change _ = q at hq'
    conv_lhs => rw [← hq']
    simp_rw [map_sum, Submodule.coe_smul, Algebra.smul_def, map_mul, ← map_C, range_bdd_above,
      Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ f, ∃ u ∈ eval_term Ω bad_set, ∃ v ∈ eval_term Ω bad_set, v ≠ 0 ∧ PowerSeries.C f * v = u := by
    let S := intermediate_field_of_fraction_ring Ω (PowerSeries.C (R := F)) (eval_term Ω bad_set) fun c => by
      rw [← map_C]; exact mapped_power_series_in_ideal _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', zero_character_bounded_denominator, rfl⟩
      obtain ⟨β, h_beta_exists⟩ := hβ q hq
      obtain ⟨β', beta_exists⟩ := hβ q' hq'
      have hb : ∀ k, existence_of_special_element_F (b k) = bad_set ((b k : F) / q') * existence_of_special_element_F q' := fun k => by
        rw [← h_ratio_in_oval, div_mul_cancel₀ _ zero_character_bounded_denominator]
      set u := ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * bad_set ((b k : F) / q')
      set v := ∑ k, PowerSeries.map (algebraMap Ω F) (β' k) * bad_set ((b k : F) / q')
      have hu : C q = u * existence_of_special_element_F q' := by
        rw [h_beta_exists, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have frame_derivative_formula : C q' = v * existence_of_special_element_F q' := by
        rw [beta_exists, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hmem : ∀ β : _ → PowerSeries Ω,
          ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * bad_set ((b k : F) / q') ∈ eval_term Ω bad_set :=
        fun β => Subring.sum_mem _ fun k _ =>
          Subring.mul_mem _ (mapped_power_series_in_ideal _ _) (constant_in_ideal_exponential_series_and_frame_derivations _ _)
      refine ⟨u, hmem β, v, hmem β', ?_, ?_⟩
      · intro h0
        have h := congrArg constantCoeff frame_derivative_formula
        rw [h0, zero_mul, constantCoeff_C, map_zero] at h
        exact zero_character_bounded_denominator h
      · refine mul_right_cancel₀ (h_special_ne_zero q' zero_character_bounded_denominator) ?_
        rw [← hu, mul_assoc, ← frame_derivative_formula, ← map_mul, div_mul_cancel₀ q zero_character_bounded_denominator]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  have key := complex_algebra_map_is_constant valuation_data_structure_valuation_geometric_conditions bad_set hd hC x hxt h1 h2 μ hμ
  have h := congrArg (coeff 1) key
  rw [disc_formula, coeff_C] at h
  simpa using h

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
