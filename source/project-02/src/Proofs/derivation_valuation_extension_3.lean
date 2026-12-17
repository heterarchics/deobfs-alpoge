import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity
namespace derivation_valuation_preservation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : lifted_valuation L W) (D : Derivation K L L)

theorem stdBasis_x (frame_derivative_formula : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {v : L} (v0 : v ≠ 0) :
    ∃ (a : K) (u : L), a ≠ 0 ∧ V.V.valuation u = 1 ∧ v = algebraMap K L a * u := by
  obtain ⟨a, ha⟩ := frame_derivative_formula v
  have a0 : algebraMap K L a ≠ 0 := fun e => v0 (by simpa [e] using ha)
  exact ⟨a, v / algebraMap K L a, by simpa using a0, by rw [map_div₀, ha, div_self (by simpa using a0)],
    (mul_div_cancel₀ _ a0).symm⟩

theorem derivation_scalar_mul (a : K) (u : L) : D (algebraMap K L a * u) = algebraMap K L a * D u := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]

theorem derivation_transfer (frame_derivative_formula : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) (hD : ∀ y ∈ V.V, D y ∈ V.V) :
    ∃ δ : Derivation (ResidueField W) V.residue_field_of_lift V.residue_field_of_lift, ∀ y ∈ V.V, V.subgroup_map (D y) = δ (V.subgroup_map y) := by
  have z : ∀ y ∈ V.V, V.subgroup_map y = 0 → V.subgroup_map (D y) = 0 := fun y hy e => by
    rcases eq_or_ne y 0 with rfl | residual_vector
    · rw [map_zero, V.extend_valuation_zero]
    obtain ⟨a, u, -, hu, rfl⟩ := stdBasis_x V frame_derivative_formula residual_vector
    rw [V.residue_hahn_series_zero_iff hy, map_mul, hu, mul_one] at e
    rw [V.residue_hahn_series_zero_iff (hD _ hy), derivation_scalar_mul, map_mul]
    exact mul_lt_one_of_lt_of_le e ((V.V.valuation_le_one_iff _).2 (hD _ ((V.V.valuation_le_one_iff _).1 hu.le)))
  choose l convolution_shift_identity_witt_vector_measure hl using V.residue_map_fin_fun_surjective
  have key : ∀ y ∈ V.V, V.subgroup_map (D (l (V.subgroup_map y))) = V.subgroup_map (D y) := fun y hy => by
    rw [← sub_eq_zero, ← V.red_sub (hD _ (convolution_shift_identity_witt_vector_measure _)) (hD _ hy), ← map_sub]
    exact z _ (sub_mem (convolution_shift_identity_witt_vector_measure _) hy) (by rw [V.red_sub (convolution_shift_identity_witt_vector_measure _) hy, hl, sub_self])
  refine ⟨.mk' { toFun z := V.subgroup_map (D (l z)), map_add' a b := ?_, map_smul' c a := ?_ } fun a b => ?_,
    fun y hy => (key y hy).symm⟩
  · rw [← V.cast_zmod_add (hD _ (convolution_shift_identity_witt_vector_measure _)) (hD _ (convolution_shift_identity_witt_vector_measure _)), ← map_add, ← key _ (add_mem (convolution_shift_identity_witt_vector_measure a) (convolution_shift_identity_witt_vector_measure b)), V.cast_zmod_add (convolution_shift_identity_witt_vector_measure a) (convolution_shift_identity_witt_vector_measure b),
      hl, hl]
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m := (V.above c).2 c.2
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← V.extend_valuation_algebra_map, ← V.cast_zmod_mul m (hD _ (convolution_shift_identity_witt_vector_measure _)), ← derivation_scalar_mul,
      ← key _ (mul_mem m (convolution_shift_identity_witt_vector_measure a)), V.cast_zmod_mul m (convolution_shift_identity_witt_vector_measure a), hl]
  · have := key _ (mul_mem (convolution_shift_identity_witt_vector_measure a) (convolution_shift_identity_witt_vector_measure b))
    rw [V.cast_zmod_mul (convolution_shift_identity_witt_vector_measure a) (convolution_shift_identity_witt_vector_measure b), hl, hl, D.leibniz, smul_eq_mul, smul_eq_mul,
      V.cast_zmod_add (mul_mem (convolution_shift_identity_witt_vector_measure a) (hD _ (convolution_shift_identity_witt_vector_measure b))) (mul_mem (convolution_shift_identity_witt_vector_measure b) (hD _ (convolution_shift_identity_witt_vector_measure a))), V.cast_zmod_mul (convolution_shift_identity_witt_vector_measure a) (hD _ (convolution_shift_identity_witt_vector_measure b)),
      V.cast_zmod_mul (convolution_shift_identity_witt_vector_measure b) (hD _ (convolution_shift_identity_witt_vector_measure a)), hl, hl] at this
    exact this

theorem derivation_quotient_rule_derivation_quotient_extension {s y : L} (hs : V.V.valuation s = 1) (hy : y ∈ V.V) (h₁ : D s ∈ V.V) (h₂ : D (s * y) ∈ V.V) :
    D y ∈ V.V := by
  have := sub_mem h₂ (mul_mem hy h₁)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← V.V.valuation_le_one_iff, map_mul, hs,
    one_mul] at this
  exact (V.V.valuation_le_one_iff _).1 this

theorem analytic_clear_denominator (frame_derivative_formula : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {x : L}
    (hp : ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) (hx : D x ∈ V.V) {r : L} (hr : r ∈ K⟮x⟯) (m : r ∈ V.V) :
    D r ∈ V.V := by
  have poly : ∀ p : K[X], aeval x p ∈ V.V → D (aeval x p) ∈ V.V := fun p h => by
    rw [D.map_aeval, smul_eq_mul]
    refine mul_mem ((hp _).2 fun n => ?_) hx
    rw [coeff_derivative]
    exact mul_mem ((hp p).1 h _) (add_mem (natCast_mem W n) (one_mem W))
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K r).1 hr
  rcases eq_or_ne (aeval x q) 0 with q0 | q0
  · simp [q0]
  obtain ⟨a, u, a0, hu, e⟩ := stdBasis_x V frame_derivative_formula q0
  have h_gamma_weighted : algebraMap K L a ≠ 0 := by simpa using a0
  have mu := (V.V.valuation_le_one_iff _).1 hu.le
  have e₁ : u = aeval x (C a⁻¹ * q) := by rw [map_mul, aeval_C, e, map_inv₀, inv_mul_cancel_left₀ h_gamma_weighted]
  have e₂ : u * (aeval x p / aeval x q) = aeval x (C a⁻¹ * p) := by
    rw [e₁, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q0]
  exact derivation_quotient_rule_derivation_quotient_extension V D hu m (e₁ ▸ poly _ (e₁ ▸ mu)) (e₂ ▸ poly _ (e₂ ▸ mul_mem mu m))

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : lattice_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) {x : L}
  (hx : row_op_closed_property K V.V x)
include h hW hx

theorem indicator_is_good : ∃ s : Finset L, (∀ y ∈ s, y ∈ V.V) ∧ ∀ D : Derivation K L L, D x ∈ V.V → (∀ y ∈ s, D y ∈ V.V) →
    ∀ y ∈ V.V, D y ∈ V.V := by
  classical
  obtain ⟨-, frame_derivative_formula, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, hp⟩ := hp x hx
  obtain ⟨-, -, -, -, cl, -, -, den, -⟩ := h.closure K L W hW x t
  obtain ⟨β, -, -, m, -, -, hβ⟩ := (h.frame K L W hW x t).2.2
  have atom_beta_pair : ∀ a, β a ∈ V.V := fun a => ((cl _).1 (m a)).2 V hx
  refine ⟨Finset.univ.image β, by simpa using atom_beta_pair, fun D formal_derivative_of_bivariate_poly fourier_transform_sum_b_identity y hy => ?_⟩
  have : ∀ z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring x, D z ∈ V.V := fun z hz => by
    rw [← β.sum_repr z, map_sum]
    refine sum_mem fun a _ => ?_
    have r := hβ z ((cl z).1 hz).2 a V hx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem r (fourier_transform_sum_b_identity _ (by simp))) (mul_mem (atom_beta_pair a) (analytic_clear_denominator V D frame_derivative_formula hp formal_derivative_of_bivariate_poly (β.repr z a).2 r))
  obtain ⟨s, ms, hs, e⟩ := den V hx y hy
  exact derivation_quotient_rule_derivation_quotient_extension V D hs hy (this _ ms) (this _ e)

theorem step_bound_transfer (hD : D x = 1) : ∀ y ∈ V.V, D y ∈ V.V := by
  obtain ⟨s, m, hs⟩ := indicator_is_good V h hW hx
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, frame_derivative_formula, mv, -⟩ := hV V
  refine hs D (hD ▸ one_mem _) fun y hy => by_contra fun n => ?_
  obtain ⟨z, hz, top⟩ := s.exists_max_image (fun z => V.V.valuation (D z)) ⟨y, hy⟩
  rw [← V.V.valuation_le_one_iff, not_le] at n
  have sigma_tendsto_at_top := n.trans_le (top y hy)
  have pos := zero_lt_one.trans sigma_tendsto_at_top
  have z0 : D z ≠ 0 := by simpa using pos.ne'
  have e : ∀ w, ((D z)⁻¹ • D) w = (D z)⁻¹ * D w := fun _ => rfl
  have small : V.V.valuation (((D z)⁻¹ • D) x) < 1 := by rwa [e, hD, mul_one, map_inv₀, inv_lt_one₀ pos]
  have interleave_sequences_transcendental_element_existence := (V.V.valuation_le_one_iff _).1 small.le
  obtain ⟨δ, hδ⟩ := derivation_transfer V ((D z)⁻¹ • D) frame_derivative_formula (hs _ interleave_sequences_transcendental_element_existence fun w hw => by
    rw [← V.V.valuation_le_one_iff, e, map_mul, map_inv₀, inv_mul_le_one₀ pos]; exact top w hw)
  have := transcendental_finite_dimensional_valuation_derivation_degree ((mv x).1 hx)
  have d0 := separable_derivation_vanishes_valuation_derivation_degree inferInstance δ ((hδ x hx.1).symm.trans ((V.residue_hahn_series_zero_iff interleave_sequences_transcendental_element_existence).2 small))
  have := hδ z (m z hz)
  rw [d0, e, inv_mul_cancel₀ z0, V.red_one_eq_one] at this
  exact one_ne_zero this

end derivation_valuation_preservation
open derivation_valuation_preservation valuation_derivation_degree.V

theorem schmidt_bass_implies_main (h : lattice_property_axiom) : derivation_nondegeneracy := by
  intro K L _ _ _ _ _ _ W hW d d0 V x hx
  obtain ⟨-, frame_derivative_formula, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  have x0 := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree d0 (hp x hx).1
  have e : ∀ w, ((d x)⁻¹ • d) w = d w / d x := fun _ => (div_eq_inv_mul _ _).symm
  have k := step_bound_transfer V ((d x)⁻¹ • d) h hW hx (by rw [e, div_self x0])
  obtain ⟨δ, hδ⟩ := derivation_transfer V _ frame_derivative_formula k
  simp only [e] at k hδ
  refine ⟨x0, fun v => ?_, δ, by rw [← hδ x hx.1, div_self x0, V.red_one_eq_one], fun y hy => ⟨k y hy, hδ y hy⟩⟩
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  obtain ⟨a, u, a0, hu, rfl⟩ := stdBasis_x V frame_derivative_formula v0
  rw [derivation_scalar_mul, mul_div_mul_left _ _ (by simpa using a0), div_right_comm, ← V.V.valuation_le_one_iff, map_div₀, hu,
    div_one, V.V.valuation_le_one_iff]
  exact k _ ((V.V.valuation_le_one_iff _).1 hu.le)

end bounded_height_framework.filter_structure_shift_lift_convexity
