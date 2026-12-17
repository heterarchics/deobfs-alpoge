import Proofs.galois_linear_map_cover
import Proofs.hermitian_theta_modular
import Proofs.hermitian_isomorphism
import Proofs.abelian_scheme_periods
import Proofs.cover_map_density
import Proofs.lattice_cover_map_congruence

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec

theorem auxiliary_data_structure_matrix_quadratic_forms.chamber_condition.implies_matrix_quadratic_forms_3 {K : field_structure_def} {g k m : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K}
    (h : c.chamber_condition A) (h' : c.chamber_condition B) : isomorphic_divisor_classes A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  equivalence_preserves_zero_witness a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem main_theorem_statement_holds_matrix_quadratic_forms : main_theorem_statement_matrix_quadratic_forms := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' submodule_family_from_aux h_setoid_ker a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := submodule_family_from_aux.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.constructs_abelian_scheme_from_data submodule_family_from_aux he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.constructs_abelian_scheme_from_data h_setoid_ker he
  obtain ⟨U, u, u'⟩ := (link.joint_cover_density v submodule_family_from_aux.dvd t t').lift_equiv_from_images (by
    convert link.symm.joint_cover_density v' submodule_family_from_aux.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.satisfaction_downward_closed (s.implies_matrix_quadratic_forms_3 s' u u')).satisfaction_downward_closed (a.implies_matrix_quadratic_forms_3 a₀)).implies_matrix_quadratic_forms_3 b

theorem period_matrix_condition.implies_power_four_construction {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : period_matrix_condition β H) :
    bounded_degree_isogeny_statement β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg field_sum_sq_bound hg good v v' submodule_family_from_aux h_setoid_ker a b iso
  obtain ⟨e, -, -, he, -⟩ := submodule_family_from_aux.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.constructs_abelian_scheme_from_data submodule_family_from_aux he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.constructs_abelian_scheme_from_data h_setoid_ker he
  obtain ⟨χ, hχ⟩ := exists_character_satisfying_property K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.existence_of_lattice_decomposition Y.cover hN map
  obtain ⟨T', E', root_string_dot_product_identity, h_k_exists_2⟩ := F'.existence_of_lattice_decomposition Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, valuation_bound_via_invertible_matrix⟩ := h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), field_sum_sq_bound⟩ (fun w D lt => (a₀.implies_matrix_quadratic_forms_3 a).predicate_transfer_between_fields (good.2 w D lt)) B₀ F' χ E E' hχ hE h_k_exists_2
    (s.law_character_bound map form hχ) (s'.law_character_bound map' root_string_dot_product_identity hχ)
    (((b.satisfaction_downward_closed iso).satisfaction_downward_closed (a₀.implies_matrix_quadratic_forms_3 a)).implies_matrix_quadratic_forms_3 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) S} (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p, ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.isomorphism_from_cover_maps_and_forms s' hN hN' map map' form root_string_dot_product_identity linear conjugate hU
  have u' := s'.isomorphism_from_cover_maps_and_forms s hN' hN map' map root_string_dot_product_identity form (swap linear) (fun γ => (swap (conjugate γ).symm).symm) hU'
  refine auxiliary_data_structure_matrix_quadratic_forms.bidirectional_equivalence_transfer v v' (((dvd_mul_right q q).mul_right _).trans submodule_family_from_aux.dvd) t t' u u'
    (u.existence_of_scaled_isomorphism hN map form root_string_dot_product_identity hE h_k_exists_2.alternating hU small)
    (u'.existence_of_scaled_isomorphism hN' map' root_string_dot_product_identity form h_k_exists_2 hE.alternating hU' ?_)
  convert valuation_bound_via_invertible_matrix.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear, transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end matrix_quadratic_forms_2
