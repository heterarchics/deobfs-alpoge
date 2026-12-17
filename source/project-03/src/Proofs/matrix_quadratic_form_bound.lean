import Proofs.discriminant_ramification_bounds
import Proofs.height_bound_quadratic_forms_2
import Proofs.gaussian_theta_height_bound

namespace matrix_quadratic_forms

open discriminant_bound_number_field NumberField Module galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion sigma_decomposition_and_lattice

theorem implies_matrix_quadratic_forms_2 (h : bounded_height_framework.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) : height_bound_conjecture_matrix_quadratic_forms := fun g ε hε => by
  obtain ⟨M, hM, z_sub_x_ne_zero, C, hC⟩ := logheight_upper_bound h g hε
  obtain ⟨Φ, hΦ⟩ := discriminant_ratio_bound_number_field_discriminant_bounds_3
  refine ⟨M, hM, z_sub_x_ne_zero, fun d m hm => ⟨degree_bound_explicit (g + M + d + m), (g + ε) * Φ (degree_bound_explicit (g + M + d + m)) +
    ((Finset.range (degree_bound_explicit (g + M + d + m) + 1)).sup C : ℕ), ?_⟩⟩
  rintro K _ A S σ U t u Ω N hK rfl good x sym_implies hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := existence_of_abelian_variety_with_torsion (A := pair_to_fin2 A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN hm ker exp
  obtain ⟨L, _, y, e, deg, le, galois_fixes_torsion_at_high_level_galois_lattice_torsion⟩ := number_field_extension_with_bounded_degree_number_field_discriminant_bounds_3 (n := galois_stabilizer_spec.dim A + M + d + m)
    (hK.trans (by omega)) (by omega) hM (by omega) z_sub_x_ne_zero good (b.constant_color_count hm q) (by omega) hm (by omega) fun _ => b.restrict_to_left_component hm q
  refine ⟨L, inferInstance, y, e, deg, ?_⟩
  rw [← mul_div_assoc, ← add_assoc, ← mul_add]
  refine (div_le_div_of_nonneg_right (hC L y) (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hΦ K L _ S le deg galois_fixes_torsion_at_high_level_galois_lattice_torsion) (by positivity))
    ((div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range_succ_iff.2 deg))))

end matrix_quadratic_forms
