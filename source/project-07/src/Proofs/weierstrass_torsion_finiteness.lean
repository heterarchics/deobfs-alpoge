module
public import Proofs.lattice_quotient_projection

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

private theorem weierstrass_p_lattice_periodicity (hF : weierstrass_p_surjectivity_and_fiber_structure) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : period_pair_matches_invariants W L) {z w : ℂ} (h : z - w ∈ L.lattice) :
    weierstrass_point_map W L z = weierstrass_point_map W L w := by
  have hzw := additivity_main_theorem hF hL w (z - w)
  rwa [show w + (z - w) = z by ring, (kernel_equals_lattice hF hL _).2 h, add_zero] at hzw

theorem torsion_points_finite (hF : weierstrass_p_surjectivity_and_fiber_structure) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite := by
  refine (Set.finite_range fun index_map_fin2_to_fin7 : Fin n × Fin n =>
    weierstrass_point_map W L (((index_map_fin2_to_fin7.1 : ℕ) : ℂ) * L.ω₁ / n + ((index_map_fin2_to_fin7.2 : ℕ) : ℂ) * L.ω₂ / n)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := surjective_affine_map hF hL P
  have hnz : (n : ℂ) * z ∈ L.lattice := by
    rw [← kernel_equals_lattice hF hL, ← nsmul_eq_mul]
    have is_unit_preserved_under_ring_map := map_nsmul (add_monoid_hom_to_points hF hL) n z
    exact is_unit_preserved_under_ring_map.trans hP
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hnz
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have cost_bound_scaled : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 := Int.emod_nonneg a hn'
  have corollary_Q := Int.emod_nonneg b hn'
  have imaginary_part_inequality := Int.emod_lt_of_pos a (by exact_mod_cast hn : (0 : ℤ) < n)
  have hb1 := Int.emod_lt_of_pos b (by exact_mod_cast hn : (0 : ℤ) < n)
  refine ⟨(⟨(a % n).toNat, by omega⟩, ⟨(b % n).toNat, by omega⟩), ?_⟩
  apply weierstrass_p_lattice_periodicity hF hL
  rw [PeriodPair.mem_lattice]
  refine ⟨-(a / n), -(b / n), ?_⟩
  have ha : (a : ℂ) = n * ((a / n : ℤ) : ℂ) + ((a % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv a n)
    push_cast at h
    linear_combination -h
  have hb : (b : ℂ) = n * ((b / n : ℤ) : ℂ) + ((b % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv b n)
    push_cast at h
    linear_combination -h
  have hca : (((a % n).toNat : ℕ) : ℂ) = ((a % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
  have hcb : (((b % n).toNat : ℕ) : ℂ) = ((b % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg corollary_Q]
  simp only [hca, hcb]
  push_cast
  rw [ha, hb] at hab
  field_simp
  linear_combination -hab

end valuation_height_bounds_4
