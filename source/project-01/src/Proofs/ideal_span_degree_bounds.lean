module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype Matrix
open scoped Nat

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem ideal_span_preserved_under_ring_hom {R S κ : Type} [CommRing R] [CommRing S] (F : R →+* S) (f : κ → R) {p : R}
    (hp : p ∈ Ideal.span (Set.range f)) : F p ∈ Ideal.span (Set.range (F ∘ f)) := by
  have := Ideal.mem_map_of_mem F hp
  rwa [Ideal.map_span, ← Set.range_comp] at this

theorem unit_factorial_implies_unit_n {Λ : Type} [CommRing Λ] {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (hM : IsUnit ((M ! : ℕ) : Λ)) : IsUnit (N : Λ) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hN hNM)) hM

theorem prop_h_instance_bounded_integral_presentation : prop_h_cone_bound_implication_chain := by
  intro G G' hL hSM hS g σ κ _ _ f h hcard hf hh hreg Λ _ hunit x hx
  have hG := hL.1
  have h1 : g + 2 ≤ G^[1] g := hG.g_lower_bound_linear g
  have h2 : G (g + 2) ≤ G^[2] g := hG.iterate_bound_apply_g h1
  have h3 : G (G (g + 2)) ≤ G^[3] g := hG.iterate_bound_apply_g h2
  have hg2 : g + 2 ≤ G (g + 2) := hG.g_lower_bound_linear (g + 2) |>.trans' (by omega)
  have hB' : G (g + 2) ≤ G' g := hL.le h2 (by norm_num)
  have hN' : G (G (g + 2)) ≤ G' g := hL.le h3 (by norm_num)
  obtain ⟨m, B, hBs, hAB, hb_ne_zero⟩ := hSM (g + 2) σ Unit Unit κ (Matrix.of fun _ _ => h) f
    ⟨by simp only [card_unit]; omega, fun _ _ => poly_degree_monotone_algebraic_independence_bounding (by omega) hh⟩ (by omega)
    (fun j => poly_degree_monotone_algebraic_independence_bounding (by omega) (hf j))
  have h_factorial_unit_2 : IsUnit (((G (g + 2))! : ℕ) : Λ) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hB')) hunit
  obtain ⟨z, hz⟩ := hb_ne_zero Λ h_factorial_unit_2 (fun _ => x) (fun _ => by
    simpa [Matrix.mulVec, dotProduct] using hx)
  have hgen : ∀ j, int_to_ring_map Λ (B () j) ∈ lifted_ideal Λ f := by
    intro j
    have hj : h * B () j ∈ Ideal.span (Set.range f) := by
      simpa [Matrix.mul_apply] using hAB () j
    have hQ : int_to_ring_map ℚ (B () j) ∈ lifted_ideal ℚ f := by
      apply hreg
      have := ideal_span_preserved_under_ring_hom (int_to_ring_map ℚ) f hj
      rw [map_mul] at this
      exact this
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hQ
    obtain ⟨N, y, valuation_bound_submodule, h_factorial_bound, -, hy⟩ := hS (G (g + 2)) σ Unit κ (Matrix.of fun _ k => f k) (fun _ => B () j)
      ⟨by simp only [card_unit]; omega, fun _ k => poly_degree_monotone_algebraic_independence_bounding (by omega) (hf k)⟩
      (fun _ => hBs.2 () j)
      ⟨c, by funext u; simp [Matrix.mulVec, dotProduct, ← hc, mul_comm]⟩
    have h_n_bj_in_lifted_ideal : (N : MvPolynomial σ Λ) * int_to_ring_map Λ (B () j) ∈ lifted_ideal Λ f := by
      have e := congrArg (int_to_ring_map Λ) (congrFun hy ())
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, map_sum, map_mul, map_natCast,
        nsmul_eq_mul] at e
      rw [← e]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have h_nu_in_lattice : IsUnit (N : MvPolynomial σ Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial σ Λ)]
      exact (unit_factorial_implies_unit_n valuation_bound_submodule (h_factorial_bound.trans hN') hunit).map C
    exact (Ideal.unit_mul_mem_iff_mem _ h_nu_in_lattice).1 h_n_bj_in_lifted_ideal
  have hxz := congrFun hz ()
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hxz
  rw [← hxz]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hgen j)

end bounded_height_framework_2.bounded_integral_presentation
