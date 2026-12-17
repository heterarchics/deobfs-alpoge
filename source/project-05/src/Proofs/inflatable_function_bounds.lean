module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.nonarchimedean_root_bounds
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hgh : g ≤ h) (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant h y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hgh hb, hz⟩

theorem field_elem_degree_monotone (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} [Fintype ι] {w : ι → E.K} {g h : ℕ} (hgh : g ≤ h) (hw : E.good_tuple_structure_truncated_gauge_approximation g w) :
    E.good_tuple_structure_truncated_gauge_approximation h w :=
  ⟨hw.1.trans hgh, hw.2.1.trans hgh, fun l => evaluation_divisibility_monotone hgh (hw.2.2 l)⟩

theorem field_hom_degree_antitone {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : pointed_stalk_hom K F} {e e' : ℕ} (hee : e' ≤ e)
    (hz : exponent_bound_membership e y z) : exponent_bound_membership e' y z :=
  fun f hf => hz f (evaluation_divisibility_monotone hee hf)

private theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact monotone_growth_bound hG _

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {n : ℕ} (hn : 1 ≤ n) :
    bounded_dependence_with_constant n y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hn
  · simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Nat.one_le_two_pow]

theorem inflatable_scaling_consequence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.inverse_and_integer_relation_preservation G) (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) {α : Type}
    [Fintype α] (a : α → E.K) (ha : E.good_tuple_structure_truncated_gauge_approximation g a) (c : ℚ) (hc : c = g.factorial ∨ c = (g.factorial : ℚ)⁻¹) :
    E.good_tuple_structure_truncated_gauge_approximation (G^[4] g) (fun i => a i * c) ∧ bounded_dependence_with_constant (G^[4] g) E.y (c : E.K) := by
  have hle : ∀ n, g ≤ G^[n] g := fun n => iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le n) g
  have h_log_factorial_bound : g.factorial ≤ G g :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have wronskian_valuation_bounds_2 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
  obtain ⟨k, hk⟩ : ∃ k : E.K, k = ((g.factorial : ℤ) : E.K) := ⟨_, rfl⟩
  have transfer_prop_a : bounded_dependence_with_constant (G^[2] g) E.y k := by
    rw [hk]
    exact (hL E (G g) 0 0 (divisibility_at_zero_divisibility_degree_wronskian_bound E.y wronskian_valuation_bounds_2) (divisibility_at_zero_divisibility_degree_wronskian_bound E.y wronskian_valuation_bounds_2)).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact h_log_factorial_bound.trans Nat.lt_two_pow_self.le)
  have hai : ∀ n i, bounded_dependence_with_constant (G^[n] g) E.y (a i) := fun n i => evaluation_divisibility_monotone (hle n) (ha.2.2 i)
  have h_bounded_dep_15 : bounded_dependence_with_constant (G^[3] g) E.y k⁻¹ := (hL E (G^[2] g) k k transfer_prop_a transfer_prop_a).2.2.2.1
  have hcard : Fintype.card E.τ ≤ G^[4] g ∧ Fintype.card α ≤ G^[4] g :=
    ⟨ha.1.trans (hle 4), ha.2.1.trans (hle 4)⟩
  rcases hc with rfl | rfl
  · have h_pair_elim : (((g.factorial : ℚ)) : E.K) = k := by simp [hk]
    simp only [h_pair_elim]
    have im_lower_bound_relaxation : G^[3] g ≤ G^[4] g := iterate_monotone_teichmuller_lift_construction_3           hG (by norm_num) g
    have h_sq_le_pow4 : G^[2] g ≤ G^[4] g := iterate_monotone_teichmuller_lift_construction_3           hG (by norm_num) g
    exact ⟨⟨hcard.1, hcard.2, fun i => evaluation_divisibility_monotone            im_lower_bound_relaxation
      ((hL E (G^[2] g) (a i) k (hai 2 i) transfer_prop_a).2.1 : bounded_dependence_with_constant (G^[3] g) E.y (a i * k))⟩, evaluation_divisibility_monotone h_sq_le_pow4 transfer_prop_a⟩
  · have h_pair_elim : (((g.factorial : ℚ)⁻¹ : ℚ) : E.K) = k⁻¹ := by simp [hk]
    simp only [h_pair_elim]
    exact ⟨⟨hcard.1, hcard.2, fun i => (hL E (G^[3] g) (a i) k⁻¹  (hai 3 i) h_bounded_dep_15).2.1⟩,
      evaluation_divisibility_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (i := 3) (j := 4)                       (by norm_num) g) h_bounded_dep_15⟩

end bounded_height_framework.distance_completeness.nonarchimedean_root_bounds
