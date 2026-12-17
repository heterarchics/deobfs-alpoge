import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Module Real bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

private lemma mvpoly_bound_monotone {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, mvpoly_bound_monotone h hb, he⟩

private lemma cone_degree_monotone_cone_fundamental_theory_4 {n : ℕ} {X : transcendence_cone_data n} {g g' : ℕ} {u : Fin n → X.K} (h : g ≤ g') (hu : X.base_change_fiber_data g u) :
    X.base_change_fiber_data g' u :=
  ⟨fun l => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h (hu.1 l), hu.2⟩

private lemma cone_exponent_antitone {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.good_hypothesis z e') : X.good_hypothesis z e :=
  fun f hf => hz f (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h hf)

private lemma monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (monotone_growth_bound hG) h b

private lemma finite_place_rational_bound {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (k : ℕ) :
    v (k : E) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma finite_place_factorial_trivial {E : Type} [Field E] [NumberField E] (v : FinitePlace E) {k N : ℕ}
    (h : k ≤ N) (hN : v (N.factorial : E) = 1) : v (k.factorial : E) = 1 := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  rw [hq, Nat.cast_mul, map_mul] at hN
  have h1 := finite_place_rational_bound v k.factorial
  have h2 := finite_place_rational_bound v q
  have h0 : 0 ≤ v (k.factorial : E) := apply_nonneg v _
  have k_nonneg : 0 ≤ v (q : E) := apply_nonneg v _
  exact le_antisymm h1 (by nlinarith)

private lemma ring_hom_data.valuation_val_mul {K F : Type} [Field K] [Field F] (z : ring_hom_data K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold ring_hom_data.val
  simp only [hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma cone_iterate_preservation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : has_nat_size.entropy_admissibility G) {n : ℕ} (X : transcendence_cone_data n) {g : ℕ}
    (hn : n ≤ g) {u : Fin n → X.K} (hu : ∀ l, bounded_dependence_with_constant g X.τ (u l)) :
    bounded_dependence_with_constant (G^[4] g) X.τ (log_sum_over_places X.D u) := by
  obtain ⟨h_extra_48, hR, -, -, -, -, -, hD, -⟩ := hS
  let B : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hg := monotone_growth_bound hG
  have h_p_divides : ∀ a i, bounded_dependence_with_constant (G (G (G g))) X.τ (X.D a (u i) / u i) := by
    intro a i
    have weighted_monomial_function : B.good_tuple_structure_truncated_gauge_approximation (G g) (fun l => X.D a (B.y l)) := by
      refine ⟨?_, ?_, fun l => ?_⟩
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show bounded_dependence_with_constant (G g) X.τ (X.D a (X.τ l))
        rw [X.dual a l]
        split_ifs
        · exact_mod_cast (h_extra_48 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
        · exact_mod_cast (h_extra_48 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 0 (by simp)
    have h1 : bounded_dependence_with_constant (G (G g)) X.τ (X.D a (u i)) :=
      hD B (G g) (X.D a) (u i) weighted_monomial_function (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hg g) (hu i))
    have h2 : bounded_dependence_with_constant (G g) X.τ (u i)⁻¹ := (h_extra_48 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_extra_48 B (G (G g)) _ _ h1 (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hg (G g)) h2)).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G (G g)) := by
    simpa using hn.trans ((hg g).trans ((hg (G g)).trans (hg (G (G g)))))
  exact (hR B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i) hcard h_p_divides

theorem cone_lift_house_bound_main : cone_lift_preserves_house_bound_cone_fundamental_theory_3 := by
  intro hPL G G' hL hS hV hI hA h_finite_dim_field s n m X b F E _ _ _ _ z v hO hm hz frame_derivative_formula hb
  have hG := hL.1
  have is_match_at : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (iterate_monotone_teichmuller_lift_construction_3 hG hk s).trans (hL.2 s)
  have hgen : ∀ k ≤ 99, X.good_hypothesis z (G^[k] s) := fun k hk => cone_exponent_antitone (is_match_at k hk) hz
  have hfac : ∀ k ≤ 99, v ((G^[k] s).factorial : E) = 1 :=
    fun k hk => finite_place_factorial_trivial v (is_match_at k hk) frame_derivative_formula
  obtain ⟨u₁, c₁, hu₁, h_c_prime_3, p_j_eq_two_false, hineq⟩ := h_finite_dim_field s n m X b F E z v hO.1 hm (hgen 1 (by norm_num))
    (hfac 1 (by norm_num)) hb
  rcases p_j_eq_two_false with ⟨rfl, hunit⟩ | h_mul_le_mul_15
  swap
  · exact ⟨u₁, c₁, cone_degree_monotone_cone_fundamental_theory_4 (is_match_at 1 (by norm_num)) hu₁, Or.inr h_mul_le_mul_15, hineq⟩
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ x, bounded_dependence_with_constant (G s) X.τ x → v (z.val x) ≤ 1
  · exact ⟨u₁, 0, cone_degree_monotone_cone_fundamental_theory_4 (is_match_at 1 (by norm_num)) hu₁,
      Or.inl ⟨rfl, hA s n X F E z v hO (hgen 1 (by norm_num)) cubic_diophantine_bound_for_helper_fn⟩, hineq⟩
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨x, hx, hx1⟩ := cubic_diophantine_bound_for_helper_fn
  have hs : s ≤ G s := monotone_growth_bound hG s
  have h_rat_expansion_2 : has_rational_expansion (G s) X.τ := by
    obtain ⟨hn, -, r, w, ⟨hr, hw⟩, ho_bound, -⟩ := hO
    exact ⟨X.basis.1, hn.trans hs, r, hr.trans hs, w, fun l => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound hs (hw l), ho_bound⟩
  obtain ⟨u', c, hu', obtain_component_6, h_vol_bound, hvol, hvc⟩ :=
    hI (G s) n X E z v u₁ x h_rat_expansion_2 (hgen 2 (by norm_num)) (hfac 2 (by norm_num)) hu₁ hunit hx hx1
  have hn₂ : n ≤ G^[2] s := hO.1.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 0 ≤ 2) s)
  have h_witness_103 : bounded_dependence_with_constant (G^[6] s) X.τ (log_sum_over_places X.D u') := by
    have := cone_iterate_preservation hG hS X hn₂ hu'.1
    rwa [← Function.iterate_add_apply] at this
  have h_n_le_iterate_2 : n ≤ G^[6] s := hn₂.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) s)
  have bounded_dependence_6 : bounded_dependence_with_constant (G^[6] s) X.τ c := divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 2 ≤ 6) s) h_vol_bound
  obtain ⟨-, kernel_nonzero, h_forall_i_5⟩ := hV (G^[6] s) n X E z h_n_le_iterate_2 (hgen 7 (by norm_num))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu₁.2 (by rw [hvol, zero_mul])
  have coeff_complex_height_bound : z.val c ≠ 0 := (kernel_nonzero c hc0 bounded_dependence_6).1
  have hzw : z.val (log_sum_over_places X.D u') ≠ 0 := (kernel_nonzero _ hu'.2 h_witness_103).1
  have hmul : z.val (log_sum_over_places X.D u₁) = z.val c * z.val (log_sum_over_places X.D u') := by
    rw [hvol]
    exact z.valuation_val_mul (hgen 6 (by norm_num) c bounded_dependence_6) (hgen 6 (by norm_num) _ h_witness_103)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : z.val c ∈ Subfield.closure (Set.range (z.val ∘ u₁)) :=
    (h_forall_i_5 (Fin n) u₁ fun l => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 1 ≤ 6) s) (hu₁.1 l)).2
      (by simpa using h_n_le_iterate_2) c obtain_component_6 bounded_dependence_6
  have hcF : z.val c ∈ IntermediateField.adjoin F (Set.range (z.val ∘ u₁)) :=
    (Subfield.closure_le (t := (IntermediateField.adjoin F (Set.range (z.val ∘ u₁))).toSubfield)).2
      (IntermediateField.subset_adjoin F _) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨a, ha⟩ := h_c_prime_3 _ hcF
  have h_log_norm_nonneg : 0 ≤ valuation_subring_data_reduced_basis_valuation.cone_height (.inr v : valuation_subring_data_reduced_basis_valuation E) := ((hPL E).2.1 (.inr v) 1 1).2.2.1
  have h_correction_bound : valuation_subring_data_reduced_basis_valuation.cone_relative_height (.inr v : valuation_subring_data_reduced_basis_valuation E) (z.val ∘ u') ≤ valuation_subring_data_reduced_basis_valuation.cone_height (.inr v : valuation_subring_data_reduced_basis_valuation E) := by
    unfold valuation_subring_data_reduced_basis_valuation.cone_relative_height
    split_ifs
    · exact le_rfl
    · exact h_log_norm_nonneg
  have hch₁ : valuation_subring_data_reduced_basis_valuation.cone_relative_height (.inr v : valuation_subring_data_reduced_basis_valuation E) (z.val ∘ u₁) = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.cone_relative_height
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hunit i) hi
    · rfl
  refine ⟨u', log (v (z.val c)) + valuation_subring_data_reduced_basis_valuation.cone_relative_height (.inr v : valuation_subring_data_reduced_basis_valuation E) (z.val ∘ u'),
    cone_degree_monotone_cone_fundamental_theory_4 (is_match_at 2 (by norm_num)) hu', Or.inr ⟨a, ?_, ha ▸ hvc, ?_⟩, ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at ha
    exact coeff_complex_height_bound ((map_eq_zero v).1 ha)
  · rw [← ha]
    linarith
  · have eval2_homogeneous_scaling_compatible_embedding_lifting : X.place_weight_cone_valuation_height_bounds z (.inr v) u₁ =
        X.place_weight_cone_valuation_height_bounds z (.inr v) u' + (log (v (z.val c)) + valuation_subring_data_reduced_basis_valuation.cone_relative_height (.inr v : valuation_subring_data_reduced_basis_valuation E) (z.val ∘ u')) := by
      simp only [transcendence_cone_data.place_weight_cone_valuation_height_bounds, hch₁, valuation_subring_data_reduced_basis_valuation.norm]
      rw [hmul, map_mul, Real.log_mul ((map_ne_zero v).2 coeff_complex_height_bound) ((map_ne_zero v).2 hzw)]
      ring
    rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]
    simpa using hineq

end bounded_height_framework.height_bound_conjectures_2.Cone
