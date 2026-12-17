module
public import Proofs.iterated_growth_bound
public import Proofs.poly_coeff_height_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main.gaussian_space_structure
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : bounded_height_number_field_structure g p) :
    bounded_height_number_field_structure g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, h0, he⟩

private theorem growth_function_lower_bound_quadratic_pair_derivation_vandermonde {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem growth_function_lower_bound_linear {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  le_trans (by nlinarith : b ≤ (b + 2) ^ 2) (growth_function_lower_bound_quadratic_pair_derivation_vandermonde hG b)

private theorem growth_function_lower_bound_double {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b ≤ G b :=
  le_trans (by nlinarith : 2 * b ≤ (b + 2) ^ 2) (growth_function_lower_bound_quadratic_pair_derivation_vandermonde hG b)

private theorem growth_function_iterate_monotone_pair_derivation_vandermonde {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (growth_function_lower_bound_linear hG _)

private def mk_indep_data (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : alg_indep_data_algebraic_independence_bounding where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

theorem lift_existence_of_special_elements {G G' : ℕ → ℕ} (hL : Lift G G') (f_is_additive : size_bound_class.entropy_admissibility G) (main_result_height_bound_roth_theorem_6 : finite_coefficients_bound G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) :
    ∃ t ≤ G' g, ∃ u : Fin t → P.K, (∀ l, bounded_rational_expression (G' g) P.x (u l)) ∧
      (∃ ι : Fin (2 * (P.M + 1) ^ 2) → Fin t, ∀ l, u (ι l) = pair_key_from_index P l) ∧
      ∀ a, bounded_dependence_with_constant (G (G (G g))) (P.x ∘ T) a → ∃ l, u l = a := by
  classical
  have hG := hL.1
  have hMg : P.M ≤ g := le_trans (Nat.le_add_right _ _) hP.1
  set E := mk_indep_data P T hP.2.1
  have hM : P.M + 1 ≤ G (G (G g)) :=
    ((by omega : P.M + 1 ≤ g + 1).trans (by have := growth_function_lower_bound_quadratic_pair_derivation_vandermonde hG g; nlinarith : g + 1 ≤ G g)).trans
      ((growth_function_lower_bound_linear hG _).trans (growth_function_lower_bound_linear hG _))
  have hn : Fintype.card E.τ ≤ G (G (G g)) := by
    have hT : Function.Injective T := hP.2.1.injective.of_comp
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_fin] at this
    exact (show Fintype.card E.τ = P.n from Fintype.card_fin _).le.trans (this.trans hM)
  obtain ⟨hfin, hcard⟩ := main_result_height_bound_roth_theorem_6 E _ hn
  set s := hfin.toFinset
  have hs : s.card ≤ G (G (G (G g))) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G (G (G g))) P.x :=
    ⟨hn, by simpa using hM, fun l => evaluation_divisibility_monotone ((growth_function_lower_bound_linear hG _).trans ((growth_function_lower_bound_linear hG _).trans (growth_function_lower_bound_linear hG _)))
      (hP.2.2.1 l)⟩
  have h4 : G (G (G (G g))) ≤ G' g := (growth_function_iterate_monotone_pair_derivation_vandermonde hG g (by norm_num : 4 ≤ 99)).trans (hL.2 g)
  have hframe : 2 * (P.M + 1) ^ 2 ≤ G (G (G (G g))) := by
    have h1 : (P.M + 1) ^ 2 ≤ G g := le_trans (Nat.pow_le_pow_left (by omega) 2) (growth_function_lower_bound_quadratic_pair_derivation_vandermonde hG g)
    have h2 : 2 * G g ≤ G (G g) := growth_function_lower_bound_double hG _
    exact (by omega : 2 * (P.M + 1) ^ 2 ≤ G (G g)).trans ((growth_function_lower_bound_linear hG _).trans (growth_function_lower_bound_linear hG _))
  let u : Fin (2 * (P.M + 1) ^ 2 + s.card) → P.K :=
    Fin.append (pair_key_from_index P) fun i => (s.equivFin.symm i).1
  refine ⟨2 * (P.M + 1) ^ 2 + s.card, ?_, u, ?_, ⟨Fin.castAdd _, fun l => Fin.append_left _ _ l⟩, ?_⟩
  · have h5 : 2 * G (G (G (G g))) ≤ G (G (G (G (G g)))) := growth_function_lower_bound_double hG _
    have h_iterate_bound_33 : G (G (G (G (G g)))) ≤ G' g := (growth_function_iterate_monotone_pair_derivation_vandermonde hG g (by norm_num : 5 ≤ 99)).trans (hL.2 g)
    omega
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [show u (Fin.castAdd _ i) = pair_key_from_index P i from Fin.append_left _ _ i]
      exact approx_monotone_in_bound_v2 (hframe.trans h4) (pair_index_satisfies_property P i)
    · rw [show u (Fin.natAdd _ i) = (s.equivFin.symm i).1 from Fin.append_right _ _ i]
      have hmem : ((s.equivFin.symm i).1) ∈ {f | bounded_dependence_with_constant (G (G (G g))) E.y f} :=
        hfin.mem_toFinset.mp (s.equivFin.symm i).2
      have hgen : ((s.equivFin.symm i).1) ∈ gen P.x := by
        show _ ∈ IntermediateField.adjoin ℚ (Set.range P.x)
        rw [P.adjoin_eq_top_4]; exact IntermediateField.mem_top
      exact approx_monotone_in_bound_v2 h4 (f_is_additive.2.2.2.2.1 E _ (Fin (P.M + 1)) P.x _ weighted_monomial_function hmem hgen)
  · intro a ha
    have hmem : a ∈ s := hfin.mem_toFinset.mpr ha
    refine ⟨Fin.natAdd _ (s.equivFin ⟨a, hmem⟩), ?_⟩
    rw [show u (Fin.natAdd _ (s.equivFin ⟨a, hmem⟩)) = (s.equivFin.symm (s.equivFin ⟨a, hmem⟩)).1 from
      Fin.append_right _ _ _, Equiv.symm_apply_apply]

end bounded_height_framework.derivation_valuation_main.gaussian_space_structure
