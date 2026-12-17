module
public import Proofs.dual_number_homomorphism
public import Proofs.dual_number_expansion
public import Proofs.aeval_pivot_independence
public import Proofs.homogeneous_dehomogenization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_with_localization_lift
variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t}

theorem auxiliary_structure_neighborhood_homogeneous_units.eigenvalue_property_neighborhood_homogeneous_units (hF : addition_law_exists) (hρ : abelian_function_data ρ) (hT : ∀ j, T.good_parametrization_structure j) (D : E.auxiliary_structure_neighborhood_homogeneous_units) :
    E.reduced_system_existence := by
  classical
  obtain ⟨n, ρ', h_one_le_rho, hV, hC⟩ := D.spec_map_zero_factorization hρ hT
  let G := D.group hT hV hC
  obtain ⟨o, e, h0⟩ := G.cover (0 : E.tree_truncation_data k)
  obtain ⟨-, M, cF, hhom, delta_bound_hypothesis, row_op_closed⟩ := hF k (card_minus_one r t) (Fin n) ρ' G o e h0
  have hinv : ∀ a l, ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      D.dual_number_expansion_condition cF a l P κ := fun a l => D.dual_number_lift_main_decomposition hT hV hC h0 row_op_closed a l
  choose P κ h_choose_witness_4 using hinv
  choose D₀ h_eventually_2 using fun (a c : Fin (card_minus_one r t + 1)) (m : Fin (r + 1)) =>
    homogeneous_dehomogenization_existence (k := k) c (fun m => mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2)
      (P a (index r t c).2.1 m)
  let d := Finset.univ.sup fun p : Fin (card_minus_one r t + 1) × Fin (card_minus_one r t + 1) × Fin (r + 1) =>
    D₀ p.1 p.2.1 p.2.2
  have hd : ∀ a c m, D₀ a c m ≤ d := fun a c m =>
    Finset.le_sup (f := fun p : Fin (card_minus_one r t + 1) × Fin (card_minus_one r t + 1) × Fin (r + 1) =>
      D₀ p.1 p.2.1 p.2.2) (Finset.mem_univ (a, c, m))
  choose gauge_maps_and_lattice_decompositions h_extra_52 aeval_vanishes_4 using fun a c m => h_eventually_2 a c m d (hd a c m)
  let h_omega_2 : Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) →
      MvPolynomial (Fin (card_minus_one r t + 1)) k := fun a c l =>
    if is_diagonal_index r t c then cF a c l * MvPolynomial.X c ^ (d + 1)
    else homogeneous_poly_construction c d (gauge_maps_and_lattice_decompositions a c) (κ a (index r t c).2.1) l * MvPolynomial.X c ^ M
  have hypothesis_name : ∀ c : Fin (card_minus_one r t + 1), mv_polynomial_var_image r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c :=
    fun c => (index r t).symm_apply_apply c
  have eventually_near_zero_2 : ∀ l : Fin (r + 1), is_diagonal_index r t (mv_polynomial_var_image r t l l none) := fun l => by
    simp [is_diagonal_index]
  have hint : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (card_minus_one r t + 1) → L},
      has_empty_index (nonzero_index_set r t) x → ∃ b₀, x (mv_polynomial_var_image r t b₀ b₀ none) ≠ 0 := by
    rintro L _ _ x ⟨c, hc, hx⟩
    obtain ⟨b₀, rfl⟩ := (diagonal_index_characterization c).1 ((neighborhood_set_empty_iff c).1 hc)
    exact ⟨b₀, hx⟩
  have kernel_nonzero : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (card_minus_one r t + 1) → L}, (∀ i, aeval x (ρ' i) = 0) →
      has_empty_index (nonzero_index_set r t) x → ∀ {c}, x c ≠ 0 → ∀ ε, x (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
    intro L _ _ x hx hI c hc ε
    obtain ⟨b₀, hb₀⟩ := hint hI
    exact D.nonvanishing_indexed_element hT h_one_le_rho hC hx hb₀ hc ε
  have hvc : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (card_minus_one r t + 1))
      (x y : Fin (card_minus_one r t + 1) → L), is_diagonal_index r t c → x c ≠ 0 →
      ratio_expression (M + (d + 1)) (h_omega_2 a c) (nonzero_index_set r t c) c x y = ratio_expression M (cF a c) ∅ c x y := by
    intro L _ _ a c x y hc hxc
    rw [(neighborhood_set_empty_iff c).2 hc, ← shift_invariance_derivation_height_main (cF a c) (d + 1) hxc]
    congr 1
    funext l
    simp only [h_omega_2, if_pos hc]
  have v_eval_ratio_eq : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (card_minus_one r t + 1))
      (x y : Fin (card_minus_one r t + 1) → L), ¬ is_diagonal_index r t c → x c ≠ 0 →
      ratio_expression (M + (d + 1)) (h_omega_2 a c) (nonzero_index_set r t c) c x y =
        ratio_expression (d + 1) (homogeneous_poly_construction c d (gauge_maps_and_lattice_decompositions a c) (κ a (index r t c).2.1)) (nonzero_index_set r t c) c x y := by
    intro L _ _ a c x y hc hxc
    rw [← shift_invariance_derivation_height_main (homogeneous_poly_construction c d (gauge_maps_and_lattice_decompositions a c) (κ a (index r t c).2.1)) M hxc, add_comm M]
    congr 1
    funext l
    simp only [h_omega_2, if_neg hc]
  have complex_sign_to_zmod2 : ∀ {L : Type} [Field L] [Algebra k L] {x y : Fin (card_minus_one r t + 1) → L},
      bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ' x y → has_empty_index (nonzero_index_set r t) x → ∀ a c, x c ≠ 0 →
      ratio_expression (M + (d + 1)) (h_omega_2 a c) (nonzero_index_set r t c) c x y =
        ratio_expression M (cF a (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none)) ∅
          (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none) x y := by
    intro L _ _ x y hxy hI a c hxc
    by_cases hc : is_diagonal_index r t c
    · have hcc : mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none = c := by
        obtain ⟨h1, h2⟩ := hc
        conv_rhs => rw [← hypothesis_name c]
        rw [h1, h2]
      rw [hcc, hvc a c x y hc hxc]
    · have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
      have hc' : x (mv_polynomial_var_image r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by rwa [hypothesis_name c]
      rw [v_eval_ratio_eq a c x y hc hxc, eval_homogeneous_poly_formula hc d (gauge_maps_and_lattice_decompositions a c) _ y hxc (kernel_nonzero hx hI hxc none)
          (fun j => kernel_nonzero hx hI hxc _),
        homogeneous_coefficient_expansion D hT h_one_le_rho hC hhom delta_bound_hypothesis (h_choose_witness_4 a (index r t c).2.1) hxy (kernel_nonzero hx hI hxc none) hc', hypothesis_name c]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [aeval_vanishes_4 a c m L x hxc]
      beta_reduce
      field_simp
      ring
  refine ⟨card_minus_one r t, n, ρ', G, fun R _ _ => AddEquiv.refl _, o, e,
    ⟨M + (d + 1), card_minus_one r t + 1, h_omega_2, nonzero_index_set r t, ?_, ?_, ?_, ?_⟩, rfl, h_one_le_rho, fun R S _ _ _ _ f P => rfl, h0,
    fun b => neighborhood_set_empty_iff b, ?_⟩
  · intro a c l
    by_cases hc : is_diagonal_index r t c
    · simp only [h_omega_2, if_pos hc]
      exact (hhom a c l).mul (isHomogeneous_X_pow c (d + 1))
    · simp only [h_omega_2, if_neg hc]
      rw [add_comm M]
      exact (homogeneous_poly_is_homogeneous_neighborhood_homogeneous_units c d (h_extra_52 a c) _ l).mul (isHomogeneous_X_pow c M)
  · intro L _ _ x hx hI c hxc l hl
    rcases neighborhood_set_mem_cases hl with rfl | ⟨j, rfl⟩
    · exact kernel_nonzero hx hI hxc none
    · exact kernel_nonzero hx hI hxc _
  · intro L _ _ x hx hI a c hxc
    by_cases hc : is_diagonal_index r t c
    · rw [hvc a c x x hc hxc]
      have h1 : ∑ l, aeval x (cF a c l) * x l = 0 := by simpa using congrArg (aeval x) (delta_bound_hypothesis a c)
      simp [ratio_expression, h1]
    · rw [v_eval_ratio_eq a c x x hc hxc, eval_homogeneous_poly_formula hc d (gauge_maps_and_lattice_decompositions a c) _ x hxc (kernel_nonzero hx hI hxc none)
        (fun j => kernel_nonzero hx hI hxc _)]
      rw [Finset.sum_eq_zero (fun m _ => by rw [show ∀ u v : L, u * v - v * u = 0 from fun u v => by ring,
          zero_div, mul_zero]),
        Finset.sum_eq_zero (fun j _ => by rw [div_self (kernel_nonzero hx hI hxc _), div_self (kernel_nonzero hx hI hxc none), sub_self,
          mul_zero]), add_zero]
  · intro L _ _ x y hxy hI a b b' hb hb'
    have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
    rw [complex_sign_to_zmod2 hxy hI a b hb, complex_sign_to_zmod2 hxy hI a b' hb',
      ← main_implication_3.homogeneous_wronskian_formula (hhom a _) (delta_bound_hypothesis a _) (kernel_nonzero hx hI hb none),
      ← main_implication_3.homogeneous_wronskian_formula (hhom a _) (delta_bound_hypothesis a _) (kernel_nonzero hx hI hb' none)]
    exact functor_structure.aeval_sum_independent_of_pivot G h_one_le_rho row_op_closed hxy (kernel_nonzero hx hI hb none) (kernel_nonzero hx hI hb' none) (eventually_near_zero_2 _) (eventually_near_zero_2 _) a
  · intro R _ _ b x y P Q hP hQ
    show G.solution_point_data (P - Q) o fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
      TrivSqZeroExt.inr (∑ l, aeval x (h_omega_2 a b l) * y l)
    by_cases hb : is_diagonal_index r t b
    · have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (G.valuation_condition_equiv_invariance hQ).1
      have h_sum_elim_eq_2 : (fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
          TrivSqZeroExt.inr (∑ l, aeval x (h_omega_2 a b l) * y l) : Fin (card_minus_one r t + 1) → DualNumber R) =
          fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) + TrivSqZeroExt.inr (∑ l, aeval x (cF a b l) * y l) :=
        funext fun a => by simp only [h_omega_2, if_pos hb, map_mul, map_pow, aeval_X, hxb, one_pow, mul_one]
      rw [h_sum_elim_eq_2]
      exact row_op_closed R b x y P Q hP hQ
    · by_cases hR : Subsingleton R
      · have : Subsingleton (DualNumber R) :=
          ⟨fun u v => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        have h := row_op_closed R b x y P Q hP hQ
        convert h using 1
      · rw [not_subsingleton_iff_nontrivial] at hR
        have : Nontrivial (DualNumber R) :=
          ⟨⟨0, 1, fun h => zero_ne_one (α := R) (by simpa using congrArg TrivSqZeroExt.fst h)⟩⟩
        exact absurd (G.affine_open_contains_evaluation_range hQ) hb

end functor_with_localization_lift
end valuation_height_bounds_3.derivation_height_main
