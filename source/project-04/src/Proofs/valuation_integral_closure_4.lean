import Proofs.valuation_covering_conditions
import Proofs.transcendence_basis_transfer_2
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.dvr_valuation_independence.W
open IntermediateField Set transcendence_main_conjectures.W Polynomial
open derivation_approximation_framework (is_orthogonal_all_levels ht field_extension_finitely_generated height_one_le_derivation_approximation_framework valuation_le_height ht_monotone_in_diameter height_attained)
open reduction_valuation_roth (Over)
open scoped Classical
section
variable (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def valuation_bound_coefficient_valuation_bound (z : ι → K) (m : ℕ) (w : K) : Prop := ∀ O, Over k O → O.valuation w ≤ ht z O ^ m
variable {k} {z : ι → K} {m m' : ℕ} {w w' φ : K}
theorem valuation_bound_coefficient_valuation_bound.mono (h : valuation_bound_coefficient_valuation_bound k z m w) (l : m ≤ m') : valuation_bound_coefficient_valuation_bound k z m' w := fun O o => (h O o).trans (pow_le_pow_right₀ (height_one_le_derivation_approximation_framework _ _) l)
theorem valuation_bound_coefficient_valuation_bound.sub_2 (h : valuation_bound_coefficient_valuation_bound k z m (φ * w)) (h' : valuation_bound_coefficient_valuation_bound k z m (φ * w')) : valuation_bound_coefficient_valuation_bound k z m (φ * (w - w')) := fun O o => by
  rw [mul_sub]
  exact O.valuation.map_sub_le (h O o) (h' O o)
theorem valuation_bound_coefficient_valuation_bound.mul (h : valuation_bound_coefficient_valuation_bound k z m w) (h' : valuation_bound_coefficient_valuation_bound k z m' w') : valuation_bound_coefficient_valuation_bound k z (m + m') (w * w') := fun O o => by
  rw [map_mul, pow_add]
  exact mul_le_mul' (h O o) (h' O o)
theorem valuation_bound_coefficient_valuation_bound.pow (h : valuation_bound_coefficient_valuation_bound k z m w) (e : ℕ) : valuation_bound_coefficient_valuation_bound k z (m * e) (w ^ e) := fun O o => by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left' (h O o) e
theorem valuation_bound_of_tuple_element (i : ι) : valuation_bound_coefficient_valuation_bound k z 1 (z i) := fun O _ => (valuation_le_height z O i).trans_eq (pow_one _).symm
theorem valuation_bound_aeval_valuation_bound_and_integral_closure (q : MvPolynomial ι k) : valuation_bound_coefficient_valuation_bound k z q.totalDegree (MvPolynomial.aeval z q) := fun O o => by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine O.valuation.map_sum_le fun α hα => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod (g := fun i => ht z O ^ α i) fun i _ => ?_).trans ?_)
  · rw [map_pow]
    exact pow_le_pow_left' (valuation_le_height z O i) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (height_one_le_derivation_approximation_framework _ _) (MvPolynomial.le_totalDegree hα)
variable {F κ : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype κ]
theorem over_comap_algebra_map_valuation_bound_and_integral_closure {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c
theorem valuation_bound_coefficient_valuation_bound.up {y : κ → F} {a : F} (s : ∀ i, algebraMap F K (y i) ∈ range z) (h : valuation_bound_coefficient_valuation_bound k y m a) : valuation_bound_coefficient_valuation_bound k z m (algebraMap F K a) := fun O o => by
  obtain ⟨β, hβ, -, e⟩ := height_attained (b := y) (O := O.comap (algebraMap F K))
  have := h _ (over_comap_algebra_map_valuation_bound_and_integral_closure o)
  rw [← e, ← map_pow, ValuationSubring.valuation_le_iff] at this
  obtain ⟨c, rfl⟩ := this
  rw [map_mul, map_mul, map_pow, map_pow]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)).trans (pow_le_pow_left' ?_ _)
  rcases hβ with rfl | ⟨i, rfl⟩
  · rw [map_one, map_one]
    exact height_one_le_derivation_approximation_framework _ _
  · obtain ⟨j, e⟩ := s i
    exact e ▸ valuation_le_height z O j

theorem linear_form_in_pi_rho {O : ValuationSubring K} {g : K[X]} : g ∈ liftsRing (algebraMap O K) ↔ ∀ i, g.coeff i ∈ O := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  exact forall_congr' fun i => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
theorem const_poly_in_liftsRing {O : ValuationSubring K} {a : K} (h : a ∈ O) : C a ∈ liftsRing (algebraMap O K) := ⟨C ⟨a, h⟩, map_C _⟩
theorem eval_pair_in {O : ValuationSubring K} (g : O[X]) (x : O) : O.valuation ((g.map (algebraMap O K)).eval (x : K)) ≤ 1 := by
  have : (g.map (algebraMap O K)).eval (x : K) = algebraMap O K (g.eval x) := (eval_map_algebraMap g _).trans (aeval_algebraMap_apply_eq_algebraMap_eval x g)
  rw [this]
  exact O.valuation_le_one _
theorem monic_root_in_subring {O : ValuationSubring K} {g : K[X]} {x : K} (h : g ∈ liftsRing (algebraMap O K)) (deg_lex_monomial_order : g.Monic) (e : g.eval x = 0) : x ∈ O := by
  obtain ⟨g₀, rfl, -, m₀⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_liftsRing _ _).2 h) deg_lex_monomial_order
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (x := x) ⟨g₀, m₀, by rwa [eval₂_eq_eval_map]⟩
  exact y.2
theorem valuation_eval_unit_for_divisor {O : ValuationSubring K} {g G : K[X]} {x : K} (hx : x ∈ O) (h : g ∈ liftsRing (algebraMap O K)) (H : G ∈ liftsRing (algebraMap O K))
    (l : O.valuation g.leadingCoeff = 1) (d : g ∣ G) (u : O.valuation (G.eval x) = 1) : O.valuation (g.eval x) = 1 := by
  have le_E_j : g.leadingCoeff ≠ 0 := fun e => by simp [e] at l
  have li : O.valuation g.leadingCoeff⁻¹ = 1 := by rw [map_inv₀, l, inv_one]
  obtain ⟨g₀, e₀, -, m₀⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_liftsRing _ _).2 (mul_mem h (const_poly_in_liftsRing ((O.valuation_le_one_iff _).1 li.le))))
    (monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.1 le_E_j))
  obtain ⟨G₀, rfl⟩ := H
  obtain ⟨q, rfl⟩ := (map_dvd_map (algebraMap O K) Subtype.val_injective (y := G₀) m₀).1 (by
    rw [e₀]
    exact ((isUnit_C.2 (inv_ne_zero le_E_j).isUnit).mul_right_dvd).2 d)
  have a := eval_pair_in g₀ ⟨x, hx⟩
  rw [coe_mapRingHom, Polynomial.map_mul, eval_mul, map_mul] at u
  have b := le_antisymm a (u.ge.trans (mul_le_of_le_one_right' (eval_pair_in q ⟨x, hx⟩)))
  rwa [e₀, eval_mul, eval_C, map_mul, li, mul_one] at b
end

theorem le_of_le_default (x : ℕ) (h : 2 ≤ x) : x ≤ x ^ 4 ∧ (x ^ 4 + 1) ^ (3 * x ^ 4 + 2) ≤ x ^ x ^ 9 := by
  have a : x ≤ x ^ 4 := Nat.le_self_pow (by omega) x
  have b : x ^ 4 + 1 ≤ x ^ 5 := by rw [pow_succ x 4]; nlinarith
  have c : 2 ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left h 5
  refine ⟨a, (Nat.pow_le_pow_left b _).trans ((pow_mul x _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) ?_))⟩
  rw [show x ^ 9 = x ^ 5 * x ^ 4 from pow_add x 5 4]
  nlinarith

theorem height_valuation_characterization {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {z : ι → K} {m : ℕ} {w : K} : hensel_lift_main k z m ![w] ↔ ∃ φ ≠ 0, valuation_bound_coefficient_valuation_bound k z m φ ∧ valuation_bound_coefficient_valuation_bound k z m (φ * w) := by
  refine exists_congr fun φ => and_congr_right fun _ => ⟨fun h => ⟨fun O o => (le_mul_of_one_le_right' (height_one_le_derivation_approximation_framework _ _)).trans (h O o), fun O o => ?_⟩, fun ⟨a, b⟩ O o => ?_⟩
  · rw [map_mul]
    exact (mul_le_mul' le_rfl (valuation_le_height ![w] O 0)).trans (h O o)
  · obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := height_attained (b := ![w]) (O := O)
    · rw [← e, map_one, mul_one]
      exact a O o
    · rw [← e, ← map_mul, Subsingleton.elim i 0]
      exact b O o

theorem combined_construction (main_result_instance_height_and_bounded_denominators : transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2) (weierstrass_main_theorem_application : transcendence_main_conjectures.W.transcendental_extension_step) (block_to_move_alt : transcendence_main_conjectures.W.prop_covering_without_solutions) (polynomial_factorization_bound_instance : transcendence_main_conjectures.W.polynomial_factorization_bound_ackermann_growth_bounds_2) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) {k F K : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] {n d S B : ℕ} (al : vanishing_ideal_cone_geometry n S B) (d2 : 2 ≤ d) (nd : n ≤ d) (hS : (d + 1) ^ (3 * d + 2) ≤ S) {z : Fin (n + 1) → K} {y : Fin n → F}
    (e : ∀ i, algebraMap F K (y i) = z i.succ) (tb : IsTranscendenceBasis k z) (fg : field_extension_finitely_generated k K) (top : adjoin k (range y) = ⊤) (tr : Transcendental F (z 0)) {T : Set K}
    {p : MvPolynomial (Fin (n + 1)) k} (p0 : p ≠ 0) (pd : p.totalDegree ≤ d) (hp : ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 →
      entropy_condition (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1) :
    ∃ Ξ : Finset K, Ξ.card ≤ (B + S) ^ 2 ∧ (∀ ξ ∈ Ξ, hensel_lift_main k z ((B + S) ^ 2) ![ξ]) ∧ type_c k (Fin (n + 1)) T Ξ := by
  have := derivation_approximation_framework.char_zero_extension k K
  have := derivation_approximation_framework.char_zero_extension k F
  obtain ⟨P, nonvanishing_product_lambda_action_and_filtration, pivot_condition, exponential_nilpotent⟩ : ∃ P : F[X], aeval (z 0) P = MvPolynomial.aeval z p ∧ P.natDegree ≤ d ∧ ∀ i, valuation_bound_coefficient_valuation_bound k y d (P.coeff i) := by
    let Φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] F[X] := (mapAlgHom (MvPolynomial.aeval y)).comp (MvPolynomial.finSuccEquiv k n).toAlgHom
    have h : ((aeval (z 0) : F[X] →ₐ[F] K).restrictScalars k).comp Φ = MvPolynomial.aeval z := MvPolynomial.algHom_ext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [Φ, MvPolynomial.finSuccEquiv_X_zero]
      · simp [Φ, MvPolynomial.finSuccEquiv_X_succ, e]
    refine ⟨Φ p, DFunLike.congr_fun h p, natDegree_map_le.trans (((MvPolynomial.natDegree_finSuccEquiv p).trans_le (MvPolynomial.degreeOf_le_totalDegree p 0)).trans pd), fun i => ?_⟩
    have : (Φ p).coeff i = MvPolynomial.aeval y ((MvPolynomial.finSuccEquiv k n p).coeff i) := coeff_map _ i
    rw [this]
    refine (valuation_bound_aeval_valuation_bound_and_integral_closure _).mono ?_
    rcases eq_or_ne ((MvPolynomial.finSuccEquiv k n p).coeff i) 0 with h | h
    · rw [h]; exact Nat.zero_le _
    · exact ((Nat.le_add_right _ i).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i h)).trans pd
  have P0 : P ≠ 0 := fun h => p0 (tb.1.eq_zero_of_aeval_eq_zero p (by rw [← nonvanishing_product_lambda_action_and_filtration, h, map_zero]))
  obtain ⟨c, eval_map_algebraMap_commutes_congruence_valuation_properties⟩ : ∃ c, P.leadingCoeff = c := ⟨_, rfl⟩
  have c0 : c ≠ 0 := eval_map_algebraMap_commutes_congruence_valuation_properties ▸ leadingCoeff_ne_zero.2 P0
  have tuple_x : valuation_bound_coefficient_valuation_bound k y d c := eval_map_algebraMap_commutes_congruence_valuation_properties ▸ exponential_nilpotent _
  obtain ⟨f, A, N, teichmuller_rep_eval, pair_zero_eq_encode_decode_state, fd, ne, combined_param, monomial_weight, hb⟩ := polynomial_factorization_bound_instance k F d (P * C c⁻¹) (eval_map_algebraMap_commutes_congruence_valuation_properties ▸ monic_mul_leadingCoeff_inv P0) ((natDegree_mul_C_le _ _).trans pivot_condition)
  obtain ⟨u, exists_derivative_operator⟩ : ∃ u, (d + 1) ^ (3 * d) = u := ⟨_, rfl⟩
  have u1 : d.factorial ≤ u := (Nat.factorial_le_pow d).trans ((Nat.pow_le_pow_left (Nat.le_succ d) d).trans (exists_derivative_operator ▸ Nat.pow_le_pow_right (by omega) (by omega)))
  have primrec_snd_unpair : d ≤ u := (Nat.self_le_factorial d).trans u1
  have witt_vector_generator_root_height_bounds_3_2 : (d + 1) ^ 6 ≤ S := (Nat.pow_le_pow_right (by omega) (by omega)).trans hS
  have u4 : 2 * (d * u + u) ≤ S := by
    rw [pow_add, exists_derivative_operator] at hS
    nlinarith [Nat.zero_le (d * d * u), Nat.mul_le_mul_right u (Nat.mul_le_mul d2 d2)]
  have h_snd_bound : (d + 1) + (d + 1) * (d + 1) + 1 ≤ (d + 1) ^ 3 := by nlinarith [Nat.mul_le_mul d2 d2, Nat.zero_le (d * d * d)]
  have h_inv_pow6_lower : (d + 1) ^ 3 ≤ S := (Nat.pow_le_pow_right (by omega) (by omega)).trans witt_vector_generator_root_height_bounds_3_2
  rw [exists_derivative_operator] at hb
  have phi_is_nonzero : c ^ u ≠ 0 := pow_ne_zero _ c0
  have index_three := tuple_x.pow u
  have box_power : ∀ a ∈ ↑A ∪ range f.coeff, valuation_bound_coefficient_valuation_bound k y (d * u) (c ^ u * a) := fun a ha O o => by
    have v0 : 0 < O.valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 c0)
    have := hb O o (ht y O ^ d / O.valuation c) ((one_le_div₀ v0).2 (tuple_x O o)) (fun i => by
      rw [coeff_mul_C, map_mul, map_inv₀, div_eq_mul_inv]
      exact mul_le_mul' (exponential_nilpotent i O o) le_rfl) a ha
    rwa [div_pow, le_div_iff₀ (pow_pos v0 _), ← pow_mul, ← map_pow, ← map_mul, mul_comm a] at this
  have ind : AlgebraicIndependent k y := .of_comp (IsScalarTower.toAlgHom k F K) (by
    convert tb.1.comp _ (Fin.succ_injective n) using 1
    exact funext e)
  have vec_val_fin_to_nat_valued : ∀ {w : F}, valuation_bound_coefficient_valuation_bound k y (d * u + u) (c ^ u * w) → hensel_lift_main k y S ![w] := fun h => height_valuation_characterization.2 ⟨_, phi_is_nonzero, index_three.mono (by omega), h.mono (by omega)⟩
  obtain ⟨Ξ, h_lift_cond_2, teichmuller_lift_data, color_branch_selection⟩ := al k F y 1 (insert c (Finset.univ.image y ∪ A.offDiag.image fun q => q.1 - q.2)) ⟨by omega,
    ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, top.ge mem_top⟩ : adjoin k (range y)))⟩,
    eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (subset_insert _ _))), by rw [top, IntermediateField.finrank_top]; omega, by
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans ?_)
        (Finset.card_image_le.trans ?_))) 1) (h_snd_bound.trans h_inv_pow6_lower))
      · rw [Finset.card_univ, Fintype.card_fin]; omega
      · rw [Finset.offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul combined_param combined_param), by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag]
      rintro (h | ⟨i, -, h⟩ | ⟨q, h, h'⟩)
      · exact c0 h.symm
      · exact ind.ne_zero i h
      · exact h.2.2 (sub_eq_zero.1 h'), fun τ hτ => vec_val_fin_to_nat_valued (by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag] at hτ
      rcases hτ with rfl | rfl | ⟨i, -, rfl⟩ | ⟨q, h, rfl⟩
      · rw [mul_one]; exact index_three.mono (by omega)
      · exact (index_three.mul tuple_x).mono (by omega)
      · exact (index_three.mul (valuation_bound_of_tuple_element i)).mono (by omega)
      · exact ((box_power _ (.inl h.1)).sub_2 (box_power _ (.inl h.2.1))).mono (by omega))⟩
  obtain ⟨t, cylinder_indicator⟩ : ∃ t, aeval (z 0) f = t := ⟨_, rfl⟩
  have tt : Transcendental F t := cylinder_indicator ▸ tr.aeval f pair_zero_eq_encode_decode_state.ne' (by rw [teichmuller_rep_eval.leadingCoeff]; exact one_mem _)
  have := derivation_approximation_framework.char_zero_extension F F⟮t⟯
  have : IsScalarTower k F⟮t⟯ K := .of_algebraMap_eq fun _ => rfl
  have c1 := weierstrass_main_theorem_application k F F⟮t⟯ n (AdjoinSimple.gen F t) A _ _ ((transcendental_algebraMap_iff (algebraMap F⟮t⟯ K).injective).1 tt)
    (lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)) ne
    (fun a ha a' ha' h => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag]
      exact .inr (.inr ⟨(a, a'), ⟨ha, ha', h⟩, rfl⟩)) color_branch_selection
  have val_der_bound : (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)).Monic := (teichmuller_rep_eval.map _).sub_of_left (degree_C_le.trans_lt (by
    rw [teichmuller_rep_eval.degree_map]
    exact natDegree_pos_iff_degree_pos.1 pair_zero_eq_encode_decode_state))
  have chi_zero_eq_y : aeval (z 0) (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)) = 0 := by
    rw [map_sub, aeval_map_algebraMap, aeval_C, cylinder_indicator, AdjoinSimple.algebraMap_gen, sub_self]
  have degree_eq_e : (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)).map (algebraMap F⟮t⟯ K) = f.map (algebraMap F K) - C t := by
    rw [Polynomial.map_sub, Polynomial.map_map, map_C, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_eq]
  have eval_sum_poly : ∀ M : IntermediateField F⟮t⟯ K, z 0 ∈ M → adjoin k (range z) ≤ (M.restrictScalars F).restrictScalars k := fun M h => adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    refine Fin.cases h (fun i => ?_) i
    rw [← e]
    exact (M.restrictScalars F).algebraMap_mem _)
  have : Algebra.IsAlgebraic F⟮t⟯ K := ⟨fun a => by
    have h1 := (tb.isAlgebraic_field.isAlgebraic a).tower_top_of_subalgebra_le (A := (adjoin k (range z)).toSubalgebra)
      (B := (((algebraicClosure F⟮t⟯ K).restrictScalars F).restrictScalars k).toSubalgebra) (eval_sum_poly _ (mem_algebraicClosure_iff'.2 ⟨_, val_der_bound, chi_zero_eq_y⟩))
    have h2 : IsAlgebraic (algebraicClosure F⟮t⟯ K) a := h1
    exact h2.restrictScalars _⟩
  have c2 := block_to_move_alt k F⟮t⟯ K (derivation_approximation_framework.field_extension_finitely_generated.fin (derivation_approximation_framework.field_extension_finitely_generated.top (k := k) (Ω := F⟮t⟯) (K := K) fg)) _ _ _ T c1 fun O o hu => by
    have h1 : ∀ τ ∈ insert c (Finset.univ.image y ∪ A.offDiag.image fun q => q.1 - q.2), O.valuation (algebraMap F K τ) = 1 := fun τ h => hu _ (.inl ⟨τ, h, rfl⟩)
    have h2 : ∀ a ∈ A, O.valuation (t - algebraMap F K a) = 1 := fun a h => hu _ (.inr ⟨a, h, rfl⟩)
    have h3 : ∀ i, algebraMap F K (y i) ∈ O := fun i => (O.valuation_le_one_iff _).1 (h1 _ (by simp)).le
    have h4 := h1 c (Finset.mem_insert_self _ _)
    have h5 : ∀ {m a}, valuation_bound_coefficient_valuation_bound k y m a → O.valuation (algebraMap F K a) ≤ 1 := fun h =>
      (h.up (z := algebraMap F K ∘ y) (fun i => ⟨i, rfl⟩) O o).trans (pow_le_one' (ht_monotone_in_diameter le_rfl fun i => (O.valuation_le_one_iff _).2 (h3 i)) _)
    have reduction_coordinate_height_dichotomy : ∀ a ∈ ↑A ∪ range f.coeff, algebraMap F K a ∈ O := fun a ha => by
      have := h5 (box_power a ha)
      rwa [map_mul, map_mul, map_pow, map_pow, h4, one_pow, one_mul, O.valuation_le_one_iff] at this
    have h7 : t ∈ O := by
      obtain ⟨a, ha⟩ := ne
      simpa using O.add_mem _ _ ((O.valuation_le_one_iff _).1 (h2 a ha).le) (reduction_coordinate_height_dichotomy a (.inl ha))
    have l1 : f.map (algebraMap F K) ∈ liftsRing (algebraMap O K) := linear_form_in_pi_rho.2 fun i => by rw [coeff_map]; exact reduction_coordinate_height_dichotomy _ (.inr ⟨i, rfl⟩)
    have q_times_H1_times_exp_le_H1_pi := sub_mem l1 (const_poly_in_liftsRing h7)
    rw [← degree_eq_e] at q_times_H1_times_exp_le_H1_pi
    have z0 : z 0 ∈ O := monic_root_in_subring q_times_H1_times_exp_le_H1_pi (val_der_bound.map _) (by rwa [eval_map_algebraMap])
    have gb_result : ((∏ a ∈ A, (f - C a)) ^ N).map (algebraMap F K) = (∏ a ∈ A, (f.map (algebraMap F K) - C (algebraMap F K a))) ^ N := by
      simp only [Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub, map_C]
    have l_sq_le_g := pow_mem (prod_mem fun a (ha : a ∈ A) => sub_mem l1 (const_poly_in_liftsRing (reduction_coordinate_height_dichotomy a (.inl ha)))) N
    rw [← gb_result] at l_sq_le_g
    have un : ∀ g : F[X], (∀ i, algebraMap F K (g.coeff i) ∈ O) → O.valuation (algebraMap F K g.leadingCoeff) = 1 → g ∣ P * C c⁻¹ * derivative f →
        O.valuation (aeval (z 0) g) = 1 := fun g a b h => by
      rw [← eval_map_algebraMap]
      refine valuation_eval_unit_for_divisor z0 (linear_form_in_pi_rho.2 fun i => by rw [coeff_map]; exact a i) l_sq_le_g
        (by rwa [leadingCoeff_map]) (Polynomial.map_dvd _ (h.trans monomial_weight)) ?_
      rw [gb_result, eval_pow, eval_prod, map_pow, map_prod, Finset.prod_eq_one, one_pow]
      intro a ha
      rw [eval_sub, eval_C, eval_map_algebraMap, cylinder_indicator, h2 a ha]
    obtain ⟨r1, r2⟩ := hp O o (fun i => Fin.cases z0 (fun i => e i ▸ h3 i) i)
      (nonvanishing_product_lambda_action_and_filtration ▸ un P (fun i => (O.valuation_le_one_iff _).1 (h5 (exponential_nilpotent i))) (eval_map_algebraMap_commutes_congruence_valuation_properties ▸ h4) ((dvd_mul_right _ _).mul_right _))
    refine ⟨fun δ hδ => r1 δ fun a ha => eta F⟮t⟯ K O (z 0) _ δ ⟨val_der_bound, chi_zero_eq_y, fun i => by rw [← coeff_map]; exact linear_form_in_pi_rho.1 q_times_H1_times_exp_le_H1_pi i, ?_⟩ hδ a
      (eval_sum_poly F⟮t⟯⟮z 0⟯ (mem_adjoin_simple_self _ _) ha :), r2⟩
    rw [derivative_sub, derivative_C, sub_zero, derivative_map, aeval_map_algebraMap]
    refine un _ (fun i => ?_) ?_ (dvd_mul_left _ _)
    · rw [coeff_derivative, map_mul]
      refine O.mul_mem _ _ (reduction_coordinate_height_dichotomy _ (.inr ⟨_, rfl⟩)) ?_
      rw [map_add, map_natCast, map_one]
      exact O.add_mem _ _ (natCast_mem O i) O.one_mem
    · rw [leadingCoeff_derivative, teichmuller_rep_eval.leadingCoeff, one_mul, map_natCast]
      have a := (O.valuation_le_one_iff _).2 (o (f.natDegree : k)⁻¹)
      rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 pair_zero_eq_encode_decode_state.ne')))] at a
      exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) a
  obtain ⟨G, hG⟩ : ∃ G : Finset K, G = insert 1 (A.image (fun a => t - algebraMap F K a) ∪ Finset.image₂ (fun a a' => algebraMap F K (a - a')) A A) := ⟨_, rfl⟩
  have cG : G.card ≤ (d + 1) ^ 3 := ((congrArg Finset.card hG).trans_le (Finset.card_insert_le _ _)).trans ((Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_image_le.trans combined_param) ((Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul combined_param combined_param)))) 1).trans h_snd_bound)
  have sz : ∀ i, algebraMap F K (y i) ∈ range z := fun i => ⟨_, (e i).symm⟩
  have large_exponent_constant : ∀ a ∈ ↑A ∪ range f.coeff, valuation_bound_coefficient_valuation_bound k z (d * u) (algebraMap F K (c ^ u) * algebraMap F K a) := fun a ha => by rw [← map_mul]; exact (box_power a ha).up sz
  have degree_formula_local_embedding_approximation : valuation_bound_coefficient_valuation_bound k z (d * u + u) (algebraMap F K (c ^ u) * t) := fun O o => by
    rw [← cylinder_indicator, aeval_eq_sum_range, Finset.mul_sum]
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    have := Finset.mem_range.1 hi
    exact ((large_exponent_constant _ (.inr ⟨i, rfl⟩)).mul ((valuation_bound_of_tuple_element (k := k) (z := z) 0).pow i)).mono (by omega) O o
  have cone_membership_divisibility : ∀ g ∈ G, hensel_lift_main k z (d * u + u) ![g] := fun g hg => height_valuation_characterization.2 ⟨_, (_root_.map_ne_zero _).2 phi_is_nonzero, (index_three.up sz).mono (by omega), by
    simp only [hG, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image₂] at hg
    rcases hg with rfl | ⟨a, h, rfl⟩ | ⟨a, h, a', h', rfl⟩
    · rw [mul_one]; exact (index_three.up sz).mono (by omega)
    · exact degree_formula_local_embedding_approximation.sub_2 ((large_exponent_constant a (.inl h)).mono (by omega))
    · rw [map_sub]; exact ((large_exponent_constant a (.inl h)).sub_2 (large_exponent_constant a' (.inl h'))).mono (by omega)⟩
  refine ⟨(insert 1 Ξ ×ˢ G ×ˢ G).image fun q => algebraMap F K q.1 * q.2.1 / q.2.2, Finset.card_image_le.trans ?_, fun ξ hξ => ?_, fun O o => ?_⟩
  · rw [Finset.card_product, Finset.card_product, pow_two]
    refine Nat.mul_le_mul ((Finset.card_insert_le _ _).trans (by omega)) ((Nat.mul_le_mul cG cG).trans ?_)
    rw [← pow_add]
    exact witt_vector_generator_root_height_bounds_3_2.trans (Nat.le_add_left _ _)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hξ
    simp only [Finset.mem_product] at hq
    have a : hensel_lift_main k z B ![algebraMap F K q.1] := by
      rcases Finset.mem_insert.1 hq.1 with h | h
      · have : valuation_bound_coefficient_valuation_bound k z B 1 := fun O _ => by rw [map_one]; exact one_le_pow₀ (height_one_le_derivation_approximation_framework _ _)
        exact height_valuation_characterization.2 ⟨1, one_ne_zero, this,   by rwa [h, map_one, mul_one]⟩
      · obtain ⟨φ, a1, a2, a3⟩ := height_valuation_characterization.1 (teichmuller_lift_data _ h)
        exact height_valuation_characterization.2 ⟨_, (_root_.map_ne_zero _).2 a1, a2.up sz, by rw [← map_mul]; exact a3.up sz⟩
    have b := ((main_result_instance_height_and_bounded_denominators k K _ _ z z _ _).2.2.2 _ _ ((main_result_instance_height_and_bounded_denominators k K _ _ z z _ _).2.2.2 _ _ a (cone_membership_divisibility _ hq.2.1)).1 (cone_membership_divisibility _ hq.2.2)).2.1
    exact ((main_result_instance_height_and_bounded_denominators k K _ (Fin 1) z _ _ _).2.1 b).1 (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  · obtain ⟨A', β, h, s, r⟩ := c2 O o
    refine ⟨A', β, h, s.trans ?_, r⟩
    have mG : ∀ g ∈ insert 1 ((fun a => AdjoinSimple.gen F t - algebraMap F F⟮t⟯ a) '' A ∪ image2 (fun a a' => algebraMap F F⟮t⟯ (a - a')) A A),
        algebraMap F⟮t⟯ K g ∈ G := fun g hg => by
      simp only [hG, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image₂]
      rcases hg with rfl | ⟨a, h, rfl⟩ | ⟨a, h, a', h', rfl⟩
      · exact .inl (map_one _)
      · exact .inr (.inl ⟨a, h, rfl⟩)
      · exact .inr (.inr ⟨a, h, a', h', rfl⟩)
    rintro _ ⟨_, ⟨c', h1, g, h2, g', h3, rfl⟩, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(c', algebraMap F⟮t⟯ K g, algebraMap F⟮t⟯ K g'), Finset.mem_product.2 ⟨Finset.mem_insert.2 h1, Finset.mem_product.2 ⟨mG g h2, mG g' h3⟩⟩, ?_⟩)
    rw [map_div₀, map_mul]
    rfl

theorem complexity_bound_axioms_assembly (main_result_instance_height_and_bounded_denominators : transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2) (weierstrass_main_theorem_application : transcendence_main_conjectures.W.transcendental_extension_step) (block_to_move_alt : transcendence_main_conjectures.W.prop_covering_without_solutions) (polynomial_factorization_bound_instance : transcendence_main_conjectures.W.polynomial_factorization_bound_ackermann_growth_bounds_2) (transcendence_basis_linear_vanishing : transcendence_main_conjectures.W.mv_polynomial_valuation_unit) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) : transcendence_main_conjectures.W.inductive_bound_step := by
  intro n s B al k K _ _ _ _ z θ T transcendence_basis_degree_bound
  obtain ⟨p, p0, pd, hp⟩ := transcendence_basis_linear_vanishing k K n s z θ T transcendence_basis_degree_bound
  obtain ⟨poincare_series_poincare_series_automorphic_2, tb, top, -⟩ := transcendence_basis_degree_bound
  obtain ⟨a, b⟩ := le_of_le_default (s + 2) (Nat.le_add_left _ _)
  refine combined_construction main_result_instance_height_and_bounded_denominators weierstrass_main_theorem_application block_to_move_alt polynomial_factorization_bound_instance eta (F := adjoin k (range (z ∘ Fin.succ))) al (by omega) (by omega) b (y := fun i => ⟨z i.succ, subset_adjoin _ _ ⟨i, rfl⟩⟩) (fun _ => rfl) tb
    (fg_def.2 ⟨_, (finite_range z).insert θ, top⟩) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (transcendental_adjoin_iff.2 ?_) p0 pd hp
  rw [range_comp]
  exact tb.1.transcendental_adjoin fun ⟨i, h⟩ => Fin.succ_ne_zero i h
end transcendence_main_conjectures.dvr_valuation_independence.W
