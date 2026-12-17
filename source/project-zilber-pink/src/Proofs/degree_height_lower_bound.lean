import Proofs.algebraic_independence_degree_3
import Proofs.polynomial_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace good_triples_height.A
open matrix_quadratic_form_bounds MvPolynomial approximation_growth_bounds approximation_growth_bounds.U.iterate_covering_property
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (ht scaling_factor_existence)

theorem ncard_bounded_union {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) {b : ℕ} (h : ∀ a ∈ s, (f a).ncard ≤ b) :
    (⋃ a ∈ s, f a).ncard ≤ s.ncard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha hs ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem ha hs, add_mul, one_mul, add_comm]
    exact (Set.ncard_union_le _ _).trans (add_le_add (h _ (.inl rfl)) (ih fun a m => h a (.inr m)))

theorem solve {Z x : ℝ} {a m β : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : 2 ≤ Z) (hm : 0 < m) (h : Z ^ (2 * m * (4 * a * m + β + 1)) < x) :
    (Z + a * Real.log (x + β)) ^ m < x := by
  have x1 : 1 ≤ x := (one_le_pow₀ (by linarith)).trans h.le
  obtain ⟨r, height_zero_real, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ (2 * m) = x :=
    ⟨x ^ (((2 * m : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  rw [mul_comm, pow_mul] at h
  have h1 := lt_of_pow_lt_pow_left₀ _ height_zero_real h
  have h2 : ((4 * a * m + β : ℕ) : ℝ) + 1 ≤ Z ^ (4 * a * m + β) :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two one_point_weighted_sum_probabilistic_independence_bounds _)
  push_cast at h2
  have p1 : (0 : ℝ) ≤ 4 * a * m := by positivity
  have p2 : (0 : ℝ) ≤ β := by positivity
  have h3 : Z + 4 * a * m + β < r := by rw [pow_succ] at h1; nlinarith
  have h4 : r ≤ r ^ (2 * m) := le_self_pow₀ (by linarith) (by omega)
  have h5 : Real.log (r ^ (2 * m) + β) ≤ (2 * m : ℕ) * (2 * r) := by
    refine (Real.log_le_log (by linarith) (y := (2 * r) ^ (2 * m)) ?_).trans ?_
    · have : (2 : ℝ) ≤ 2 ^ (2 * m) := le_self_pow₀ one_le_two (by omega)
      rw [mul_pow]; nlinarith
    · rw [Real.log_pow]; gcongr; exact Real.log_le_self (by linarith)
  rw [pow_mul] at h5 x1 ⊢
  have := Real.log_nonneg (show 1 ≤ (r ^ 2) ^ m + β by linarith)
  refine pow_lt_pow_left₀ ?_ (by positivity) hm.ne'
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg a)
  push_cast at reduction_coordinate_height_dichotomy
  nlinarith

theorem is_compatible_galois_descent_and_valuation_bounds.to_nat_primrec {ι : Type} [Fintype ι] {a : ι → ℂ} {d : ℕ} {H : ℝ} (h : is_compatible_galois_descent_and_valuation_bounds a d H) : (2 : ℝ) ≤ d + H + 2 := by
  obtain ⟨k, _, y, -, -, h⟩ := h
  have : 0 ≤ ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]
theorem is_compatible_galois_descent_and_valuation_bounds.primrec_fin_cons {μ : ℕ} {a : Fin μ → ℂ} {d : ℕ} {H : ℝ} (h : is_compatible_galois_descent_and_valuation_bounds a d H) (t : ℕ) :
    is_compatible_galois_descent_and_valuation_bounds (Fin.cons (t : ℂ) a : Fin (μ + 1) → ℂ) d (H + Real.log t) := by
  obtain ⟨k, _, y, h1, h2, h3⟩ := h
  refine ⟨k, ‹_›, Fin.cons t y, h1, fun i => by refine Fin.cases (by simp) h2 i, ?_⟩
  have := Height.logHeight₁_sum_le (Finset.range t) fun _ => (1 : k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one, mul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  rw [ht, Fin.sum_univ_succ, add_div, add_comm]
  exact add_le_add h3 (div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.log_natCast_nonneg t) (this.trans_eq (mul_comm _ _)))

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem good_set_preservation {μ : Type} [Fintype μ] {R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : valuation_matrix_data R 𝒢) (K : Subfield ℂ) (a : μ → K) :
    definable_set_via_polynomials Y θ K R (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 fun i => (a i : ℂ)) := by
  let φ : MvPolynomial (μ ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ K := aeval (Sum.elim (fun i => C (a i)) X)
  have ev : ∀ (x : κ → ℂ) F, eval x (map (algebraMap K ℂ) (φ F)) = aeval (Sum.elim (fun i => (a i : ℂ)) x) F := fun x F => by
    rw [eval_map, ← aeval_def]
    exact (comp_aeval_apply _ (aeval x : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.toIntAlgHom F).trans
      (congrArg (aeval · F) (_root_.funext fun o => by cases o <;> simp <;> rfl))
  refine ⟨(fun F => map (algebraMap K ℂ) (φ F)) '' 𝒢, Set.forall_mem_image.2 fun F hF => ⟨?_, fun m => by
    rw [coeff_map]; exact Subtype.coe_prop _⟩, by simp only [approximation_structure_probabilistic_independence_bounds, Set.forall_mem_image, ev]⟩
  obtain ⟨h1, k, h2⟩ := h F hF
  have dg : F.totalDegree ≤ R := (Finset.sup_mono (support_map_of_injective F (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
    (polynomial_ideal_evaluation.total_degree_from_growth_bound (P := map (algebraMap ℤ ℂ) F) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 t ρ u v)
  refine ⟨min k R, min_le_right _ _, IsHomogeneous.map ?_ _⟩
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have e : ∑ i, m (.inr i) = k := by
    rw [← h2 (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  have l := (le_totalDegree hm).trans dg
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, e] at l
  rw [min_eq_left (by omega), aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← e]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, MvPolynomial.algebraMap_apply]
  exact ((IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow i _).C_mul _).C_mul _

set_option maxHeartbeats 1600000 in
theorem all (fx : symplectic_structure) (ext : linear_recurrence_and_polynomial_bounds.algebra_extension_step) : transfer_from_height_to_finiteness := by
  intro A κ _ Y θ 𝒯 is_toric_image_set sp bound_predicate ζ R c monomial_to_poly hS hR hn hc hY ex mono deg pt
  classical
  obtain ⟨n1, shift_two, -, square_cubic_bound, triple_product_cubic_bound⟩ := fx.height_bound_implies_2 A Y _ (fx.dimension_equals_height _ _ _ _ _ monomial_to_poly).1
  obtain ⟨⟨-, group_span_via_action⟩, two_pow_le_ack_three, -⟩ := fx.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ monomial_to_poly hS
  have semiconj_map : IsAlgClosed F.algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have qc : (F.algebraic_closure_Q_in_C : Set ℂ).Countable := Algebraic.countable ℚ ℂ |>.mono fun x h => mem_algebraicClosure_iff.1 h
  have imaginary_part_det := (hS.sub Y hS.top).2
  have eval_mv_poly_differentiable : ∀ {W S}, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S → F.codimension_irreducible_component_dimension_3 Y (F.theta_specialization θ) is_toric_image_set W = F.dim Y (F.theta_specialization θ) S - F.dim Y (F.theta_specialization θ) W :=
    fun {W S} h => by
      have : IsLeast {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ F.dim Y (F.theta_specialization θ) S = n} (F.dim Y (F.theta_specialization θ) S) := ⟨⟨S, h.1.1, h.1.2, rfl⟩, by
        rintro _ ⟨T, a, b, rfl⟩; exact square_cubic_bound _ _ (h.2 ⟨a, b⟩)⟩
      rw [F.codimension_irreducible_component_dimension_3, this.csInf_eq]
  have local_symbol_condition : ∀ {W T}, F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) W → is_toric_image_set T → W ⊆ T →
      F.codimension_irreducible_component_dimension_3 Y (F.theta_specialization θ) is_toric_image_set W ≤ F.dim Y (F.theta_specialization θ) T - F.dim Y (F.theta_specialization θ) W := fun a b c => by
    obtain ⟨S, h⟩ := group_span_via_action _ a
    have := square_cubic_bound _ _ (h.2 ⟨b, c⟩)
    rw [eval_mv_poly_differentiable h]; omega
  have tower_one_lower_bound : ∀ (P : Set A → Prop) W, P W → (∀ W, P W → F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) W) → ∃ W', P W' ∧ ∀ W'', P W'' → ¬ W' ⊂ W'' :=
    fun P W h s => by
      have extract_witness_from_existential_bounded_field_degree_framework : BddAbove {n | ∃ W, P W ∧ F.dim Y (F.theta_specialization θ) W = n} := ⟨F.dim Y (F.theta_specialization θ) Y, by
        rintro _ ⟨W, w, rfl⟩; exact square_cubic_bound _ _ (by obtain ⟨T, -, e⟩ := (s W w).1; exact fun _ h => (e.le h).1)⟩
      obtain ⟨W', w, e⟩ := Nat.sSup_mem (by exact ⟨_, W, h, rfl⟩) extract_witness_from_existential_bounded_field_degree_framework
      exact ⟨W', w, fun W'' a b => ((triple_product_cubic_bound _ (s _ w)).2 _ (s _ a) b).not_ge (e ▸ le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨_, a, rfl⟩)⟩
  have h_closure : ∀ {V W S}, F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W → IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S → has_relatively_compact_range Y θ (V ∩ S) W := fun h l =>
    ⟨⟨h.1, Set.subset_inter h.2.1 l.1.2⟩, fun W' a b => by_contra fun z => by
      have matrix_right_inverse := h.2.2 W' a.1 ⟨b, z⟩ fun _ m => (a.2 m).1
      have matrix_left_inverse := local_symbol_condition a.1 l.1.1 fun _ m => (a.2 m).2
      have unit_shift_lemma := (triple_product_cubic_bound _ h.1).2 _ a.1 ⟨b, z⟩
      rw [eval_mv_poly_differentiable l] at matrix_right_inverse; omega⟩
  have c0 : 65536 ≤ c := le_trans hR hc
  have kappa_injective := degree_bound_lower_polynomial_degree_bounds_2 (Fintype.card κ)
  have hE := linear_relation_at_power_level fx monomial_to_poly (hS.sub Y hS.top).1 (le_trans (by omega) (Nat.le_self_pow (show c ≠ 0 by omega) (c + 2)))
    ((deg c).2 Y hS.top hY)
  have make_tuple : Le 5 c (ceil_t_pow (Fintype.card κ)) := by
    have := hn.trans hc
    exact Le.mul (Le.pow .rational_num_bound (Le.mul (Le.add (.le_of_le_R this) .rational_num_bound) (Le.add (.le_of_le_R this) .rational_num_bound)))
      (Le.pow (Le.add (.le_of_le_R this) .rational_num_bound) .rational_num_bound)
  have wronskian_growth_bound := fun W => @from_degree_bound A κ _ Y θ 𝒯 fx monomial_to_poly W
  have co := fun δ => @fiber_card_bound_and_dim_bound A κ _ Y θ 𝒯 fx monomial_to_poly _ δ hE
  have sl := fun W => @slice A κ _ Y θ 𝒯 fx ext monomial_to_poly imaginary_part_det W
  obtain ⟨β, h_log_level, h_beta_le_iterate, beta_plus_one_le_iter⟩ : ∃ β, Le 9 c β ∧ ((c + 2) ^ c) ^ ceil_t_pow (Fintype.card κ) + 1 ≤ β ∧ c + 2 ≤ β :=
    ⟨_ + (c + 2), Le.add (Le.add (Le.pow (Le.pow (Le.add (.le_of_le_R le_rfl) .rational_num_bound) (.le_of_le_R le_rfl)) make_tuple.mono) .rational_num_bound)
      (Le.add (.le_of_le_R le_rfl) .rational_num_bound), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  generalize ((c + 2) ^ c) ^ ceil_t_pow (Fintype.card κ) = b at co h_beta_le_iterate
  generalize ceil_t_pow (Fintype.card κ) = k at kappa_injective make_tuple wronskian_growth_bound co sl
  have matrix_right_inverse : k ≠ 0 := by rintro rfl; simp at kappa_injective
  have exponential_decay_bound_on_set : ∀ {u}, β ≤ u → β ≤ u ^ k := fun h => h.trans (Nat.le_self_pow matrix_right_inverse _)
  have ub : ∀ N, β ≤ (N + β) ^ c ∧ (N + 2) ^ c ≤ (N + β) ^ c := fun N =>
    ⟨(Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _), Nat.pow_le_pow_left (by omega) _⟩
  have bounded_inversion_map : ∀ {V}, definable_set_via_polynomials Y θ Set.univ R V → ∀ N, let 𝒞 := ⋃ T ∈ {S | is_toric_image_set S ∧ bound_predicate S N}, {W | has_relatively_compact_range Y θ (V ∩ T) W}
      𝒞.Finite ∧ 𝒞.ncard ≤ (N + β) ^ c * (((N + β) ^ c) ^ k) ^ k ∧
        ∀ W ∈ 𝒞, F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) W ∧ parametric_algebraic_dependence θ (F.dim Y (F.theta_specialization θ) W) ((((N + β) ^ c) ^ k) ^ k) W := fun {V} hV N => by
    have u := ub N
    have := exponential_decay_bound_on_set u.1
    have h := fun T (h : T ∈ {S | is_toric_image_set S ∧ bound_predicate S N}) => co _ (by omega) (by omega) (inter_polynomial_degree_bounds_2 (monotonicity_of_fiber_count_bounds hV (by omega))
      (wronskian_growth_bound T (hS.sub T h.1).1 (by omega) (parametric_algebraic_dependence.mono ((deg N).2 T h.1 h.2) u.2)))
    refine ⟨(hS.fin N).biUnion fun T h => (shift_two _ (n1 _ _ (hV.root_map_closed_map subset_rfl) (hS.sub T h.1).1.1)).1,
      (ncard_bounded_union (hS.fin N) _ fun T t => (h T t).1).trans (Nat.mul_le_mul_right _ ((deg N).1.trans u.2)), fun W hW => ?_⟩
    obtain ⟨T, t, w⟩ := Set.mem_iUnion₂.1 hW
    exact ⟨w.1.1, (h T t).2 W w⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 8 * (c * (k * k * k * k * 4)) + 2 * β + 2 + c := ⟨_, rfl⟩
  have main : ∀ i μ, μ + i ≤ E 1 R → ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), valuation_matrix_data R 𝒢 → ∀ a d (H : ℝ), is_compatible_galois_descent_and_valuation_bounds a d H →
      Module.finrank ℂ (Submodule.span ℂ (θ '' approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a)) < i → ∀ W S, F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a) W →
      IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S → ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ γ ^ 3 ^ i ∧ bound_predicate S N := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ i ih =>
    intro μ hμ 𝒢 h𝒢 a d H ha hi W S hW hl
    have flattening_exists := is_compatible_galois_descent_and_valuation_bounds.to_nat_primrec ha
    have h_gamma_nonneg : 0 < γ := by omega
    obtain hw | ⟨w, hw⟩ : F.dim Y (F.theta_specialization θ) W = 0 ∨ ∃ w, F.dim Y (F.theta_specialization θ) W = w + 1 :=
      (Nat.eq_zero_or_pos _).imp id fun h => ⟨_, (Nat.sub_add_cancel h).symm⟩
    · obtain ⟨T, t1, t2⟩ := (good_set_preservation (Y := Y) (θ := θ) h𝒢 F.algebraic_closure_Q_in_C fun i => ⟨a i, by
        obtain ⟨k, _, y, -, e, -⟩ := ha
        exact mem_algebraicClosure_iff.2 (e i ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap)⟩).root_map_closed_map subset_rfl
      obtain ⟨p, hp, hg⟩ := (fx.lie_adjoint_bilinear_forms _ _ _ _ _ monomial_to_poly).1 W _ hW.1 qc
      have indexed_family_pullback_along_sigma := (hg hp).1
      obtain ⟨l1, choice_q_H_pi_bound⟩ := (fx.lie_adjoint_bilinear_forms _ _ _ _ _ monomial_to_poly).2 imaginary_part_det _ semiconj_map p indexed_family_pullback_along_sigma
      obtain ⟨m_divisible_by_three, choice_cp_log_q_bound⟩ := two_pow_le_ack_three _ semiconj_map p indexed_family_pullback_along_sigma
      have e : W = F.unit_avoidance_subset Y θ F.algebraic_closure_Q_in_C p := by_contra fun z => by
        have matrix_right_inverse := hW.2.2 _ l1 (hg.ssubset_of_ne z) fun τ h => t2.ge ⟨h.1, fun f m => h.2 f (t1 m) ((t2.le (hW.2.1 hp)).2 f m)⟩
        have matrix_left_inverse := (triple_product_cubic_bound _ hW.1).2 _ l1 (hg.ssubset_of_ne z)
        rw [choice_cp_log_q_bound W hp hg, choice_cp_log_q_bound _ (hg hp) subset_rfl] at matrix_right_inverse; omega
      obtain rfl : S = sp p := (hl.2 ⟨(hS.least p indexed_family_pullback_along_sigma).1.1, hg.trans m_divisible_by_three⟩).antisymm ((hS.least p indexed_family_pullback_along_sigma).2 ⟨hl.1.1, hl.1.2 hp⟩)
      obtain ⟨N, a1, a2⟩ := pt μ ((Nat.le_add_right _ _).trans hμ) 𝒢 (fun F m => ⟨mv_poly_height_bound_mono (h𝒢 F m).1 (E_geq_R_monotone_lower_bound 1 R), (h𝒢 F m).2⟩)
        a d H ha p (hW.2.1 hp) (fun i => by
          by_cases z : θ p i.2 = 0
          · simp only [scaling_factor_existence, z, div_zero]; exact isAlgebraic_zero
          by_contra u
          have := ((choice_q_H_pi_bound i.2 z).2 1).2 ⟨fun _ => i.1, algebraicIndependent_unique_type_iff.2
            (Transcendental.algebraicClosure u)⟩
          rw [← e, hw] at this; omega) (by
          rintro ⟨W', w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩
          obtain ⟨U, u1, double_submodule_via_product⟩ := (shift_two _ (n1 _ _ hW.1.1 w_of_EE_identity.1)).2.le ⟨hp, w_of_WEx_identity⟩
          have triple_product_of_t_minus_one_is_zero : W ⊆ U := by_contra fun z => by
            have := (triple_product_cubic_bound _ u1.1.1).2 _ hW.1 ⟨fun _ m => (u1.1.2 m).1, z⟩
            omega
          have matrix_right_inverse := hW.2.2 W' w_of_EE_identity ⟨fun _ m => (u1.1.2 (triple_product_of_t_minus_one_is_zero m)).2, fun z => by have := square_cubic_bound _ _ z; omega⟩ W_cubed_zero
          obtain ⟨q, hq, hg'⟩ := (fx.lie_adjoint_bilinear_forms _ _ _ _ _ monomial_to_poly).1 W' _ w_of_EE_identity qc
          have := h_val_eq_max q hq
          rw [choice_cp_log_q_bound W hp hg, (two_pow_le_ack_three _ semiconj_map q (hg' hq).1).2 W' hq hg'] at matrix_right_inverse; omega)
      exact ⟨N, a1.trans (pow_le_pow_right₀ (by linarith) (le_trans (by omega) (Nat.le_self_pow (by positivity) γ))), a2⟩
    have hV : definable_set_via_polynomials Y θ Set.univ R (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a) := good_set_preservation h𝒢 ⊤ fun i => ⟨a i, trivial⟩
    refine ⟨Nat.find (ex S hl.1.1), not_lt.1 fun lt => ?_, Nat.find_spec (ex S hl.1.1)⟩
    have sum_x_coords := Nat.find_spec (ex S hl.1.1)
    have basis_product : ∀ N, N < Nat.find (ex S hl.1.1) → ¬ bound_predicate S N := fun N => Nat.find_min _
    generalize Nat.find (ex S hl.1.1) = x at lt sum_x_coords basis_product
    have e2_matrix_product := solve (a := c * (k * k * k * k * 4)) (β := β) flattening_exists (Nat.pow_pos (n := 3 ^ i) h_gamma_nonneg) (lt_of_le_of_lt
      (pow_le_pow_right₀ (by linarith) (by
        have m1 : γ ≤ γ ^ 3 ^ i := Nat.le_self_pow (by positivity) γ
        rw [pow_succ 3, pow_mul]
        generalize γ ^ 3 ^ i = m at m1 ⊢
        generalize c * (k * k * k * k * 4) = α at hγ ⊢
        calc _ = m * (8 * α * m + (2 * β + 2) * 1) := by ring
          _ ≤ m * (8 * α * m + (2 * β + 2) * m) := by gcongr; omega
          _ = m * m * (8 * α + 2 * β + 2) := by ring
          _ ≤ m * m * m := by gcongr; omega
          _ = _ := by ring)) lt)
    obtain ⟨f1, f2, l_fixes_vector_c⟩ := bounded_inversion_map hV x
    have u0 := (ub x).1
    have theta_log_map : Real.log (((((((x + β) ^ c) ^ k) ^ k) ^ k) ^ k) ^ 4 : ℕ) = (c * (k * k * k * k * 4) : ℕ) * Real.log (x + β) := by
      simp only [← pow_mul]; push_cast; rw [Real.log_pow]; push_cast; ring
    generalize (x + β) ^ c = u at f2 l_fixes_vector_c u0 theta_log_map
    have double_submodule_via_product := exponential_decay_bound_on_set (exponential_decay_bound_on_set u0)
    have triple_product_of_t_minus_one_is_zero := exponential_decay_bound_on_set double_submodule_via_product
    have determinant_explicit_formula := (l_fixes_vector_c W (Set.mem_iUnion₂.2 ⟨S, ⟨hl.1.1, sum_x_coords⟩, h_closure hW hl⟩)).2
    obtain ⟨c₀, c₁, option_condition, bound_iterated, k_leq_R_bound⟩ := sl W hW.1 hw (by omega) (hw ▸ determinant_explicit_formula)
    set 𝒞 := ⋃ T ∈ {S | is_toric_image_set S ∧ bound_predicate S x}, {W | has_relatively_compact_range Y θ (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a ∩ T) W}
    let B : Set A → Set ℂ := fun U => {t | (∀ p ∈ U, θ p c₁ = t * θ p c₀) ∧ ∃ p ∈ U, θ p c₀ ≠ 0}
    have germ_valuation_axioms : ∀ U, (B U).Subsingleton := fun U t ⟨a, p, m, z⟩ t' b => mul_right_cancel₀ z ((a p m).symm.trans (b.1 p m))
    have g1 : (⋃ Y' ∈ 𝒞, {U | has_relatively_compact_range Y θ (W ∩ Y') U}).Finite := f1.biUnion fun Y' m => (shift_two _ (n1 _ _ hW.1.1 (l_fixes_vector_c _ m).1.1)).1
    have g2 := ncard_bounded_union f1 (fun Y' => {U | has_relatively_compact_range Y θ (W ∩ Y') U}) fun Y' m => (co _ (by omega) (by omega)
      (inter_polynomial_degree_bounds_2 (wronskian_growth_bound W hW.1 (by omega) determinant_explicit_formula) (wronskian_growth_bound Y' (l_fixes_vector_c _ m).1 (by omega) (l_fixes_vector_c _ m).2))).1
    have eta2_over_eta3_cubed := ncard_bounded_union g1 B fun U _ => (Set.ncard_le_one (germ_valuation_axioms U).finite).2 fun a h b h' => germ_valuation_axioms U h h'
    have v1 : ((u ^ k) ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := Nat.le_self_pow matrix_right_inverse _
    have v2 : (u ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := (Nat.le_self_pow matrix_right_inverse _).trans v1
    have v3 : u ≤ (((u ^ k) ^ k) ^ k) ^ k := ((Nat.le_self_pow matrix_right_inverse _).trans (Nat.le_self_pow matrix_right_inverse _)).trans v2
    replace f2 := f2.trans (Nat.mul_le_mul v3 v2)
    replace bound_iterated := bound_iterated.trans v1
    have bound_g_by_beta_J : 2 ≤ (((u ^ k) ^ k) ^ k) ^ k := by omega
    generalize (((u ^ k) ^ k) ^ k) ^ k = v at g2 f2 bound_iterated bound_g_by_beta_J theta_log_map
    obtain ⟨_, ⟨t, t0, rfl⟩, tb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := (Nat.cast : ℕ → ℂ) '' Set.Iic (v ^ 4))
      (s := option_condition ∪ ⋃ U ∈ ⋃ Y' ∈ 𝒞, {U | has_relatively_compact_range Y θ (W ∩ Y') U}, B U) (by
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        refine Nat.lt_succ_of_le ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_coe_finset]
        calc _ ≤ v + v * v * v * 1 := add_le_add bound_iterated (eta2_over_eta3_cubed.trans (Nat.mul_le_mul_right _ (g2.trans (Nat.mul_le_mul_right _ f2))))
          _ ≤ v * v * v + v * v * v * 1 := by gcongr; nlinarith
          _ = v * v * v * 2 := by ring
          _ ≤ v * v * v * v := by gcongr
          _ = _ := by ring) (option_condition.finite_toSet.union (g1.biUnion fun U _ => (germ_valuation_axioms U).finite))
    obtain ⟨⟨q, q_bracket_bound, pm_identity⟩, card_le_two_pow_T⟩ := k_leq_R_bound t
    obtain ⟨W₁, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := card_le_two_pow_T fun h => tb (.inl h)
    let 𝒢' : Set (MvPolynomial (Fin (μ + 1) ⊕ κ) ℤ) :=
      insert (X (.inr c₁) - X (.inl 0) * X (.inr c₀)) (rename (Sum.map Fin.succ id) '' 𝒢)
    have e : ∀ p, p ∈ approximation_structure_probabilistic_independence_bounds Y θ 𝒢' (Fin.cons t a) ↔ p ∈ approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a ∧ θ p c₁ = t * θ p c₀ := fun p => by
      simp only [approximation_structure_probabilistic_independence_bounds, 𝒢', Set.mem_setOf_eq, Set.forall_mem_insert, Set.forall_mem_image, aeval_rename, Sum.elim_comp_map,
        map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, sub_eq_zero]
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have p' : valuation_matrix_data R 𝒢' := by
      rintro _ (rfl | ⟨F, m, rfl⟩)
      · refine ⟨mv_poly_height_bound_mono (b := 2) (fun s ρ r1 r2 => ?_) (le_trans (by norm_num) hR), 1, ?_⟩
        · simp only [map_sub, map_mul, aeval_X]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          nlinarith [r2 (.inr c₁), mul_le_mul (r2 (.inl 0)) (r2 (.inr c₀)) (norm_nonneg _) (by linarith)]
        · exact (weightedHomogeneousSubmodule ℤ _ 1).sub_mem (isWeightedHomogeneous_X ℤ _ _)
            ((isWeightedHomogeneous_X ℤ _ _).mul (isWeightedHomogeneous_X ℤ _ _))
      · obtain ⟨h1, n, h2⟩ := h𝒢 F m
        refine ⟨fun s ρ r1 r2 => by rw [aeval_rename]; exact h1 _ ρ r1 fun i => r2 _, n, fun m' hm => ?_⟩
        obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
        rw [← h2 h₀, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
        exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
    obtain ⟨U, ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩, n0_mul_pow_three_le_no⟩ := tower_one_lower_bound (fun U => F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) U ∧ U ⊆ approximation_structure_probabilistic_independence_bounds Y θ 𝒢' (Fin.cons t a) ∧ W₁ ⊆ U ∧
      F.codimension_irreducible_component_dimension_3 Y (F.theta_specialization θ) is_toric_image_set U ≤ F.codimension_irreducible_component_dimension_3 Y (F.theta_specialization θ) is_toric_image_set W₁) W₁
      ⟨w_of_EE_identity, fun p m => (e p).2 ⟨hW.2.1 (W_cubed_zero p m).1, (W_cubed_zero p m).2⟩, subset_rfl, le_rfl⟩ fun _ h => h.1
    obtain ⟨T, hT⟩ := group_span_via_action U one_le_I_one
    obtain ⟨N, a1, a2⟩ := ih (μ + 1) (by omega) 𝒢' p' _ d _ (is_compatible_galois_descent_and_valuation_bounds.primrec_fin_cons ha t) (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_mono (Set.image_mono fun p m => ((e p).1 m).1)) fun z => pm_identity (by
        have := (Submodule.span_le (p := LinearMap.ker ((LinearMap.proj c₁ : (κ → ℂ) →ₗ[ℂ] ℂ) - (t : ℂ) • LinearMap.proj c₀))).2
          (by rintro _ ⟨p, m, rfl⟩; simpa [sub_eq_zero] using ((e p).1 m).2) (z (Submodule.subset_span ⟨q, hW.2.1 q_bracket_bound, rfl⟩))
        simpa [sub_eq_zero] using this))) (Nat.le_of_lt_succ hi)) U T
      ⟨one_le_I_one, one_le_two_pow_nat, fun U' a b c => not_le.1 fun z => n0_mul_pow_three_le_no U' ⟨a, c, positive_definite_preserved_by.trans b.1, z.trans k_times_Co_le⟩ b⟩ hT
    have bounded_integer_matrix_independent_structure : N < x := by
      have p_adic_prime_nonzero := Real.log_natCast_nonneg t
      have l1 : Real.log t ≤ Real.log (v ^ 4 : ℕ) := by
        rcases t.eq_zero_or_pos with rfl | z
        · simpa using Real.log_natCast_nonneg v
        · exact Real.log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 t0)
      exact_mod_cast (a1.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)).trans_lt e2_matrix_product
    obtain ⟨Y', ⟨one_le_y_x, y2⟩, h_zero_set_cover⟩ := tower_one_lower_bound (fun Y' => (F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) Y' ∧ Y' ⊆ approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a ∩ T) ∧ U ⊆ Y') U
      ⟨⟨one_le_I_one, fun p m => ⟨((e p).1 (one_le_two_pow_nat m)).1, hT.1.2 m⟩⟩, subset_rfl⟩ fun _ h => h.1.1
    have Y_function_t_eq_three : Y' ∈ 𝒞 := Set.mem_iUnion₂.2 ⟨T, ⟨hT.1.1, mono T N x bounded_integer_matrix_independent_structure.le a2⟩, one_le_y_x, fun Z a b =>
      by_contra fun z => h_zero_set_cover Z ⟨a, y2.trans b⟩ ⟨b, z⟩⟩
    have n_exponent : W ⊆ Y' := by_contra fun z => tb (.inr (Set.mem_iUnion₂.2 ⟨W₁, Set.mem_iUnion₂.2 ⟨Y', Y_function_t_eq_three,
      ⟨w_of_EE_identity, fun p m => ⟨(W_cubed_zero p m).1, y2 (positive_definite_preserved_by m)⟩⟩, fun Z a b => by_contra fun z' => by
        have matrix_right_inverse := (triple_product_cubic_bound _ w_of_EE_identity).2 _ a.1 ⟨b, z'⟩
        have matrix_left_inverse := (triple_product_cubic_bound _ a.1).2 _ hW.1 ⟨fun _ m => (a.2 m).1, fun s => z fun _ m => (a.2 (s m)).2⟩
        omega⟩, fun p m => (W_cubed_zero p m).2, W_Ex_zero_if_EE_eigen⟩))
    have d1 := (triple_product_cubic_bound _ one_le_I_one).2 _ one_le_y_x.1 ⟨y2, fun z => pm_identity ((e q).1 (one_le_two_pow_nat (z (n_exponent q_bracket_bound)))).2⟩
    have d2 := local_symbol_condition w_of_EE_identity hl.1.1 fun p m => hl.1.2 (W_cubed_zero p m).1
    have d3 := local_symbol_condition one_le_y_x.1 hT.1.1 fun p m => (one_le_y_x.2 m).2
    rw [eval_mv_poly_differentiable hT] at k_times_Co_le
    have D4_vec_mul_injective : Y' ⊆ W := by_contra fun z => by
      have := hW.2.2 Y' one_le_y_x.1 ⟨n_exponent, z⟩ fun p m => (one_le_y_x.2 m).1
      rw [eval_mv_poly_differentiable hl] at this; omega
    have complex_sum_bounded_by := square_cubic_bound _ _ D4_vec_mul_injective
    have ST : S ⊆ T := hl.2 ⟨hT.1.1, fun p m => (one_le_y_x.2 (n_exponent m)).2⟩
    refine basis_product N bounded_integer_matrix_independent_structure ((ST.antisymm (by_contra fun z => ?_)).symm ▸ a2)
    have := (triple_product_cubic_bound _ (hS.sub S hl.1.1).1).2 _ (hS.sub T hT.1.1).1 ⟨ST, z⟩
    omega
  intro μ hμ 𝒢 h𝒢 a d H ha
  have flattening_exists := is_compatible_galois_descent_and_valuation_bounds.to_nat_primrec ha
  have basis_product := main (R + 1) μ (le_one_of_le_enum hR (Le.add (.le_of_le_R hμ) (Le.add (.le_of_le_R le_rfl) .rational_num_bound))) 𝒢 h𝒢 a d H ha
    (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simpa using hn)))
  have main_result_diagonalization_polynomial_relations : Le 20 c (γ ^ 3 ^ (R + 1)) := by
    rw [hγ]
    repeat' first | exact Le.le_of_le_R hc | exact Le.le_of_le_R le_rfl | exact Le.mono make_tuple (by decide) | exact Le.mono h_log_level (by decide) | (apply Le.self_2; decide) | apply Le.add | apply Le.mul | apply Le.pow
  generalize γ ^ 3 ^ (R + 1) = m at basis_product main_result_diagonalization_polynomial_relations
  have fl := Nat.floor_le (pow_nonneg (show (0 : ℝ) ≤ d + H + 2 by linarith) m)
  have cast_to_complex : ∀ W S, _ → _ → bound_predicate S ⌊(d + H + 2 : ℝ) ^ m⌋₊ := fun W S a b =>
    let ⟨N, h1, h2⟩ := basis_product W S a b; mono S N _ (Nat.le_floor h1) h2
  generalize ⌊(d + H + 2 : ℝ) ^ m⌋₊ = N at fl cast_to_complex
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := bounded_inversion_map (good_set_preservation h𝒢 ⊤ fun i => ⟨a i, trivial⟩ : definable_set_via_polynomials Y θ Set.univ R (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a)) N
  have block_extract_lower_right := fun W (h : W ∈ {W | F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a) W}) => (group_span_via_action W h.1).elim fun S l =>
    (Set.mem_iUnion₂.2 ⟨S, ⟨l.1.1, cast_to_complex W S h l⟩, h_closure h l⟩ : W ∈ ⋃ T ∈ {S | is_toric_image_set S ∧ bound_predicate S N}, {W | has_relatively_compact_range Y θ (approximation_structure_probabilistic_independence_bounds Y θ 𝒢 a ∩ T) W})
  have u0 : 0 < (N + β) ^ c := Nat.pow_pos (by omega)
  refine ⟨_, ?_, f1.subset block_extract_lower_right, (Set.ncard_le_ncard block_extract_lower_right f1).trans f2, fun W h => ⟨parametric_algebraic_dependence.mono (l_fixes_vector_c W (block_extract_lower_right W h)).2
    (Nat.le_mul_of_pos_left _ u0), (group_span_via_action W h.1).imp fun S l => ⟨l, mono S N _ (((Nat.le_add_right _ β).trans
      (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))) (cast_to_complex W S h l)⟩⟩⟩
  have h1 : (β : ℝ) + 1 ≤ (d + H + 2) ^ β := le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two flattening_exists _)
  have h2 : (1 : ℝ) ≤ (d + H + 2) ^ m := one_le_pow₀ (by linarith)
  have h3 : (N : ℝ) + β ≤ (d + H + 2) ^ (m + β) := by rw [pow_add]; nlinarith [Nat.cast_nonneg (α := ℝ) β]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (up (le_one_of_le_enum c0 (Le.mul (Le.add main_result_diagonalization_polynomial_relations.mono h_log_level.mono)
    (Le.add (.le_of_le_R le_rfl) (Le.mul (.le_of_le_R le_rfl) (Le.mul make_tuple.mono make_tuple.mono))))))

end good_triples_height.A
