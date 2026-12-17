import Proofs.parametrization_bound_framework
import Proofs.algebraic_dependence_transfer_5
import Proofs.poly_height_bounds_2
import Proofs.transcendence_basis_cardinality
import Proofs.ball_containment_valuation
set_option autoImplicit false

namespace parametrization_bound_main_framework.height_discriminant_bounds_3
open MvPolynomial hilbert_function_degree_bounds hilbert_function_degree_bounds.B hilbert_function_degree_bounds.B.Z bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction NumberField
open Fintype (card)
open Module (finrank)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
variable {L τ κ Λ E : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] {g : ℕ}
theorem chi_extended {w : κ → L} {S : τ → κ} (F : smooth_nonvanishing_theta_structure g (w ∘ S) w) (c : card Λ ≤ g) {P} (b : bounded_height_number_field_conditions g P) :
    ∃ W : MvPolynomial (Option (τ ⊕ Λ)) ℤ, bounded_height_number_field_conditions (T 16 g) W ∧
      (∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (u : Λ → Ω), aeval (Sum.elim (φ ∘ w) u) (pointwise_subset_of_family_eq S P W) = 0) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (a : Ω) (t : τ → Ω) (lam : Λ → ℚ), AlgebraicIndependent ℤ t →
        aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) W = 0 → (a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0) := by
  obtain ⟨K, _, _, -, φ, i⟩ := orbit_set_is_closed (MvPolynomial Λ L)
  have I := height_discriminant_bounds_3.gen (alg_indep_iff_rank_eq_card.1 F.1) i
  have n := F.2.1
  have a : ∀ l, bounded_dependence_with_constant g (φ.comp C ∘ w ∘ S) (φ (C (w l))) := fun l => (F.2.2 l).imp fun H h => ⟨h.1, h.2.1, by
    have := eval_analytic_at (φ.comp C) (fun o : Option τ => o.elim (w l) (w ∘ S)) H
    rw [h.2.2, map_zero, option_elim_composition] at this
    exact this.symm⟩
  obtain ⟨H, o, s, e⟩ := B.adjoin_algebraic_of_algebraically_independent K _ _ (3 * g + 2) _ (Sum.elim (φ ∘ C ∘ w) (φ ∘ X)) _ ⟨alg_indep_iff_rank_eq_card.2 I, by simp only [Fintype.card_sum]; omega, by
    rintro (l | l)
    · refine precompose_injective (f := Option.map .inl) (g := g) (Option.map_injective Sum.inl_injective) ?_ (by omega)
      exact (a l).imp fun H h => ⟨h.1, h.2.1, (congrArg (aeval · H) (_root_.funext (by rintro (_ | _) <;> rfl))).trans h.2.2⟩
    · exact ⟨X none - X (some (.inr l)), sub_ne_zero.2 (X_injective.ne (by simp)), monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_variable_algebraic_adjoin_dependence _) (height_of_variable_algebraic_adjoin_dependence _)), by simp⟩⟩
    ⟨P, 1, monotone_in_degree_log_derivative_valuation_pairs_2 b, box_power, by simp, by rw [map_one, one_mul]⟩
  obtain ⟨W, p, d, z⟩ := from_2 o e
  have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  have l : 3 * g + 2 ≤ T 2 g := T_inequality_via_sum_indices 2 0 (.add (.mul .le_of_le_default x) .le_of_le_default)
  replace s : bounded_height_number_field_conditions (T 11 g) H := monotone_in_degree_log_derivative_valuation_pairs_2 s (tower_le_monotone l)
  refine ⟨W, monotone_in_degree_log_derivative_valuation_pairs_2 (g := 3 * (T 11 g + 1) ^ Nat.card (Option (τ ⊕ Λ)) + T 11 g) ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans
    (Nat.le_add_left _ _), (kron_id o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩ (T_inequality_via_sum_indices 5 11 (.add (.mul .le_of_le_default (.pow
      (.add (.le_of_le_R le_rfl) .le_of_le_default) (.le_of_le_R (T_monotone_in_both_args (le_trans ?_ l))))) (.le_of_le_R le_rfl))), fun Ω _ ψ u => ?_, fun Ω _ _ b t lam j h => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum]; omega
  · have : aeval (Sum.elim (C ∘ w) (X : Λ → MvPolynomial Λ L)) (pointwise_subset_of_family_eq S P W) = 0 :=
      i ((hom φ _ (fun _ => rfl) fun _ => rfl).trans (((substitute_evaluate_commutes (φ ∘ C ∘ w) (φ ∘ X) S P W).trans z).trans (map_zero φ).symm))
    exact (hom (eval₂Hom ψ u) _ (by simp) (by simp)).symm.trans ((congrArg _ this).trans (map_zero _))
  refine (exists_root_extending_independent_tuple (y := φ.comp C ∘ w ∘ S) (w := φ ∘ C ∘ w) (lm := φ ∘ X) (fun l => let ⟨_, o, _, e⟩ := a l; root_of_bounded_poly_bounded e (lead (algebraic_independence_preserved_under_hom _ F.1) o))
    P lam j fun Q q => ?_).trans ?_
  · obtain ⟨R, rfl⟩ := adjugate_times_eval I p z q
    rw [map_mul, h, zero_mul]
  · rw [← hom (φ.comp C) (c := w) (d := fun l => lam l) (c' := φ ∘ C ∘ w) P (fun _ => rfl) fun _ => map_ratCast _ _, map_eq_zero]
omit [Fintype τ] in
theorem sum_elim_preserves_family {k : ℕ} (h : 4 ≤ k) : aux_bound_exp (g + 1) (T k g) ≤ T (k + 4) g := by
  have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  have a : 4 * (g + 3) ^ 3 ≤ T 4 g := T_inequality_via_sum_indices 4 0 (.mul .le_of_le_default (.pow (.add x .le_of_le_default) .le_of_le_default))
  have b : g + 1 ≤ T 1 g := T_inequality_via_sum_indices 1 0 (.add x .le_of_le_default)
  exact T_inequality_via_sum_indices 4 k (.pow (.add (.add (.le_of_le_R le_rfl) (.le_of_le_R (T_monotone_in_both_args b))) .le_of_le_default) (.le_of_le_R (T_monotone_in_both_args a)))
theorem rational_specialization_to_number_field (lam : Λ → ℚ) (c : card Λ ≤ g) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E), good_intermediate_field (T 31 g) mu ∧
    ∀ Q, bounded_height_number_field_conditions g Q → (aeval lam Q = 0 ↔ aeval mu Q = 0) := by
  classical
  have n := eigenvalue_lattice_bounds.main_result_3_2 Λ g
  have f := Set.finite_of_encard_le_coe n
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  have x : ∀ {j k}, Le j (T k g) g := .le_of_le_R (shifted_iterate_le_self _ g)
  replace n := n.trans (tower_le_monotone (T_inequality_via_sum_indices 1 0 (n := 1) (.add x (x.Le_antitone c))))
  have m := fun Q => f.mem_toFinset (a := Q)
  generalize f.toFinset = U at n m
  obtain ⟨μ, b, o, c'⟩ : ∃ μ, bounded_height_number_field_conditions (T 11 g) μ ∧ aeval lam μ ≠ 0 ∧ ∀ Q ∈ U.filter (aeval lam · ≠ 0), Q ∣ μ :=
    ⟨_, monotone_in_degree_log_derivative_valuation_pairs_2 ((trace_ball Λ _ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (U.filter (aeval lam · ≠ 0)) id fun Q h => (m Q).1 (Finset.mem_filter.1 h).1).2
      (T_inequality_via_sum_indices 1 10 (.mul (.le_of_le_R ((U.card_filter_le _).trans n)) x)),
      by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun Q h => (Finset.mem_filter.1 h).2, fun Q => Finset.dvd_prod_of_mem id⟩
  obtain ⟨E, _, _, A, y, d, h, v⟩ := small Empty (Option Λ) (Option (U.filter (aeval lam · = 0))) ℚ (g + 1) (T 13 g) (fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) μ - 1) fun Q => rename (.inr ∘ some) Q.1) Empty.elim
    (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
      rintro (_ | Q)
      · exact monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_mul (height_of_variable_algebraic_adjoin_dependence _) (rename_log_derivative_valuation_pairs b _)) box_power) (T_inequality_via_sum_indices 2 11 (.add (.add .le_of_le_default (.le_of_le_R le_rfl)) .le_of_le_default))
      · exact monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs ((m _).1 (Finset.mem_filter.1 Q.2).1) _) (shifted_iterate_le_self _ _))
    ⟨algebraMap ℚ _ ∘ fun o => o.elim (aeval lam μ)⁻¹ lam, fun i => by
      rw [← Sum.comp_elim, ← eval_analytic_at, map_eq_zero]
      obtain _ | Q := i
      · simp only [Option.elim_none, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
        exact (inv_mul_cancel₀ o :)
      · exact (aeval_rename _ _ _).trans (Finset.mem_filter.1 Q.2).2⟩
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have e : _ ≤ T 17 g := sum_elim_preserves_family (k := 13) (by omega)
  generalize aux_bound_exp (g + 1) (T 13 g) = r at d h e
  replace d : finrank ℚ E ≤ T 19 g := d.trans (T_inequality_via_sum_indices 2 17 (.pow (.le_of_le_R e) (.le_of_le_R (T_inequality_via_sum_indices 1 0 (.add x .le_of_le_default)))))
  obtain ⟨K, _, _, mu, j, hj, k, D, s⟩ := bounded_cover_monotone (y ∘ some) (B := T 22 g) fun l => (mul_height_exp_bound_algebraic_dependence_transfer_3 (r := (r ^ 3 : ℕ)) ((h (some l)).trans_eq (by simp))).trans
    (ninety_nine_le_E_succ 3 19 (.exp (.mul (.bounded_of_le (.le_of_le_R (T_inequality_via_sum_indices 2 17 (.pow (.le_of_le_R e) .le_of_le_default)))) (.bounded_of_le (.le_of_le_R d)))))
  have N : (T 22 g).factorial ≤ T 24 g := T_inequality_via_sum_indices 2 22 (.le_factorial (.le_of_le_R le_rfl))
  replace k : ∀ j, Le j (T 24 g) (finrank ℚ K) := fun _ => .le_of_le_R (T_monotone_in_both_args (k.trans d))
  have t : ∀ Q : MvPolynomial Λ ℤ, aeval (y ∘ some) Q = 0 ↔ aeval mu Q = 0 := fun Q => by rw [← hj, ← eval_analytic_at j mu, map_eq_zero]
  refine ⟨K, inferInstance, inferInstance, mu, ⟨T_inequality_via_sum_indices 0 24 (k 0), (Real.log_le_self (abs_nonneg _)).trans (D.trans (Nat.cast_le.2 ?_)), _,
    Nat.factorial_pos _, T_monotone_in_both_args N, fun l => ⟨(s l).1, fun v => (v.norm_embedding_eq _).ge.trans ((s l).2 _)⟩⟩, fun Q q => Iff.trans
      ⟨fun z => ?_, fun z => by_contra fun o => ?_⟩ (t Q)⟩
  · have := (k 3).le_factorial.mul (((Le.mul (j := 0) (.le_of_le_R N) (.le_of_le_R N)).pow (k 1)).pow (k 3))
    rw [sq]
    exact T_inequality_via_sum_indices 7 24 (this.mul this)
  · exact ((aeval_rename _ _ _).symm.trans (v (some ⟨Q, Finset.mem_filter.2 ⟨(m Q).2 q, z⟩⟩)) :)
  · obtain ⟨R, rfl⟩ := c' Q (Finset.mem_filter.2 ⟨(m Q).2 q, o⟩)
    have := v none
    simp only [Option.elim_none, map_sub, map_mul, aeval_rename, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one this) z
theorem fin [Field E] [NumberField E] {mu : Λ → E} (s : good_intermediate_field g mu) (c : card Λ ≤ g) {ρ} (b : bounded_height_number_field_conditions g ρ) {a}
    (o : aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a) ≠ 0) (j : E →+* L) {t : τ → L} (z : aeval (Sum.elim t (j ∘ mu)) ρ = 0) : has_small_degree_annihilator (T 9 g) t := by
  obtain ⟨d, -, N, theta_nonvanishing_bound, n, s⟩ := s
  choose m m0 membership_predicate_from_set_family ex_mem_degree_sum relation_compose using fun l => map_aeval_2 (B := N * N) (s l).1 fun φ => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((s l).2 (.mk φ)) N.cast_nonneg
  have x : ∀ {a j}, a ≤ g → Le j (T 0 g) a := fun h => .le_of_le_R (h.trans (shifted_iterate_le_self 0 g))
  let Y : Option (Option Λ) → MvPolynomial (τ ⊕ Option Λ) ℤ := fun o => o.elim (rename (Sum.map id some) ρ) fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) - 1) fun l => Polynomial.aeval (C (N : ℤ) * X (.inr (some l))) (m l)
  have k : ∀ (Ω : Type) [Field Ω] (t : τ → Ω) (u : Option Λ → Ω), (∀ i, aeval (Sum.elim t u) (Y i) = 0) ↔ aeval (Sum.elim t (u ∘ some)) ρ = 0 ∧
      u none * aeval (u ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) = 1 ∧ ∀ l, Polynomial.aeval (N * u (some l)) (m l) = 0 := fun Ω _ t u => by
    simp only [Option.forall, Y, Option.elim, aeval_rename, Sum.elim_comp_map, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
      ← Polynomial.aeval_algHom_apply, map_natCast]
    rfl
  obtain ⟨μ, p, q, r⟩ := B.rel τ _ _ (g + 1) (T 5 g) Y (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
    rintro (_ | _ | l)
    · exact monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs b _) (shifted_iterate_le_self _ _)
    · exact monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_mul (height_of_variable_algebraic_adjoin_dependence _) (rename_log_derivative_valuation_pairs (C.approximation_maps_construction.valuation_coeff_sum_alg_equiv b a) _)) box_power) (T_inequality_via_sum_indices 2 0 (.add (.add .le_of_le_default (x le_rfl)) .le_of_le_default))
    show bounded_height_number_field_conditions _ (Polynomial.aeval _ _)
    rw [Polynomial.aeval_eq_sum_range]
    refine monotone_in_degree_log_derivative_valuation_pairs_2 ((trace_ball _ _ ((N * N + 1) * finrank ℚ E + g * (N + 1)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i h => ?_).1 (T_inequality_via_sum_indices 5 0 (.add (.add (.mul (.add
      (.mul (x n) (x n)) .le_of_le_default) (x d)) (.mul (x le_rfl) (.add (x n) .le_of_le_default))) (Finset.card_range _ ▸ .add (x ((ex_mem_degree_sum l).trans d)) .le_of_le_default)))
    rw [smul_eq_C_mul]
    exact height_of_mul (base_parameter_b (relation_compose l i)) (monotone_in_degree_log_derivative_valuation_pairs_2 (C.approximation_maps_construction.valuation_pow_ball_containment_valuation_properties (height_of_mul (base_parameter_b (g := N) Nat.lt_two_pow_self.le) (height_of_variable_algebraic_adjoin_dependence _)) i)
      (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 h).trans ((ex_mem_degree_sum l).trans d))))) fun Ω _ _ t ⟨u, h⟩ i => by
    obtain ⟨h, h', e⟩ := (k Ω t u).1 h
    exact right_ne_zero_of_mul_eq_one h' (basis_enum (is_unit_of_is_unit_submodule (alg_indep_iff_rank_eq_card.1 i) fun l => height_discriminant_bounds_3.adjoin_algebraic_of_algebraically_independent theta_nonvanishing_bound ⟨_, m0 l, e l⟩) h a)
  refine ⟨μ, p, monotone_in_degree_log_derivative_valuation_pairs_2 q (sum_elim_preserves_family (by omega)), r L t
    ⟨fun o => o.elim (j (aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a)))⁻¹ (j ∘ mu), (k L _ _).2 ⟨z, ?_, fun l => ?_⟩⟩⟩
  · exact (congrArg _ (eval_analytic_at j mu _).symm).trans (inv_mul_cancel₀ ((map_ne_zero j).2 o))
  · have := Polynomial.aeval_algHom_apply j.toIntAlgHom (N * mu l) (m l)
    rwa [membership_predicate_from_set_family, map_zero, map_mul, map_natCast] at this

theorem resolution_transfer_to_subfield : subgroup_bound_via_pairing := by
  intro L τ κ Λ ι _ _ _ _ _ _ g w S lam F f c b h
  choose W coefficient_sum_norm z r using fun a => chi_extended f c (b a)
  obtain ⟨E, _, _, mu, s, p⟩ := rational_specialization_to_number_field lam (c.trans (shifted_iterate_le_self 16 g))
  obtain ⟨K, _, _, _, ψ, -⟩ := orbit_set_is_closed L
  have I := alg_indep_iff_rank_eq_card.1 (algebraic_independence_preserved_under_hom ψ f.1)
  have l : T 31 (T 16 g) ≤ T 48 g := tower_le_monotone le_rfl
  replace p : ∀ a i m, aeval (fun l => (lam l : K)) ((sumAlgEquiv ℤ τ Λ ((optionEquivLeft ℤ _ (W a)).coeff i)).coeff m) = 0 ↔ aeval mu _ = 0 :=
    fun a i m => (eval_analytic_at (Rat.castHom K) lam _ ▸ map_eq_zero _ :).trans (p _ (C.approximation_maps_construction.valuation_coeff_sum_alg_equiv (height_of_coeff_via_option_equiv (coefficient_sum_norm a) i) m))
  refine ⟨E, inferInstance, inferInstance, mu, ⟨T_monotone_in_both_args (s.1.trans l), s.2.1.trans (Nat.cast_le.2 (T_monotone_in_both_args l)), s.2.2.imp fun N n =>
    ⟨n.1, T_monotone_in_both_args (n.2.1.trans l), n.2.2⟩⟩, fun Ω _ j x e => ⟨fun a => nil_list (fun Ω _ φ j => ?_) j e, fun o => ?_⟩⟩
  all_goals have := charZero_of_injective_ringHom j.injective
  · obtain ⟨k, q⟩ := product_powers fun c e => (r (some a) K c _ lam I ((optionEquivLeft_aeval _ _ _).symm.trans ((Polynomial.eval_map _ _).symm.trans e))).2
      ((h _).2 (Option.some_ne_none a))
    refine monomial_poly_eval_zero (fun i => Iff.trans ?_ (q i)) ((Polynomial.eval_map _ _).trans ((optionEquivLeft_aeval _ _ _).trans ((substitute_evaluate_commutes _ _ _ _ _).symm.trans (z _ Ω φ _))))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨N, theta_nonvanishing_bound, -, n⟩ := s.2.2
    exact ⟨fun u => co fun m => (p _ i m).2 ((map_eq_zero j).1 ((eval_analytic_at j _ _).trans (basis_enum (is_unit_of_is_unit_submodule (alg_indep_iff_rank_eq_card.1 (algebraic_independence_preserved_under_hom φ f.1)) fun l =>
      (height_discriminant_bounds_3.adjoin_algebraic_of_algebraically_independent theta_nonvanishing_bound (n l).1.isAlgebraic).algHom j.toIntAlgHom) u m))), fun u => co fun m => (eval_analytic_at j _ _).symm.trans ((map_eq_zero j).2 ((p _ i m).1
        (basis_enum (is_unit_of_is_unit_submodule I fun l => rational_is_algebraic _) u m)))⟩
  · obtain ⟨m, q⟩ := not_forall.1 fun u => (h none).1 ((r none K 0 _ lam I ((optionEquivLeft_aeval _ _ _).symm.trans ((Polynomial.eval₂_at_zero _).trans
      (co fun m => (p none 0 m).2 (u m))))).1 rfl) rfl
    have v := nil_list (fun Ω _ φ j => z none Ω φ (j ∘ mu)) j e
    rw [substitute_evaluate_commutes, o, ← optionEquivLeft_aeval, Polynomial.eval₂_at_zero] at v
    exact monotone_upper_algebraic_adjoin_dependence (fin s (c.trans ((shifted_iterate_le_self 16 g).trans (shifted_iterate_le_self _ _))) (monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_coeff_via_option_equiv (coefficient_sum_norm none) 0) (shifted_iterate_le_self _ _)) q j v) (T_monotone_in_both_args (tower_le_monotone l))
end parametrization_bound_main_framework.height_discriminant_bounds_3
