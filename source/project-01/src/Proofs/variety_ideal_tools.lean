import Proofs.parametrization_bound_framework
import Proofs.bounded_degree_properties
import Proofs.polynomial_degree_tower
import Proofs.algebraic_independence_closure
set_option autoImplicit false

namespace parametrization_bound_main_framework.G
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds hilbert_function_degree_bounds.C Function
open reduction_valuation_roth.compatible_tau_lie (surj_units_and_elements mem_kernel_iff_aeval_zero)
open height_chain_conjectures.K (rank_in_subset Top is_pull_family period_lift_condition)
open transcendence_bounded_freeness.reduction_norm_bound (upper_set scaled_eval_poly_eval coeff_eq_aeval_homogeneous_component)
open transcendence_bounded_freeness.GoodValuationFamily (term_app eval_bind1_sum_elim)
attribute [local irreducible] iterated_power_tower_bounded_height_finiteness
variable {M δ e n x r : ℕ} {p : Ideal (tangent_space_structure M dual_algebraic_closure_Q)} {S : homogeneous_limit_heights.GoodValuationFamily.homogeneous_polynomial_data (M := M) weighted_sum_sieve_parameters_and_approximation δ e n} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {z : Fin (M + 1) → Ω}

def V (S : homogeneous_limit_heights.GoodValuationFamily.homogeneous_polynomial_data (M := M) weighted_sum_sieve_parameters_and_approximation δ e n) (x : ℕ) : Set (tangent_space_structure M dual_algebraic_closure_Q) :=
  {P | ∃ e ≤ x, P.IsHomogeneous e ∧ ∀ a ∈ S.S, quasi_norm_structure (term_app S.g) δ x a → eval a P = 0}
def prime_ideal_containment_set (S : homogeneous_limit_heights.GoodValuationFamily.homogeneous_polynomial_data (M := M) weighted_sum_sieve_parameters_and_approximation δ e n) (x r : ℕ) : Set (Ideal (tangent_space_structure M dual_algebraic_closure_Q)) :=
  {p | p.IsPrime ∧ V S x ⊆ p ∧ ∃ u : Fin r → Fin (M + 1), ∀ P, rename u P ∈ p → P = 0}
theorem prime_ideal_containment_set.P_monotone_decreasing {x' : ℕ} (h : x ≤ x') : prime_ideal_containment_set S x' r ⊆ prime_ideal_containment_set S x r := fun _ a => ⟨a.1, fun _ ⟨e, b, c, d⟩ =>
  a.2.1 ⟨e, b.trans h, c, fun y u v => d y u (v.mono h)⟩, a.2.2⟩
theorem variety_krull_dimension_bound : height_chain_conjectures.K.filtered_ring_structure_witt_verschiebung_filtration (V S x) x := fun _ ⟨_, a, b, _⟩ => b.totalDegree_le.trans a
theorem alg_indep_iff_rank_eq_card {u : Fin r → Fin (M + 1)} : period_lift_condition (z ∘ u) ↔ ∀ P, rename u P ∈ witt_ideal dual_algebraic_closure_Q z → P = 0 :=
  algebraicIndependent_iff.trans (forall_congr' fun P => by rw [← aeval_rename]; rfl)
theorem ideal_mem_variety_iff : witt_ideal dual_algebraic_closure_Q z ∈ prime_ideal_containment_set S x r ↔ is_pull_family (V S x) z ∧ (r : ℕ∞) ≤ rank_in_subset dual_algebraic_closure_Q z := by
  refine (and_iff_right (RingHom.ker_isPrime _)).trans (and_congr Iff.rfl ⟨fun ⟨u, h⟩ => (height_chain_conjectures.K.degree_eq_iff_fin_N.1 (alg_indep_iff_rank_eq_card.2 h)).trans
    (Matroid.eRk_mono _ (Set.range_comp_subset_range _ _)), fun h => ?_⟩)
  obtain ⟨I, a, b, c⟩ := (Matroid.le_eRk_iff).1 h
  have := (Set.finite_of_encard_eq_coe c).to_subtype
  have ε : I ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, c]; rfl)
  choose u hu using fun i => a (ε.symm i).2
  exact ⟨u, alg_indep_iff_rank_eq_card.1 (by
    rw [show z ∘ u = Subtype.val ∘ ε.symm from funext hu]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 b) _ ε.symm.injective)⟩
theorem top (h : prime_ideal_containment_set S x (r + 1) = ∅) (m : witt_ideal dual_algebraic_closure_Q z ∈ prime_ideal_containment_set S x r) : Top (V S x) z := ⟨(ideal_mem_variety_iff.1 m).1, fun _ _ _ _ z' o _ =>
  le_trans (Order.le_of_lt_add_one (not_le.1 fun k => h.le (ideal_mem_variety_iff.2 ⟨o, by exact_mod_cast k⟩))) (ideal_mem_variety_iff.1 m).2⟩
theorem power_sum_product_bound {c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := T_inequality_via_sum_indices 6 0 ((Le.le_of_le_R (shifted_iterate_le_self _ _)).pow (.Le_antitone h
  ((((Le.mul Le.le_of_le_default (Le.le_of_le_R (shifted_iterate_le_self _ _))).Le_antitone h').add Le.le_of_le_default).pow ((Le.mul (a := 1024) (b := 1024) Le.le_of_le_default Le.le_of_le_default).Le_antitone (by norm_num)))))
theorem homogeneous_independent_count_bound (l : M + 2 ≤ x) (h : prime_ideal_containment_set S x (r + 1) = ∅) : (prime_ideal_containment_set S x r).encard ≤ (T 6 x : ℕ) := by
  obtain ⟨c, b, g⟩ := height_chain_conjectures.K.index_type_main.bounded_ideal_membership_result (Fin (M + 1))
  obtain ⟨Ps, a, g, -⟩ := g x _ (by omega) (variety_krull_dimension_bound (S := S))
  refine (Set.encard_le_encard (t := Ps) fun p m => ?_).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.2 (a.trans (power_sum_product_bound b (by rw [Fintype.card_fin]; omega)))))
  obtain ⟨L, _, _, z, rfl, -⟩ := surj_units_and_elements p m.1
  exact g L z (top h m)
theorem adjoin_separable (l : M + 2 ≤ x) (t : Top (V S x) z) : ∃ ρ : tangent_space_structure M dual_algebraic_closure_Q, ρ.totalDegree ≤ T 6 x ∧ aeval z ρ ≠ 0 ∧
    ∀ (L : Type) [Field L] [Algebra dual_algebraic_closure_Q L] (w : Fin (M + 1) → L), is_pull_family (V S x) w → upper_set w ρ ≠ 0 → ∀ P ∈ witt_ideal dual_algebraic_closure_Q z, upper_set w P = 0 := by
  obtain ⟨c, b, g⟩ := height_chain_conjectures.K.index_type_main.separating_polynomial_property_holds (Fin (M + 1))
  obtain ⟨ρ, a, g1, g2⟩ := g x _ Ω z (by omega) variety_krull_dimension_bound t
  refine ⟨ρ, a.trans (power_sum_product_bound b (by rw [Fintype.card_fin]; omega)), g1, fun L _ _ w o n P m => ?_⟩
  have k : P * ρ ∈ (Ideal.span (V S x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := dual_algebraic_closure_Q)]
    exact fun a h => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 fun n =>
      g2 a (fun q u => h q (Ideal.subset_span u)) n m))
  replace k := RingHom.mem_ker.1 ((RingHom.ker_isPrime (aeval (R := dual_algebraic_closure_Q) fun i => Polynomial.C (w i) * Polynomial.X)).radical_le_iff.2
    (Ideal.span_le.2 fun q u => by
      obtain ⟨_, -, v, -⟩ := id u
      exact (aeval_scaled_X_homogeneous w v).trans (by rw [o q u, map_zero, zero_mul])) k)
  rw [map_mul] at k
  exact (mul_eq_zero.1 k).resolve_right n
theorem eval_zero_implies_aeval_zero_variety_ideal_tools {P : tangent_space_structure M dual_algebraic_closure_Q} (h : upper_set z P = 0) : aeval z P = 0 := by
  simpa [h] using (scaled_eval_poly_eval (x := z) P 1).symm
theorem hom (l : M + 2 ≤ x) (t : Top (V S x) z) : Hom (witt_ideal dual_algebraic_closure_Q z) := fun P m j =>
  let ⟨_, _, a, b⟩ := adjoin_separable l t
  (coeff_eq_aeval_homogeneous_component P j).symm.trans (by rw [b Ω z t.1 (mt eval_zero_implies_aeval_zero_variety_ideal_tools a) P m, Polynomial.coeff_zero])

variable (A : homogeneous_limit_heights.GoodValuationFamily.homogeneous_polynomial_data (M := M) weighted_sum_sieve_parameters_and_approximation δ e n)
theorem Q_to_B (l : e ≤ x) {a : parametrization_bound_main_framework.affine_space_over_algebraic_closure_polynomial_degree_height_tower M} (o : is_pull_family (V A x) a) (h : term_app A.g a = 0) : a = 0 := by_contra fun k =>
  let ⟨P, b, c, d⟩ := A.nd a k h
  d (o P ⟨e, l, b, fun y u _ => c y u⟩)
theorem push (two : 2 ≤ δ) (l : M + δ + e ≤ x) (h : prime_ideal_containment_set A x (r + 1) = ∅) (m : p ∈ prime_ideal_containment_set A (δ * x) r) :
    p.comap (bind₁ A.g) ∈ prime_ideal_containment_set A x r := by
  obtain ⟨L, _, _, z, rfl, -⟩ := surj_units_and_elements p m.1
  have t := top h (prime_ideal_containment_set.P_monotone_decreasing (Nat.le_mul_of_pos_left _ (by omega)) m)
  rw [show (witt_ideal dual_algebraic_closure_Q z).comap (bind₁ A.g) = witt_ideal dual_algebraic_closure_Q (primrec_fst_of_tuple A.g z) from Ideal.ext fun P => Eq.congr_left (aeval_bind₁ z A.g P)]
  refine ideal_mem_variety_iff.2 ⟨fun P ⟨d, a, b, c⟩ => (aeval_bind₁ z A.g P).symm.trans (m.2.1 ⟨_, Nat.mul_le_mul_left _ a, b.aeval _ A.hom,
    fun y u v => (eval_bind1_sum_elim _ _ _).trans (c _ (A.mem y u).2.2 (v.next (by omega)))⟩), (ideal_mem_variety_iff.1 m).2.trans (height_chain_conjectures.K.degree_monotone_in_range ?_)⟩
  obtain ⟨N, g, c⟩ := weighted_family.dependent_result (I := witt_ideal dual_algebraic_closure_Q z) (F := A.g) fun a o => Q_to_B A (by omega) fun q u => o (t.1 q u)
  rintro _ ⟨i, rfl⟩
  refine height_chain_conjectures.K.mem_closure_iff_algebraic.2 (reduction_valuation_roth.compatible_tau_lie.integral_criterion_valuation_subrings _ fun O o k => (O.valuation_le_one_iff _).1 ?_).isAlgebraic
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  exact (weighted_family.each_coord_bounded_by_max O z i).trans ((pow_le_one_iff (by omega)).1 ((weighted_family.valuation_log_sup (hom (by omega) t) A.hom c O
    (fun _ _ _ => (O.valuation_le_one_iff _).2 (o _)) le_rfl z0).trans ((one_mul _).trans_le (Finset.sup_le fun j _ =>
      (O.valuation_le_one_iff _).2 (k _ (Algebra.subset_adjoin ⟨j, rfl⟩))))))
theorem n_lt_T_bound (l : M + 2 ≤ x) (l' : x ≤ n + 1) (h : prime_ideal_containment_set A x 2 = ∅) : n < T 6 x := by
  let w : Fin (n + 1) → Fin (M + 1) → RatFunc dual_algebraic_closure_Q := fun a => (RatFunc.X : RatFunc dual_algebraic_closure_Q) • (algebraMap dual_algebraic_closure_Q _ ∘ (A.u a).1)
  have ev : ∀ a {P : tangent_space_structure M dual_algebraic_closure_Q} {d}, P.IsHomogeneous d → (P ∈ witt_ideal dual_algebraic_closure_Q (w a) ↔ eval (A.u a).1 P = 0) := fun a P d u => by
    rw [mem_kernel_iff_aeval_zero, E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 u, aeval_algebraMap_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ RatFunc.X_ne_zero), map_eq_zero]
    rfl
  choose i hi using fun a => Function.ne_iff.1 (A.mem _ (A.u a).2).1
  have := (Set.encard_le_encard_of_injOn (s := Set.univ) (t := prime_ideal_containment_set A x 1) (f := fun a => witt_ideal dual_algebraic_closure_Q (w a)) (fun a _ => ⟨RingHom.ker_isPrime _,
    fun P ⟨d, _, b, c⟩ => (ev a b).2 (c _ (A.u a).2 (quasi_norm_structure.mono l' ((A.sum_is_type_fn a).imp fun _ s => by exact_mod_cast s))),
    fun _ => i a, alg_indep_iff_rank_eq_card.1 (algebraicIndependent_unique_type_iff.2 fun k =>
      RatFunc.transcendental_X (by
        have := k.mul (isAlgebraic_algebraMap ((A.u a).1 (i a))⁻¹)
        rwa [map_inv₀, show (w a ∘ fun _ : Fin 1 => i a) default = RatFunc.X * algebraMap dual_algebraic_closure_Q _ ((A.u a).1 (i a)) from rfl,
          mul_inv_cancel_right₀ ((map_ne_zero _).2 (hi a))] at this))⟩) fun a _ b _ k => A.inj a b ((A.u a).1 (i b) / (A.u b).1 (i b))
      (funext fun j => by
        have u := (isHomogeneous_C_mul_X ((A.u b).1 (i b)) j).sub (isHomogeneous_C_mul_X ((A.u b).1 j) (i b))
        have := (ev a u).1 (k.ge ((ev b u).2 (by simp [mul_comm])))
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hi b)]
        linear_combination this)).trans (homogeneous_independent_count_bound l h)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.cast_le.1 this
theorem subexponential_growth_iterate (l : ℕ) : ∃ g : Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q, (∀ j, (g j).IsHomogeneous (δ ^ l)) ∧ term_app g = (term_app A.g)^[l] ∧
    ∀ p : Ideal (tangent_space_structure M dual_algebraic_closure_Q), (Ideal.comap (bind₁ A.g))^[l] p = p.comap (bind₁ g) := by
  induction l with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X dual_algebraic_closure_Q j, funext fun _ => funext fun j => eval_X j,
      fun p => Ideal.ext fun P => by simp⟩
  | succ l ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨fun j => bind₁ g (A.g j), fun j => (A.hom j).aeval g a, funext fun y => ?_, fun p => Ideal.ext fun P => ?_⟩
    · rw [iterate_succ_apply', ← b]
      exact funext fun j => eval_bind1_sum_elim g y (A.g j)
    · rw [iterate_succ_apply', c]
      exact Iff.of_eq (congrArg (· ∈ p) (bind₁_bind₁ A.g g P))

theorem main_result (cut : fg_intersection_closed) (two : 2 ≤ δ) (l : M + δ + e ≤ x) {G : ℕ} (hG : T 40 x ≤ G) (h : prime_ideal_containment_set A x (r + 2 + 1) = ∅)
    (ne : (prime_ideal_containment_set A (T 12 G) (r + 2)).Nonempty) : ∃ (κ δ' : ℕ) (D : diagonal_structure M κ δ'), D.density_condition_good_points_density (T 40 x) G := by
  have x1 := shifted_iterate_le_self 40 x
  have ideal_dimension_formula := hG.trans (shifted_iterate_le_self 9 G)
  have up : ∀ i, T 9 G ≤ δ ^ i * T 9 G := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  have it : ∀ i j, ∀ p ∈ prime_ideal_containment_set A (δ ^ (j + i) * T 9 G) (r + 2), (Ideal.comap (bind₁ A.g))^[i] p ∈ prime_ideal_containment_set A (δ ^ j * T 9 G) (r + 2) ∧
      ∀ a : parametrization_bound_main_framework.affine_space_over_algebraic_closure_polynomial_degree_height_tower M, p ≤ witt_ideal dual_algebraic_closure_Q a → (term_app A.g)^[i] a = 0 → a = 0 := fun i j => by
    induction i with
    | zero => exact fun _ m => ⟨m, fun _ _ => id⟩
    | succ i ih =>
      intro p m
      have := up (j + i)
      have := up (j + (i + 1))
      have k := ih _ (push A two (by omega) (Set.subset_eq_empty (prime_ideal_containment_set.P_monotone_decreasing (by omega)) h) (by rwa [← mul_assoc, ← pow_succ']))
      exact ⟨k.1, fun a o v => Q_to_B A (by omega) (fun q w => o (m.2.1 w)) (k.2 _ (fun P w => (eval_bind1_sum_elim A.g a P).symm.trans (o w)) v)⟩
  obtain ⟨p, k, st, var_index_eq, nat_index_eq, perm_cond_apply⟩ : ∃ p k, p ∈ prime_ideal_containment_set A (δ ^ (0 + k) * T 9 G) (r + 2) ∧ 0 < k ∧ k ≤ T 6 x ∧
      (Ideal.comap (bind₁ A.g))^[k] p = p := by
    obtain ⟨p, m⟩ := ne
    replace m : ∀ i j, j + i ≤ T 6 x → _ := fun i j a => (it i j p (prime_ideal_containment_set.P_monotone_decreasing (T_inequality_via_sum_indices 3 9 (((Le.le_of_le_R (by omega)).pow
      (Le.le_of_le_R ((T_monotone_in_both_args a).trans ideal_dimension_formula))).mul (Le.le_of_le_R le_rfl))) m)).1
    by_contra! c
    have q : ∀ a b : Fin (T 6 x + 1), (Ideal.comap (bind₁ A.g))^[a] p = (Ideal.comap (bind₁ A.g))^[b] p → a ≤ b := fun a b u =>
      not_lt.1 fun v => c _ (a - b) (m b _ (by omega)) (by omega) (by omega) (by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), u])
    have := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun (a : Fin (T 6 x + 1)) _ => prime_ideal_containment_set.P_monotone_decreasing ((x1.trans ideal_dimension_formula).trans (up 0))
      (m a 0 (by omega))) fun a _ b _ u => (q a b u).antisymm (q b a u.symm)).trans (homogeneous_independent_count_bound (by omega) h)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  have nz := (it k 0 p st).2
  replace st := prime_ideal_containment_set.P_monotone_decreasing (up _) st
  have m := prime_ideal_containment_set.P_monotone_decreasing (x1.trans ideal_dimension_formula) st
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := subexponential_growth_iterate A k
  obtain ⟨L, _, _, z, rfl, -⟩ := surj_units_and_elements p m.1
  have t := top h m
  have prod_map_scalar_id : M + δ ^ k ≤ T 40 x := T_inequality_via_sum_indices 3 6 ((Le.le_of_le_R (T_lower_bound_via_x 6)).add ((Le.le_of_le_R (T_lower_bound_via_x 6)).pow (Le.le_of_le_R nat_index_eq)))
  obtain ⟨u, hu⟩ := m.2.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg dual_algebraic_closure_Q (tangent_space_structure M dual_algebraic_closure_Q ⧸ witt_ideal dual_algebraic_closure_Q z) < _ from trdeg_lt_aleph0_of_finiteType)
  have d2 := AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => Ideal.Quotient.mkₐ dual_algebraic_closure_Q (witt_ideal dual_algebraic_closure_Q z) (X (u i)))
    (algebraicIndependent_iff.2 fun P a => hu P (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at a; rw [rename_eq_aeval]; exact a)))
  rw [hd, Cardinal.mk_fin, Nat.cast_le] at d2
  have mp : ∀ P ∈ witt_ideal dual_algebraic_closure_Q z, bind₁ g P ∈ witt_ideal dual_algebraic_closure_Q z := fun P a => ((eta2_over_eta3_cubed _).symm.trans perm_cond_apply).ge a
  rw [← g2] at nz
  refine ⟨d - 1, _, ⟨two.trans (Nat.le_self_pow var_index_eq.ne' δ), by omega, _, m.1, hom (by omega) t, by rw [hd, Nat.sub_add_cancel (by omega)],
    g, g1, mp, nz⟩, prod_map_scalar_id, fun a v => ?_, fun a ⟨a0, a1, a2, _⟩ => ⟨1, ?_⟩, fun H ⟨h1, j, aeval_ring_hom_transcendence_composite_result, h2⟩ => by_contra fun c => ?_⟩
  · obtain ⟨c, b, q⟩ := height_chain_conjectures.K.index_type_main.nonvanishing_witness_property_holds (Fin (M + 1)) (Option (Fin (r + 2)))
    have r1 : r + 2 ≤ M + 1 := by simpa using Nat.cast_le.1 ((ideal_mem_variety_iff.1 m).2.trans (height_chain_conjectures.K.degree_le_card_index z))
    refine cut dual_algebraic_closure_Q L _ _ (T 6 x) (z ∘ u) z ⟨alg_indep_iff_rank_eq_card.2 hu, by
      rw [Fintype.card_fin, Fintype.card_fin]; exact T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (T_lower_bound_via_x 0)).add (Le.le_of_le_R (T_lower_bound_via_x 0))), fun i => ?_⟩ dual_algebraic_closure_Q a
      fun P w y => v P w (y.trans (tower_monotone_upper 40 le_rfl))
    obtain ⟨χ, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := q x _ L z (fun o => X (o.elim i u)) (by omega) variety_krull_dimension_bound t (fun _ => by rw [totalDegree_X]; omega) fun w =>
      h.le ⟨m.1, m.2.1, (fun o => o.elim i u) ∘ _root_.finSuccEquiv (r + 2), alg_indep_iff_rank_eq_card.1 (by
        simp only [aeval_X] at w
        exact w.comp _ (_root_.finSuccEquiv (r + 2)).injective)⟩
    refine ⟨χ, c1, c2.trans (power_sum_product_bound b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)), ?_⟩
    rw [← matrix_divisibility_implies_subspace_preservation]
    exact congrArg (aeval · χ) (funext fun o => by cases o <;> simp)
  · rw [one_smul]
    refine ⟨fun v => a0 (nz a a1 v), fun P w => (aeval_bind₁ a g P).symm.trans (a1 (mp P w)), fun j => ?_, quasi_norm_structure.zero_2⟩
    obtain ⟨p', p1, p2⟩ := GoodValuationFamily.rational_eval_homogeneous (g1 j)
    have := a1 (st.2.1 ⟨_, by omega, (g1 j).sub p1, fun y w _ => by
      rw [map_sub, (p2 y (A.mem y w).2.1).2 ((A.mem _ (g2 ▸ Set.MapsTo.iterate (fun y w => (A.mem y w).2.2) k w : term_app g y ∈ A.S)).2.1 j),
        sub_self]⟩)
    rw [mem_kernel_iff_aeval_zero, map_sub, sub_eq_zero] at this
    exact (p2 a a2).1.imp fun q v => this.trans v
  obtain ⟨ρ, r1, r2, real_inequality_convexity⟩ := adjoin_separable (by omega) t
  obtain ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ : ∃ i ∈ Finset.range (ρ.totalDegree + 1), aeval z (homogeneousComponent i ρ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine (m.1.mem_or_mem (st.2.1 ⟨_, T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (T_lower_bound_via_x 0 aeval_ring_hom_transcendence_composite_result)).add (Le.le_of_le_R (T_lower_bound_via_x 0 ((Finset.mem_range_succ_iff.1 choice_I2_lower_bound).trans
    ((T_monotone_in_both_args r1).trans hG))))), h2.mul (homogeneousComponent_isHomogeneous i ρ), fun a v v' => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun w => by_contra fun y => c ⟨a, ⟨(A.mem a v).1, fun P o => eval_zero_implies_aeval_zero_variety_ideal_tools (real_inequality_convexity dual_algebraic_closure_Q a
        (fun _ ⟨_, _, _, s⟩ => s a v (v'.mono (x1.trans ideal_dimension_formula))) (fun s => w ((coeff_eq_aeval_homogeneous_component ρ i).symm.trans (by rw [s, Polynomial.coeff_zero]))) P o), (A.mem a v).2.1,
        ?_⟩, y⟩))⟩)).elim h1 choice_alpha_exponential_bound
  show quasi_norm_structure (term_app g) _ G a
  rw [g2]
  exact (v'.mono (shifted_iterate_le_self 9 G)).subexponential_growth_iterate k

theorem subgroup_map (cut : fg_intersection_closed) : torus_shift_covering := fun G _ le M δ e n k₀ two l sigma_tendsto_at_top A => by_contra fun no => by
  have s2 : ∀ i x, x ≤ (tower_function_parametrization_bound_main_framework G)^[i] x := fun i =>
    id_le_iterate_of_id_le (f := tower_function_parametrization_bound_main_framework G) (fun x => (shifted_iterate_le_self 40 x).trans ((le _).trans (shifted_iterate_le_self 12 _))) i
  have step : ∀ x r, k₀ ≤ x → prime_ideal_containment_set A x (r + 2 + 1) = ∅ → prime_ideal_containment_set A (tower_function_parametrization_bound_main_framework G x) (r + 2) = ∅ := fun x r a h =>
    Set.not_nonempty_iff_eq_empty.1 fun ne =>
      let ⟨κ, δ', D, o⟩ := main_result A cut two (l.trans a) (le _) h ne
      no ⟨κ, δ', _, D, o⟩
  have : ∀ i r, i + r = M → prime_ideal_containment_set A ((tower_function_parametrization_bound_main_framework G)^[i] k₀) (r + 2) = ∅ := fun i => by
    induction i with
    | zero =>
      refine fun r a => Set.eq_empty_of_forall_notMem fun p m => ?_
      obtain ⟨L, _, _, z, rfl, -⟩ := surj_units_and_elements p m.1
      have := Nat.cast_le.1 ((ideal_mem_variety_iff.1 m).2.trans (height_chain_conjectures.K.degree_le_card_index z))
      rw [Fintype.card_fin] at this
      omega
    | succ i ih => exact fun r a => by rw [iterate_succ_apply']; exact step _ r (s2 _ _) (ih (r + 1) (by omega))
  have b := s2 M k₀
  have c : (tower_function_parametrization_bound_main_framework G)^[M] k₀ ≤ (tower_function_parametrization_bound_main_framework G)^[M + 2] k₀ := by rw [add_comm, iterate_add_apply]; exact s2 _ _
  exact (n_lt_T_bound A (by omega) ((c.trans ((shifted_iterate_le_self 9 _).trans sigma_tendsto_at_top)).trans n.le_succ) (this M 0 rfl)).not_ge ((shifted_iterate_monotone (by omega) c).trans sigma_tendsto_at_top)

end parametrization_bound_main_framework.G
