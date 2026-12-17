import Proofs.homogeneous_poly_growth
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.nonvanishing_polynomials_and_growth_bounds
open MvPolynomial Filter analytic_box_measure_dynamics.A Submodule Module

theorem psi_bot_comap {E R : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] R) {U W : Submodule ℂ R}
    [FiniteDimensional ℂ U] (hf : ∀ a, f a ∈ U) (hW : W ≤ U) (h : finrank ℂ U < finrank ℂ E + finrank ℂ W) : ∃ a ≠ 0, f a ∈ W := by
  by_contra! n
  have z : ∀ a, f a ∈ W → a = 0 := fun a q => by_contra fun e => n a e q
  have := finiteDimensional_of_le hW
  have e := finrank_sup_add_finrank_inf_eq (LinearMap.range f) W
  have b : LinearMap.range f ⊓ W = ⊥ := eq_bot_iff.2 (by
    rintro _ ⟨⟨a, rfl⟩, q⟩
    rw [z a q, map_zero]
    exact zero_mem _)
  have l : LinearMap.range f ⊔ W ≤ U := sup_le (by rintro _ ⟨a, rfl⟩; exact hf a) hW
  rw [b, finrank_bot, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero f).2 fun a q => z a (q ▸ zero_mem _))] at e
  have := finrank_mono l
  omega

theorem box (n M : ℕ) : ∃ g : ((Fin n → Fin M) → ℂ) →ₗ[ℂ] place_type_measure_minkowski_constructions (Fin n), ∀ a, (a ≠ 0 → g a ≠ 0) ∧ (g a).totalDegree ≤ n * M := by
  let α : (Fin n → Fin M) → Fin n →₀ ℕ := fun j => Finsupp.equivFunOnFinite.symm fun i => j i
  have i : α.Injective := fun j j' e => _root_.funext fun i => Fin.ext (DFunLike.congr_fun e i)
  have li := (basisMonomials (Fin n) ℂ).linearIndependent.comp α i
  refine ⟨Fintype.linearCombination ℂ (basisMonomials (Fin n) ℂ ∘ α), fun a => ⟨fun a0 e => a0 (_root_.funext (Fintype.linearIndependent_iff.1 li a e)), ?_⟩⟩
  rw [Fintype.linearCombination_apply]
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le (α j) 1).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact (Finset.sum_le_card_nsmul _ _ M fun i _ => (j i).2.le).trans (by simp)

theorem le_of_le_default {H : ℕ → ℕ} {C : ℝ} {r : ℕ} (h : ∀ᶠ T : ℕ in atTop, (H T : ℝ) ≤ C * T ^ r) (c : ℕ) : ∃ M, H ((c + 1) * M) < M ^ (r + 1) := by
  have T : Tendsto (fun M => (c + 1) * M) atTop atTop := tendsto_atTop_mono (fun M => Nat.le_mul_of_pos_left M c.succ_pos) tendsto_id
  obtain ⟨M, ⟨a, b⟩, M0⟩ := (((T.eventually h).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (C * ((c + 1 : ℕ) : ℝ) ^ r))).and (eventually_gt_atTop 0)).exists
  refine ⟨M, (Nat.cast_lt (α := ℝ)).1 (a.trans_lt ?_)⟩
  rw [Nat.cast_mul, mul_pow, ← mul_assoc, Nat.cast_pow, pow_succ']
  exact mul_lt_mul_of_pos_right b (pow_pos (Nat.cast_pos.2 M0) _)

theorem real_inequality_cLDS {H : ℕ → ℕ} {C : ℝ} {r : ℕ} (h : ∀ᶠ T : ℕ in atTop, (H T : ℝ) ≤ C * T ^ r) (a : ℕ) : ∃ e M, r * M ≤ e ∧ H (a + e) < M ^ r + H e := by
  by_contra! n
  obtain ⟨M, hM⟩ := le_of_le_default h (a + r)
  have : ∀ j, M ^ r * j ≤ H (a * j + (r + 1) * M) := fun j => by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := n (a * j + (r + 1) * M) M ((Nat.mul_le_mul_right M r.le_succ).trans (Nat.le_add_left _ _))
      rw [Nat.mul_succ, Nat.mul_succ, add_comm (a * j) a, add_assoc]
      omega
  have := this M
  rw [← add_mul, ← add_assoc, ← pow_succ] at this
  omega

theorem mem_sub_pow {κ R : Type} [Fintype κ] [CommRing R] [Algebra ℂ R] {V : Submodule ℂ R} (o : 1 ∈ V) {z : κ → R} (hz : ∀ k, z k ∈ V) {P : place_type_measure_minkowski_constructions κ} {e : ℕ}
    (h : P.totalDegree ≤ e) : aeval z P ∈ V ^ e := by
  have := analytic_box_measure_dynamics.dynamical_ideal_iteration.Le.bounded_degree_aeval_in_span_power (fun o : Option κ => o.elim 1 z) (subset_span ⟨none, rfl⟩) (P := rename some P) ((totalDegree_rename_le _ _).trans h)
  rw [aeval_rename] at this
  have l : span ℂ (Set.range fun o : Option κ => o.elim 1 z) ≤ V := span_le.2 (by rintro _ ⟨_ | k, rfl⟩; exacts [o, hz k])
  exact pow_le_pow_left' l e this

variable {ι : Type} [Fintype ι] {p : Ideal (place_type_measure_minkowski_constructions ι)}
omit [Fintype ι] in
theorem aeval_commutes_with_quotient_mk {κ : Type} (π : κ → place_type_measure_minkowski_constructions ι) (B : place_type_measure_minkowski_constructions κ) : Ideal.Quotient.mk p (aeval π B) = aeval (fun k => Ideal.Quotient.mk p (π k)) B :=
  comp_aeval_apply π (Ideal.Quotient.mkₐ ℂ p) B

theorem integrality_gluing (h : p.IsPrime) : ∃ (r : ℕ) (π : Fin r → place_type_measure_minkowski_constructions ι), tree_node_tree_pullback_submodule p r ∧ (∀ i, (π i).totalDegree ≤ 1) ∧ ∀ B : place_type_measure_minkowski_constructions _, aeval π B ∈ p → B = 0 := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun i => Ideal.Quotient.mk p (X i))) (place_type_measure_minkowski_constructions ι ⧸ p) := ⟨fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun i => Ideal.Quotient.mk p (X i)))
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, (aeval_commutes_with_quotient_mk X P).symm.trans (congrArg _ (aeval_X_left_apply P))⟩⟩
  have : FaithfulSMul ℂ (place_type_measure_minkowski_constructions ι ⧸ p) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ (place_type_measure_minkowski_constructions ι ⧸ p)).injective
  obtain ⟨t, s, tb⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range fun i => Ideal.Quotient.mk p (X i : place_type_measure_minkowski_constructions ι))
  have := ((Set.finite_range _).subset s).fintype
  choose i hi using fun k : t => s k.2
  let e := (Fintype.equivFin t).symm
  refine ⟨_, fun k => X (i (e k)), ⟨h, tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype t)⟩, fun k => (totalDegree_X _).le, fun B q => ?_⟩
  refine (algebraicIndependent_iff.1 (tb.1.comp e e.injective)) B ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_commutes_with_quotient_mk] at q
  exact (congrArg (aeval · B) (_root_.funext fun k => (hi (e k)).symm)).trans q

theorem analytic_on_analytic_family_properties_3 (prime_ideal_axiom_properties_hold : axiom_prime_ideal_properties) (dom : filter_map_eval_ratio) (h : p.IsPrime) {r : ℕ} {π : Fin r → place_type_measure_minkowski_constructions ι} (hπ : ∀ B : place_type_measure_minkowski_constructions _, aeval π B ∈ p → B = 0) {Z : Set (ι → ℂ)} (morphism_evaluation_at_points : Z ∈ gen p) :
    ∃ B : place_type_measure_minkowski_constructions (Fin r), B ≠ 0 ∧ ∀ t, eval t B ≠ 0 → ∃ x ∈ Z, ev π x = t := by
  let y : ι → FractionRing (place_type_measure_minkowski_constructions ι ⧸ p) := fun i => algebraMap (place_type_measure_minkowski_constructions ι ⧸ p) _ (Ideal.Quotient.mk p (X i))
  have e : reduction_valuation_roth.witt_ideal ℂ y = p := Ideal.ext fun P => by
    have : aeval y P = algebraMap (place_type_measure_minkowski_constructions ι ⧸ p) _ (Ideal.Quotient.mk p (aeval X (P : place_type_measure_minkowski_constructions ι))) := by rw [aeval_commutes_with_quotient_mk]; exact aeval_algebraMap_apply _ _ P
    rw [aeval_X_left_apply] at this
    exact (RingHom.mem_ker.trans (this ▸ IsFractionRing.to_map_eq_zero_iff)).trans Ideal.Quotient.eq_zero_iff_mem
  have m := (dom ι (Fin r) _ y π 1 (by simp)).2
  have b : (reduction_valuation_roth.witt_ideal ℂ fun k => aeval y (π k) / aeval y (1 : place_type_measure_minkowski_constructions ι)) = ⊥ := eq_bot_iff.2 fun B q => hπ B (e.le (by
    simp only [map_one, div_one] at q
    exact (comp_aeval_apply π (aeval y) B).trans q))
  rw [e, b] at m
  obtain ⟨B, e_base_sequence, hB⟩ := ((((prime_ideal_axiom_properties_hold _ ⊥).1 Ideal.isPrime_bot).2.2 _).1).1 (m.ge (image_mem_map morphism_evaluation_at_points))
  refine ⟨B, e_base_sequence, fun t q => ?_⟩
  obtain ⟨x, x1, C0prime_lower_bound⟩ := hB t (bot_le (a := reduction_valuation_roth.witt_ideal ℂ t)) q
  exact ⟨x, x1, by simpa using C0prime_lower_bound⟩

theorem poly_difference_map (atom_2 : valuation_existence_and_minimality_complex_height_admissible_measure) {r : ℕ} (h : tree_node_tree_pullback_submodule p r) : ∃ a e : ℕ,
    (∀ π : Fin (r + 1) → place_type_measure_minkowski_constructions ι, (∀ i, (π i).totalDegree ≤ 1) → ∃ B ≠ (0 : place_type_measure_minkowski_constructions _), B.totalDegree ≤ a ∧ aeval π B ∈ p) ∧
    ∀ A ∉ p, A.totalDegree ≤ a → ∀ π : Fin r → place_type_measure_minkowski_constructions ι, (∀ i, (π i).totalDegree ≤ 1) → ∃ B ≠ (0 : place_type_measure_minkowski_constructions _), B.totalDegree ≤ e ∧ ∃ Q, A * Q - aeval π B ∈ p := by
  have := h.1
  have o : (1 : place_type_measure_minkowski_constructions ι ⧸ p) ∈ card_product_bound_T p (regular_add_scalar ι) := subset_span ⟨none, rfl⟩
  have fg : (card_product_bound_T p (regular_add_scalar ι)).FG := fg_span (Set.finite_range _)
  obtain ⟨δ, v⟩ := (atom_2 ι p r h).1 _ (regular_add_scalar ι) ⟨0, 1, card_product_bound_T p (regular_add_scalar ι), one_ne_zero, fun q => one_ne_zero ((mem_bot ℂ).1 (q ▸ o)), fg, by
    rw [← one_eq_span, one_mul, zero_add, pow_one]⟩
  have rk := analytic_box_measure_dynamics.dynamical_ideal_iteration.Le.lifts_to_property fg v
  have dg : ∀ (P : place_type_measure_minkowski_constructions ι) k, P.totalDegree ≤ k → Ideal.Quotient.mk p P ∈ card_product_bound_T p (regular_add_scalar ι) ^ k := fun P k q => by
    have := mem_sub_pow o (z := fun i => Ideal.Quotient.mk p (X i)) (fun i => subset_span ⟨some i, rfl⟩) q
    rwa [← aeval_commutes_with_quotient_mk, aeval_X_left_apply] at this
  generalize card_product_bound_T p (regular_add_scalar ι) = V at o fg rk dg
  have fd : ∀ e, FiniteDimensional ℂ ↥(V ^ e) := fun e => Module.Finite.iff_fg.2 (fg.pow e)
  have k : ∀ (n M e : ℕ) (W : rational_submodule p), W ≤ V ^ e → n * M ≤ e → finrank ℂ ↥(V ^ e) < M ^ n + finrank ℂ W → ∀ π : Fin n → place_type_measure_minkowski_constructions ι, (∀ i, (π i).totalDegree ≤ 1) →
      ∃ B ≠ (0 : place_type_measure_minkowski_constructions _), B.totalDegree ≤ e ∧ Ideal.Quotient.mk p (aeval π B) ∈ W := fun n M e W l le lt π hπ => by
    obtain ⟨g, hg⟩ := box n M
    obtain ⟨a, a0, q⟩ := psi_bot_comap ((aeval fun k => Ideal.Quotient.mk p (π k)).toLinearMap ∘ₗ g)
      (fun a => mem_sub_pow o (fun k => pow_one V ▸ dg _ 1 (hπ k)) ((hg a).2.trans le)) l (by simpa using lt)
    exact ⟨g a, (hg a).1 a0, (hg a).2.trans le, aeval_commutes_with_quotient_mk π _ ▸ q⟩
  obtain ⟨M, hM⟩ := le_of_le_default (H := fun e => finrank ℂ ↥(V ^ e)) rk r
  obtain ⟨e, M', l, lt⟩ := real_inequality_cLDS (H := fun e => finrank ℂ ↥(V ^ e)) rk ((r + 1) * M)
  refine ⟨(r + 1) * M, (r + 1) * M + e, fun π hπ => ?_, fun A e_two_arg_function dA π hπ => ?_⟩
  · obtain ⟨B, e_base_sequence, d_a_param, q⟩ := k (r + 1) M _ ⊥ bot_le le_rfl (hM.trans_le (Nat.le_add_right _ _)) π hπ
    exact ⟨B, e_base_sequence, d_a_param, Ideal.Quotient.eq_zero_iff_mem.1 q⟩
  · have inj : Function.Injective (LinearMap.mulLeft ℂ (Ideal.Quotient.mk p A)) := mul_right_injective₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 e_two_arg_function)
    obtain ⟨B, e_base_sequence, d_a_param, u, -, q⟩ := k r M' ((r + 1) * M + e) ((V ^ e).map (LinearMap.mulLeft ℂ (Ideal.Quotient.mk p A))) (by
      rintro _ ⟨u, q, rfl⟩
      rw [pow_add]
      exact mul_mem_mul (dg A _ dA) q) (l.trans (Nat.le_add_left _ _)) (lt.trans_eq (congrArg _ (equivMapOfInjective _ inj _).finrank_eq)) π hπ
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨B, e_base_sequence, d_a_param, Q, Ideal.Quotient.eq.1 q⟩

omit [Fintype ι] in
theorem vanishing_lifting {κ : Type} (π : κ → place_type_measure_minkowski_constructions ι) (B : place_type_measure_minkowski_constructions κ) (x : ι → ℂ) : eval x (aeval π B) = eval (ev π x) B := comp_aeval_apply π (aeval x) B

end arithmetical_definability.nonvanishing_polynomials_and_growth_bounds
