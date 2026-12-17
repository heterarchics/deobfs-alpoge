import Proofs.homogeneous_poly_factorization
import Proofs.prime_pullback_transcendence
import Proofs.symmetry_defect_polynomials

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.T
open height_chain_conjectures.K
open E291425 (dual_algebraic_closure_Q complex_structure_matrix)
open MvPolynomial hiding funext
open Matrix hiding map
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield valuation_span_membership existence_of_Hodge_point)
variable {K L : Type} [Field K] [Field L] {N e M : ℕ} {H : ℝ}

theorem good_sequence_properties.pullback_section {v : AbsoluteValue L ℝ} {w : ℝ} (h : good_sequence_properties v w) (x y : finsupp_zmod_p L 1) :
    v (pullback_section x y) ≤ w * ((⨆ s, v (x s)) * ⨆ s, v (y s)) := by
  have a : ∀ i j, v (x i * y j) ≤ (⨆ s, v (x s)) * ⨆ s, v (y s) := fun i j => (map_mul v _ _).trans_le (mul_le_mul
    (Finite.le_ciSup (fun s => v (x s)) i) (Finite.le_ciSup (fun s => v (y s)) j) (v.nonneg _)
    (Real.iSup_nonneg fun _ => v.nonneg _))
  rw [height_chain_conjectures.T.pullback_section, sub_eq_add_neg]
  exact h.add (a 0 1) ((v.map_neg _).trans_le (a 1 0))
theorem product_of_bilinear_height_bound (y : Fin M × Fin 4 → finsupp_zmod_p dual_algebraic_closure_Q 1) (residual_vector : ∀ p, y p ≠ 0) (h : ∀ p, kigami_limit_function (y p) ≤ H) :
    kigami_limit_function ![∏ j, pullback_section (y (j, 0)) (y (j, 2)) * pullback_section (y (j, 1)) (y (j, 3)),
      ∏ j, pullback_section (y (j, 0)) (y (j, 3)) * pullback_section (y (j, 1)) (y (j, 2))] ≤ M * (2 + 4 * H) := by
  obtain ⟨L, _, _, j, x, -, e, -⟩ := height_chain_conjectures.X.lifts_to_number_field (Function.uncurry y) (Function.uncurry y)
  obtain ⟨x, rfl⟩ : ∃ x : Fin M × Fin 4 → finsupp_zmod_p L 1, y = fun p => j ∘ x p :=
    ⟨fun p i => x (p, i), funext fun p => funext fun i => congrFun e (p, i)⟩
  have a := height_bound_from_valuations ![∏ l, pullback_section (x (l, 0)) (x (l, 2)) * pullback_section (x (l, 1)) (x (l, 3)),
      ∏ l, pullback_section (x (l, 0)) (x (l, 3)) * pullback_section (x (l, 1)) (x (l, 2))] x
    (fun p z => residual_vector p (funext fun i => (congrArg j (congrFun z i)).trans (map_zero j))) (fun _ => 1) (2 * M) fun v w a => by
      have b : w ^ (2 * M) * ∏ p, (⨆ s, v (x p s)) ^ 1 = ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := by
        simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.prod_prod_type, pow_mul]
      rw [b]
      have k : ∀ a1 a2 a3 a_le_t_minus_invR_times_J_with_Q : Fin 4, (∀ u : Fin 4 → ℝ, ∏ k, u k = u a1 * u a2 * (u a3 * u a_le_t_minus_invR_times_J_with_Q)) →
          v (∏ l, pullback_section (x (l, a1)) (x (l, a2)) * pullback_section (x (l, a3)) (x (l, a_le_t_minus_invR_times_J_with_Q))) ≤
            ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := fun _ _ _ _ e => by
        rw [map_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
        rw [map_mul, e]
        exact (mul_le_mul (a.pullback_section _ _) (a.pullback_section _ _) (v.nonneg _) ((v.nonneg _).trans (a.pullback_section _ _))).trans_eq (by ring)
      exact Fin.forall_fin_two.2 ⟨k 0 2 1 3 fun u => by rw [Fin.prod_univ_four]; ring,
        k 0 3 1 2 fun u => by rw [Fin.prod_univ_four]; ring⟩
  refine le_trans (le_of_eq (congrArg kigami_limit_function (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) (((height_chain_conjectures.X.height_of_composed_vector j _).trans_le a).trans
    ((add_le_add_right (Finset.sum_le_card_nsmul _ _ H fun p _ => ?_) _).trans_eq ?_))
  · simp [pullback_section]
  · simp [pullback_section]
  · rw [Nat.cast_one, one_mul]
    exact (height_chain_conjectures.X.height_of_composed_vector j _).symm.trans_le (h p)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
theorem ratio_of_evaluations_height_bound {A B : embedding_data_multivariate_system_framework dual_algebraic_closure_Q 1} (a : A.IsHomogeneous M) (b : B.IsHomogeneous M)
    (h : ∀ r, eval r A * eval r B = 0 → kigami_limit_function r ≤ H) {t t' : finsupp_zmod_p dual_algebraic_closure_Q 1} (t0 : t ≠ 0) (t1 : t' ≠ 0) (ht : kigami_limit_function t ≤ H)
    (ht' : kigami_limit_function t' ≤ H) : kigami_limit_function ![1, eval t A * eval t' B / (eval t B * eval t' A)] ≤ M * (2 + 4 * H) := by
  have H0 := (height_chain_conjectures.X.height_nonneg_homogeneous_ideal_membership_4 t).trans ht
  obtain z | z := eq_or_ne (eval t B * eval t' A) 0
  · rw [z, div_zero, show ![(1 : dual_algebraic_closure_Q), 0] = algebraMap ℚ dual_algebraic_closure_Q ∘ ![1, 0] from
      funext (Fin.forall_fin_two.2 ⟨(map_one _).symm, (map_zero _).symm⟩), height_chain_conjectures.X.height_of_composed_vector]
    refine (normalized_log_height_dominated_le (x := (0 : Unit → ℚ) ^ 0) (Fin.forall_fin_two.2 ⟨.inr ⟨(), .inl (pow_zero _).symm⟩, .inl rfl⟩)).trans ?_
    rw [height_pow_ineq, Nat.cast_zero, zero_mul]
    positivity
  have s : ∀ {G : embedding_data_multivariate_system_framework dual_algebraic_closure_Q 1} {u}, G.IsHomogeneous M → eval u G ≠ 0 → ∃ (c : dual_algebraic_closure_Q) (r : Fin M → finsupp_zmod_p dual_algebraic_closure_Q 1), c ≠ 0 ∧
      (∀ j, r j ≠ 0 ∧ eval (r j) G = 0) ∧ ∀ t, eval t G = c * ∏ j, pullback_section t (r j) := fun {G u} g n => by
    obtain ⟨c, α, β, e⟩ := split g
    replace e : ∀ t, eval t G = c * ∏ j, pullback_section t ![-β j, α j] := fun t =>
      (e t).trans (congrArg _ (Finset.prod_congr rfl fun j _ => by simp [pullback_section, mul_comm]))
    exact ⟨c, _, fun w => n (by rw [e, w, zero_mul]), fun j => ⟨fun w => n (by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w]; simp [pullback_section]), mul_zero]), by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (mul_comm _ _)), mul_zero]⟩, e⟩
  obtain ⟨c, r, c0, poly_f, e⟩ := s a (right_ne_zero_of_mul z)
  obtain ⟨c', r', c1, r1, e'⟩ := s b (left_ne_zero_of_mul z)
  refine le_of_eq_of_le ?_ (product_of_bilinear_height_bound (fun p => ![t, t', r' p.1, r p.1] p.2) (fun ⟨j, k⟩ => ?_) fun ⟨j, k⟩ => ?_)
  · rw [← height_chain_conjectures.X.height_smul_eq _ z, ← height_chain_conjectures.X.height_smul_eq ![∏ _, _, _] (mul_ne_zero c0 c1)]
    refine congrArg kigami_limit_function (funext (Fin.forall_fin_two.2 ⟨(mul_one _).trans ?_, (mul_div_cancel₀ _ z).trans ?_⟩))
    · change _ = c * c' * ∏ j, pullback_section t (r' j) * pullback_section t' (r j)
      rw [e, e', Finset.prod_mul_distrib]; ring
    · change _ = c * c' * ∏ j, pullback_section t (r j) * pullback_section t' (r' j)
      rw [e, e', Finset.prod_mul_distrib]; ring
  · fin_cases k
    exacts [t0, t1, (r1 j).1, (poly_f j).1]
  · fin_cases k
    exacts [ht, ht', h _ (mul_eq_zero_of_right _ (r1 j).2), h _ (mul_eq_zero_of_left (poly_f j).2 _)]

theorem map_commutes_with_filtration (F : homogeneous_injective_system K N e) (s : K →+* L) (l : ℕ) : ∀ i, map s ((F.subexponential_growth_iterate l).F i) = ((F.map s).subexponential_growth_iterate l).F i := by
  induction l with
  | zero => exact fun i => (map_pow _ _ _).trans (congrArg (· ^ 1) (map_X _ _))
  | succ l ih => exact fun i => (map_bind₁ _ _ _).trans (congrArg (bind₁ · _) (funext ih))
theorem jet_galois_equivariance_local (F : homogeneous_injective_system K N e) (h : 2 ≤ e) : frame_data_structures.homogeneous_injective_system e F.F := ⟨h, F.hom, fun _ a => by_contra fun n => F.eval_map_nonzero n (funext a)⟩
theorem prime_preserved_under_gl_action [Infinite K] (g : GL (Fin (N + 1)) K) {q : embedding_data_multivariate_system_framework K N} (h : Prime q) : Prime (bind₁ (homogeneous_injective_system.linear_map_preserves_reduction g).F q) :=
  have a : ∀ u v : GL (Fin (N + 1)) K, u.1 * v.1 = 1 → (bind₁ (homogeneous_injective_system.linear_map_preserves_reduction v).F).comp (bind₁ (homogeneous_injective_system.linear_map_preserves_reduction u).F) = AlgHom.id K _ :=
    fun u v w => AlgHom.ext fun A => MvPolynomial.funext fun y => by
      rw [AlgHom.comp_apply, homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, homogeneous_injective_system.gl_to_linear_map_apply, homogeneous_injective_system.gl_to_linear_map_apply, mulVec_mulVec, w, one_mulVec]; rfl
  (MulEquiv.prime_iff (AlgEquiv.ofAlgHom _ _ (a _ _ g.inv_mul) (a _ _ g.mul_inv))).2 h
def main_sieve_estimate (k₀ : Subfield L) (g : GL (Fin 3) L) (p : finsupp_zmod_p L 2 → Prop) : Prop :=
  ∃ G : embedding_data_multivariate_system_framework k₀ 2, complex_structure_matrix G ∧ ∀ y, eval (g.1 *ᵥ y) (map k₀.subtype G) = 0 ↔ p y
variable {k₀ : Subfield L} {g : GL (Fin 3) L}
theorem trivial_predicate_satisfiable : main_sieve_estimate k₀ g fun _ => False :=
  ⟨1, (complex_structure_matrix.is_nonzero_homogeneous_intro (isHomogeneous_one _ _) one_ne_zero).1, fun _ => by simp⟩
theorem main_sieve_estimate.or_2 {p q : finsupp_zmod_p L 2 → Prop} : main_sieve_estimate k₀ g p → main_sieve_estimate k₀ g q → main_sieve_estimate k₀ g fun y => p y ∨ q y := fun ⟨G, a, b⟩ ⟨G', c, d⟩ =>
  ⟨G * G', a.mul c, fun y => by rw [map_mul, map_mul, mul_eq_zero, b, d]⟩
theorem existence_of_invariant_polynomial_predicate (den : valuation_span_membership) (affine_transform : existence_of_Hodge_point) [IsAlgClosed K] [IsAlgClosed L] [CharZero L] [Algebra K L] (c : algebraically_closed_in_subfield k₀)
    (f : E291425.homogeneous_injective_system K 2) (d2 : 2 ≤ f.d)
    (h : ∀ (y : finsupp_zmod_p L 2) a b, b < a → f.primrec_fst_of_tuple^[a] y = f.primrec_fst_of_tuple^[b] y → ∀ i j, (g.1 *ᵥ y) i / (g.1 *ᵥ y) j ∈ k₀)
    (A : embedding_data_multivariate_system_framework K 2) (e_two_arg_function : A ≠ 0) (hA : ∀ E, Prime E → E ∣ A → ∃ q m, approximation_germ_main.equivariant_projection f q ∧ E ∣ (f.pow m).pull q) :
    ∃ p, main_sieve_estimate k₀ g p ∧ (∀ y, p y → p (f.primrec_fst_of_tuple y)) ∧ ∀ y, aeval y A = 0 → p y := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : homogeneous_injective_system L 2 f.d, Φ.H_det_one = f.primrec_fst_of_tuple := ⟨homogeneous_injective_system.map ⟨f.F, f.hom, fun y a => by_contra fun n =>
    f.eval_nonzero n (funext a)⟩ (algebraMap K L), funext fun y => funext fun i => eval_map _ _ _⟩
  have h' : ∀ (y : finsupp_zmod_p L 2) a b, b < a → Φ.H_det_one^[a] y = Φ.H_det_one^[b] y →
      ∃ (u : L) (x : finsupp_zmod_p k₀ 2), u ≠ 0 ∧ g.1 *ᵥ y = u • k₀.subtype ∘ x := fun y a b w w' => by
    obtain z | z := eq_or_ne (g.1 *ᵥ y) 0
    · exact ⟨1, 0, one_ne_zero, z.trans (one_smul _ _).symm⟩
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    exact ⟨_, fun i => ⟨_, h y a b w (hΦ ▸ w') i j⟩, z, funext fun i => (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨F, t, t0, hF⟩ := (Φ.conj g g).subset_lemma k₀.subtype (spanning_set_iff_vanishing.2 fun G m u _ w => by_contra fun n => by
    obtain ⟨y, a, b, a_anticommutes_with_b, e, z⟩ := den L _ _ _ (jet_galois_equivariance_local Φ d2) _ ((homogeneous_injective_system.linear_map_preserves_reduction g).bind_nonzero one_pos
      ((map_ne_zero_iff _ (map_injective k₀.subtype k₀.subtype.injective)).2 n))
    obtain ⟨r, x, poly_f, hx⟩ := h' y a b a_anticommutes_with_b e
    obtain ⟨r', x', -, hx'⟩ := h' (Φ.H_det_one y) a b a_anticommutes_with_b (by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact congrArg _ e)
    rw [← homogeneous_injective_system.conjugate_apply_x Φ g g, hx, homogeneous_injective_system.eval_pair_smul] at hx'
    exact z (by rw [homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, homogeneous_injective_system.gl_to_linear_map_apply, hx, eval_smul_homogeneous_height_chain_conjectures (u.map _), eval_map_ring_hom_height_chain_conjectures, w x ⟨_, x',
      ((eq_inv_smul_iff₀ (pow_ne_zero _ poly_f)).2 hx').trans (smul_smul _ _ _)⟩, map_zero, mul_zero])) fun _ a => a
  replace hF : ∀ y, (F.map k₀.subtype).H_det_one (g.1 *ᵥ y) = t • g.1 *ᵥ f.primrec_fst_of_tuple y := fun y => funext fun i => by
    rw [← hΦ, ← homogeneous_injective_system.conjugate_apply_x Φ g g]
    exact (congrArg _ (hF i)).trans ((map_mul _ _ _).trans (congrArg (· * _) (eval_C _)))
  have pre : ∀ p, main_sieve_estimate k₀ g p → ∀ n, main_sieve_estimate k₀ g fun y => ∃ i < n, p (f.primrec_fst_of_tuple^[i] y) := fun p a n => by
    induction n with
    | zero => simpa using trivial_predicate_satisfiable
    | succ n ih =>
      obtain ⟨G, b, b'⟩ := ih
      simp only [Nat.exists_lt_succ_left]
      refine a.or_2 ⟨bind₁ F.F G, (complex_structure_matrix.is_nonzero_homogeneous_intro (b.2.aeval _ F.hom) (F.bind_nonzero f.d_pos b.1)).1, fun y => ?_⟩
      refine Iff.trans ?_ (b' (f.primrec_fst_of_tuple y))
      rw [show map k₀.subtype (bind₁ F.F G) = bind₁ (F.map k₀.subtype).F (map k₀.subtype G) from map_bind₁ _ _ _,
        homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, hF, eval_smul_homogeneous_height_chain_conjectures (b.2.map _), mul_eq_zero, or_iff_right (pow_ne_zero _ t0)]
  have it : ∀ l, ∃ u : L, ∀ y, (F.map k₀.subtype).H_det_one^[l] (g.1 *ᵥ y) = u • g.1 *ᵥ f.primrec_fst_of_tuple^[l] y := fun l => by
    induction l with
    | zero => exact ⟨1, fun y => (one_smul _ _).symm⟩
    | succ l ih => exact ih.elim fun u e => ⟨_, fun y => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, homogeneous_injective_system.eval_pair_smul, hF, smul_smul]⟩
  have ev : ∀ y (q : embedding_data_multivariate_system_framework K 2), eval (g.1 *ᵥ y) (bind₁ (homogeneous_injective_system.linear_map_preserves_reduction g⁻¹).F (map (algebraMap K L) q)) = aeval y q := fun y q => by
    rw [homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, homogeneous_injective_system.gl_to_linear_map_apply, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map, aeval_def]
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (e_two_arg_function rfl).elim
  | h₂ A u => exact ⟨_, trivial_predicate_satisfiable, fun _ => id, fun y => (u.map _).ne_zero⟩
  | h₃ A E a pE ih =>
    obtain ⟨p, p1, p2, main_composite_result_height_bounds⟩ := ih a fun E' b b' => hA E' b (b'.mul_left _)
    obtain ⟨q, m, ⟨field_extension_valuation_closure, existence_of_t_and_pi, l, integral_operator_analytic, s, ev_negation_identity⟩, s', existence_of_z_v_t_pi⟩ := hA E pE (dvd_mul_right _ _)
    have adjugate_times_eval : ∀ n (x s : embedding_data_multivariate_system_framework K 2), (f.pow n).pull q = x * s → ∀ y : finsupp_zmod_p L 2,
        aeval (f.primrec_fst_of_tuple^[n] y) q = aeval y x * aeval y s := fun n x s e y => by
      rw [← f.pow_eval_iterate, ← E291425.homogeneous_injective_system.pull_aeval_commute, e, map_mul]
    have u : (bind₁ (homogeneous_injective_system.linear_map_preserves_reduction g⁻¹).F (map (algebraMap K L) q)).IsHomogeneous (1 * q.totalDegree) :=
      (existence_of_t_and_pi.2.map (algebraMap K L)).aeval _ (homogeneous_injective_system.linear_map_preserves_reduction g⁻¹).hom
    have v := prime_preserved_under_gl_action g⁻¹ (reduction_valuation_roth.algebraic_closure_transfer.irreducible_map_preserved (L := L) field_extension_valuation_closure.irreducible).prime
    obtain ⟨w, hw⟩ := it l
    obtain ⟨r, poly_f, hr⟩ := affine_transform L _ k₀ _ c v (.inr ⟨_, _, jet_galois_equivariance_local ((F.map k₀.subtype).subexponential_growth_iterate l)
      (d2.trans (Nat.le_self_pow integral_operator_analytic.ne' _)), fun i α => by rw [← map_commutes_with_filtration, coeff_map]; exact Subtype.prop _,
      C (w ^ (1 * q.totalDegree)) * bind₁ (homogeneous_injective_system.linear_map_preserves_reduction g⁻¹).F (map (algebraMap K L) s), MvPolynomial.funext fun y => by
        obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
        rw [homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, homogeneous_injective_system.iterate_morphism_eval, hw, eval_smul_homogeneous_height_chain_conjectures u, ev, adjugate_times_eval _ _ _ ev_negation_identity,
          map_mul, map_mul, ev, ev, eval_C, mul_left_comm]⟩)
    obtain ⟨G, hG⟩ : ∃ G, map k₀.subtype G = r • bind₁ (homogeneous_injective_system.linear_map_preserves_reduction g⁻¹).F (map (algebraMap K L) q) :=
      mem_range_map_iff_coeffs_subset.2 fun x b => (mem_coeffs_iff.1 b).elim fun α e => ⟨⟨_, hr α⟩, e.2.symm⟩
    refine ⟨_, (pre (fun y => aeval y q = 0) ⟨G, (complex_structure_matrix.is_nonzero_homogeneous_intro (IsHomogeneous.of_map k₀.subtype.injective
      (hG ▸ (homogeneousSubmodule _ L _).smul_mem r u)) fun z => smul_ne_zero poly_f v.ne_zero (by rw [← hG, z, map_zero])).1,
      fun y => by rw [hG, smul_eval, ev, mul_eq_zero, or_iff_right poly_f]⟩ (m + l)).or_2 p1,
      fun y => Or.imp ?_ (p2 y), fun y z => ?_⟩
    · rintro ⟨_ | i, b, z⟩
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 integral_operator_analytic
        exact ⟨l, by omega, (adjugate_times_eval _ _ _ ev_negation_identity y).trans (mul_eq_zero_of_left z _)⟩
      · exact ⟨i, by omega, z⟩
    · exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).imp
        (fun z => ⟨m, by omega, (adjugate_times_eval _ _ _ existence_of_z_v_t_pi y).trans (mul_eq_zero_of_left z _)⟩) (main_composite_result_height_bounds y)

end height_chain_conjectures.T
