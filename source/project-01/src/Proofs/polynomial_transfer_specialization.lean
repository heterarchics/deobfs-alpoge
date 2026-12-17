import Proofs.vanishing_dependence
import Proofs.bounded_growth_family
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial hiding funext
open Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
noncomputable section

theorem filter_imp_mono {p q : ℕ → Prop} (h : (∀ᶠ n in germ_filter, p n) → ∀ᶠ n in germ_filter, q n) : ∀ᶠ n in germ_filter, p n → q n :=
  Ultrafilter.eventually_imp.2 h
namespace ultrafilter_limit_homomorphism
variable {δ : ℕ} (S : ultrafilter_limit_homomorphism δ) {τ τ' : Type}
theorem transfer_polynomial_relation_specialization_and_algebraic_closure_transfer {R : Finset (MvPolynomial zero_counting_open_domain S.algebraic_closure_type)} {y : Fin 3 → Q} {s : Fin 2 → Q} :
    isometry_structure R y s ↔ ∀ᶠ n in germ_filter, is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) (to_int_finsupp n y) (to_int_finsupp n s) := by
  unfold is_integer_matrix_integer_matrix_properties
  rw [eventually_all_finset]
  refine forall₂_congr fun P _ => S.aeval_vanishing_from_eval.trans (eventually_congr (.of_forall fun n => ?_))
  rw [show to_int_finsupp n (Sum.elim y s) = Sum.elim (to_int_finsupp n y) (to_int_finsupp n s) from funext fun i => by cases i <;> rfl]
theorem aeval_eval_commute_approximation [Finite τ'] (y : τ → Q) (A : τ' → MvPolynomial τ S.algebraic_closure_type) :
    ∀ᶠ n in germ_filter, to_int_finsupp n (fun i => aeval y (A i)) = fun i => eval (to_int_finsupp n y) (S.lift_mv_poly n (A i)) :=
  (eventually_all.2 fun i => S.approx_commutes_with_aeval y (A i)).mono fun _ => funext
theorem coeff_preserved_in_intermediate_field {G : MvPolynomial τ S.algebraic_closure_type} {n : ℕ} {F : IntermediateField ℚ dual_algebraic_closure_Q}
    (h : ∀ a ∈ G.coeffs, germ_rep (a : Q) n ∈ F) (α : τ →₀ ℕ) : (S.lift_mv_poly n G).coeff α ∈ F := by
  rw [lift_mv_poly, eval_germ_poly_coeff]
  split_ifs with q
  · rw [coeff_map]
    exact h _ (coeff_mem_coeffs α fun z => mem_support_iff.1 q (by rw [coeff_map, z, map_zero]))
  · exact zero_mem _
theorem preserves_coefficient_pattern {P : MvPolynomial zero_counting_open_domain S.algebraic_closure_type} {e : ℕ × ℕ} (h : weighted_homogeneous_approximation_germ_main P e) (n : ℕ) : weighted_homogeneous_approximation_germ_main (S.lift_mv_poly n P) e :=
  fun _ a => h.map (algebraMap S.algebraic_closure_type Q) (eval_germ_poly_coeff_nonzero_implies a)
theorem satisfies_and (n : ℕ) (j : ℤ) (t : Fin 2 → (S.d n).K) (i : zero_counting_open_domain) :
    Sum.elim (scaled_y0 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t) i ∈ (S.d n).σ.range := by
  cases i
  exacts [⟨_, (eval_map_ring_hom_height_chain_conjectures _ _ _).symm⟩, ⟨_, rfl⟩]
end ultrafilter_limit_homomorphism

theorem special_torsion_implies_property_Y_coverage : implication_to_main_result_approximation_germ_main := fun pp δ S f hf j l ψ R A e algebraic_independence_base_existence hA hY => by
  classical
  obtain ⟨B, k, pre⟩ := bounded_linear_dependence pp algebraic_independence_base_existence.pos.2
  choose! eisenstein_e2 hP using algebraic_independence_base_existence.weighted_approx_exists
  obtain ⟨c, E, ext, mem⟩ := S.fin (Finset.univ.biUnion fun i : Fin 2 => (ψ.F i).coeffs ∪ (A i).coeffs)
  obtain ⟨n₀, num⟩ := eventual_dominance_exponential (R.sup fun P => (eisenstein_e2 P).1) B c k e.1 e.2
  have h0 : ∀ y : Fin 3 → Q, ∀ᶠ n in germ_filter, to_int_finsupp n ((f.pow l).primrec_fst_of_tuple y) = ((S.d n).f.up (S.d n).σ)^[l] (to_int_finsupp n y) := fun y =>
    ((S.aeval_eval_commute_approximation y (f.pow l).F).and (hf.pow l)).mono fun _ a => a.1.trans (a.2 _)
  have h1 : ∀ᶠ n in germ_filter, ∀ z : zero_counting_open_domain → dual_algebraic_closure_Q, is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) (z ∘ .inl) (z ∘ .inr) →
      is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) fun i => eval (z ∘ .inr) (S.lift_mv_poly n (ψ.F i)) :=
    germ_finite_forall_swap fun z : zero_counting_open_domain → Q => filter_imp_mono fun q => by
      filter_upwards [S.transfer_polynomial_relation_specialization_and_algebraic_closure_transfer.1 (algebraic_independence_base_existence.pow_preserves_relation_forward (z ∘ .inl) (z ∘ .inr) (S.transfer_polynomial_relation_specialization_and_algebraic_closure_transfer.2 q)), h0 (z ∘ .inl),
        S.aeval_eval_commute_approximation (z ∘ .inr) ψ.F] with n a b c
      exact (congrArg₂ (is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n)) b c).mp a
  have h2 : ∀ᶠ n in germ_filter, ∀ z : zero_counting_open_domain → dual_algebraic_closure_Q, (∀ s, is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) s) →
      is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) (z ∘ .inl) (z ∘ .inr) := germ_finite_forall_swap fun z : zero_counting_open_domain → Q => filter_imp_mono fun q =>
    S.transfer_polynomial_relation_specialization_and_algebraic_closure_transfer.1 (algebraic_independence_base_existence.base' (z ∘ .inl) (z ∘ .inr) fun s => S.transfer_polynomial_relation_specialization_and_algebraic_closure_transfer.2 ((q.and (h0 (z ∘ .inl))).mono fun n a =>
      (congrArg (is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) · _) a.2).mpr (a.1 _)))
  have h3 : ∀ᶠ n in germ_filter, ∀ s : Fin 2 → dual_algebraic_closure_Q, (∀ i, eval s (S.lift_mv_poly n (ψ.F i)) = 0) → s = 0 :=
    germ_finite_forall_swap fun s : Fin 2 → Q => filter_imp_mono fun q => by
      obtain rfl : s = 0 := by_contra fun s0 => ψ.eval_nonzero s0 (funext fun i =>
        S.aeval_vanishing_from_eval.2 (q.mono fun _ a => a i))
      exact germ_zero_eventually_zero.mono fun _ a => funext fun _ => a
  have h4 : ∀ᶠ n in germ_filter, ∀ z : zero_counting_open_domain → dual_algebraic_closure_Q, (∃ t ∈ (S.d n).C.X (S.tag_of n j),
      z = Sum.elim (scaled_y0 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) →
      is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) (z ∘ .inl) fun i => eval z (S.lift_mv_poly n (A i)) := germ_finite_forall_swap fun z : zero_counting_open_domain → Q => filter_imp_mono fun q => by
    let z' : zero_counting_open_domain → S.algebraic_closure_type := fun i => ⟨z i, S.eventually_in_range_implies_algebraic_closure (q.mono fun n ⟨t, _, a⟩ => by
      have := S.satisfies_and n j t i
      rwa [← a] at this)⟩
    have w := (vanishes_on_ideal_comp_injective (L := Q)).2 (hY z' q)
    rw [show (fun i => algebraMap S.algebraic_closure_type Q (eval z' (A i))) = fun i => aeval z (A i) from
      funext fun i => S.eval_coe_eq_aeval_coe z' (A i)] at w
    exact ((S.transfer_polynomial_relation_specialization_and_algebraic_closure_transfer.1 w).and (S.aeval_eval_commute_approximation z A)).mono fun n a => (congrArg (is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) _) a.2).mp a.1
  have key : ∀ᶠ n in germ_filter, (∀ t s, is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) (scaled_y0 (S.ι n j) t) s) ∨ ∃ c : Fin 2 → dual_algebraic_closure_Q, c ≠ 0 ∧
      ∀ t : Fin 2 → dual_algebraic_closure_Q, ∑ i, c i * eval (Sum.elim (scaled_y0 (S.ι n j) t) t) (S.lift_mv_poly n (A i)) = 0 := by
    filter_upwards [h1, h2, h3, h4, ext, mem, S.index_shift_eventually j 0, germ_filter_cofinite n₀] with n h1 h2 h3 h4 ext mem tag_of ge
    obtain ⟨T, card, spec_condition_a, hT⟩ := pre (E n).F (algebraMap _ dual_algebraic_closure_Q) (fun i => S.lift_mv_poly n (ψ.F i))
      (fun i => S.specialization_preserves_homogeneity (ψ.hom i) n) h3 fun i α => ⟨⟨_, S.coeff_preserved_in_intermediate_field (fun a q => mem a (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ q⟩)) α⟩, rfl⟩
    have le : S.tag_of n j ≤ 3 * (S.d n).J := by omega
    rw [show (S.d n).f.up (S.d n).σ = ((S.d n).f.additive_spec_hom_left_component.map (S.d n).σ).H_det_one from
      funext fun y => funext fun i => (eval_map _ _ _).symm] at h1 h2
    refine dichotomy_vanishing_or_dependence ((S.d n).f.additive_spec_hom_left_component.map (S.d n).σ) (S.probability_x n j).hom.1 ((gen_map_ring_hom (S.d n).σ).2 ((S.d n).C.gen _ le).1) algebraic_independence_base_existence.pos.1 ?_
      (fun P r => ⟨eisenstein_e2 P, Finset.le_sup (f := fun P => (eisenstein_e2 P).1) r, S.preserves_coefficient_pattern (hP P r) n⟩)
      (ψ := fun s i => eval s (S.lift_mv_poly n (ψ.F i))) (fun y s => h1 (Sum.elim y s)) (fun y s => h2 (Sum.elim y s))
      (fun i => S.preserves_coefficient_pattern (hA i) n) spec_condition_a ?_
      (num n ge _ _ _ _ _ finrank_pos (S.d n).lam_ge_1 ((S.d n).C.le _ le) ext.2 card)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t0, a, b, c, lt, q⟩ := ((S.d n).C.gen _ le).2 t ht
      refine ⟨fun z => t0 (funext fun i => (map_eq_zero (S.d n).σ).1 (congrFun ((S.probability_x n j).nz _ (congrFun z)) i)),
        a, b - a, (S.d n).σ c, by omega, ?_⟩
      have perm_cond_apply : scaled_y0 (S.ι n j) ((S.d n).σ ∘ t) = (S.d n).σ ∘ fun i => eval t (((S.d n).C.C (S.tag_of n j)).ι i) :=
        funext fun i => eval_map_ring_hom_height_chain_conjectures _ _ _
      have it := fun a => (congrArg _ perm_cond_apply).trans (iterate_map_ring_hom (S.d n).f.additive_spec_hom_left_component (S.d n).σ a _)
      rw [Nat.add_sub_cancel' lt.le]
      exact (it b).trans ((congrArg ((S.d n).σ ∘ ·) q).trans ((ring_hom_commutes_smul _ c _).trans
        (congrArg ((S.d n).σ c • ·) (it a).symm)))
    · rintro _ ⟨t, ht, rfl⟩
      have a1 := h4 _ ⟨t, ht, rfl⟩
      rw [Sum.elim_comp_inl] at a1
      have a2 : ∀ i, eval (Sum.elim (scaled_y0 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) (S.lift_mv_poly n (A i)) ∈ (E n).F :=
        fun i => eval_mem (fun α _ => S.coeff_preserved_in_intermediate_field (fun a q => mem a
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ q⟩)) α)
            fun i => (S.satisfies_and n j t i).elim fun x e => by rw [← e]; exact ext.1 x
      exact ⟨a1, hT _ fun i => ⟨⟨_, a2 i⟩, rfl⟩⟩
  rcases Ultrafilter.eventually_or.1 key with q | q
  · refine .inl fun z hz s => (vanishes_on_ideal_comp_injective (L := Q)).1 (S.transfer_polynomial_relation_specialization_and_algebraic_closure_transfer.2 ((q.and hz).mono fun n ⟨a, t, _, b⟩ => ?_))
    exact (congrArg (is_integer_matrix_integer_matrix_properties R (S.lift_mv_poly n) · _) (funext fun i => congrFun b (.inl i))).mpr (a _ _)
  obtain ⟨c, hc⟩ := q.choice
  obtain ⟨c' : Fin 2 → Q, e'⟩ := germ_finite_surjective c
  refine .inr (descend_linear_relation_approximation_germ_main (algebraMap S.algebraic_closure_type Q) (fun z i => eval z (A i)) (c := c') (fun z => ?_) fun z hz => ?_)
  · subst z
    obtain ⟨n, ⟨a, b⟩, d⟩ := ((hc.and e').and (germ_zero_eventually_zero (K := dual_algebraic_closure_Q))).exists
    exact a.1 (b.symm.trans (funext fun _ => d))
  rw [Fin.sum_univ_two, show algebraMap S.algebraic_closure_type Q (eval z (A 0)) = _ from S.eval_coe_eq_aeval_coe z _,
    show algebraMap S.algebraic_closure_type Q (eval z (A 1)) = _ from S.eval_coe_eq_aeval_coe z _]
  generalize hw : (fun i => (z i : Q)) = w
  refine germ_eq_zero_iff_eventually_zero_approximation_germ_main.2 ?_
  filter_upwards [hc, e', hz, germ_add_eventually_add (c' 0 * aeval w (A 0)) (c' 1 * aeval w (A 1)), germ_mul_eventually_mul (c' 0) (aeval w (A 0)),
    germ_mul_eventually_mul (c' 1) (aeval w (A 1)), S.approx_commutes_with_aeval w (A 0), S.approx_commutes_with_aeval w (A 1)] with n a b ⟨t, _, d⟩ r1 r2 real_inequality_convexity zmod4_eval_ring_hom etale_lifting_2
  have := a.2 ((S.d n).σ ∘ t)
  rw [Fin.sum_univ_two, ← b, ← d, hw] at this
  exact r1.trans ((congrArg₂ (· + ·) (r2.trans (congrArg _ zmod4_eval_ring_hom)) (real_inequality_convexity.trans (congrArg _ etale_lifting_2))).trans this)

end
end height_chain_conjectures.approximation_germ_main
