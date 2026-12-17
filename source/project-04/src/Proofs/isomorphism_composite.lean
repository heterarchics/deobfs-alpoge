import Proofs.degree_finrank_bounds
import Proofs.finset_card_rank_bound
import Proofs.mv_poly_zero_set_transfer
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_height_quasi_finite.S
open MvPolynomial Set

theorem main_composite_result_from_isomorphism (S_isomorphism_implies_property : transcendence_main_conjectures.S.variety_cover_bound) (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (opaque_result : transcendence_main_conjectures.S.transcendence_basis_embedding_bound) (algebraic_closing_transfer_composition : transcendence_main_conjectures.S.subsingleton_adjoin_image) : transcendence_main_conjectures.S.index_finset_sigma := by
  intro va k _ _ _ L _ _ N δ X ξ cut val_polynomial_sup top
  classical
  have ball_norm_equivalence := opaque_result va k L N δ X ξ cut val_polynomial_sup top
  have c1 : N + 8 ≤ (δ + 2) ^ 2 ^ (N + 16) := le_trans (by omega) (((N + 16).lt_two_pow_self.trans (2 ^ (N + 16)).lt_two_pow_self).le.trans (Nat.pow_le_pow_left le_add_self _))
  have c2 : δ ≤ (δ + 2) ^ 2 ^ (N + 16) := le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
  rw [show 2 * N + 24 = N + 16 + (N + 8) by omega, pow_add 2 (N + 16), pow_mul]
  dsimp only at ball_norm_equivalence
  generalize (δ + 2) ^ 2 ^ (N + 16) = c at ball_norm_equivalence c1 c2
  obtain ⟨D, hD⟩ : ∃ D, D = (N + 1) * (c + 2) ^ N := ⟨_, rfl⟩
  obtain ⟨V, v1, v2⟩ := box (Fin N) c
  choose U u1 primrec_snd_unpair using fun d => box (Option (Fin d)) D
  have sp : ∀ {ι : Type} [Fintype ι] {a : MvPolynomial ι k} {n : ℕ}, a.totalDegree ≤ n → ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun h γ m =>
    (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)
  choose T t1 t2 using fun i : Fin (N + 1) × Fin (D + 1) => linear_comb_expansion (k := k) ((U i.1).filter (· none ≤ i.2)) (fun l : V => l.1.prod fun i e => ξ i ^ e)
    fun γ m => (u1 _ γ).1 (Finset.mem_filter.1 m).1
  choose 𝒵 derivation_pair_in_closure total_scale power_p_minus_one_in_closure using fun i => S_isomorphism_implies_property k _ _ (T i) (t1 i)
  refine (encard_cover_bound _ 𝒵 _ (B := (2 * (D + 1) + 4) ^ ((N + 2) * (c + N) ^ N + (D + (N + 1)) ^ (N + 1))) (fun i => (derivation_pair_in_closure i).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))) (fun i Z z => algebraic_closing_transfer_composition k L _ V (Fin i.1) (fun l => l.1.prod fun i e => ξ i ^ e)
    (fun o l => .inl (o, l)) (gen k _ _) Z (top ▸ IntermediateField.fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField k L).FG) (power_p_minus_one_in_closure i Z z)
      fun p m b => (t2 i p b).1 ((total_scale i).le ⟨Z, z, m⟩)) fun W g => ?_).trans (Nat.cast_le.2 (le_of_eq_of_le (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) (le_of_le_default c1 hD)))
  · have := i.1.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at primrec_snd_unpair v2 ⊢
    exact add_le_add (Nat.mul_le_mul (by omega) (v2.trans_le (Nat.choose_le_pow _ _))) ((Finset.card_filter_le _ _).trans ((primrec_snd_unpair _).trans_le ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))))
  obtain ⟨d, diagonal_twist, w, tb, main_conclusion_quotients_generate_valuation_conditions, hw⟩ := ball_norm_equivalence W g ⟨W.val⟩
  obtain ⟨a, b, a1, box_power, index_three, e⟩ := hw W.val
  obtain ⟨f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := transcendence_basis_extension_property_quasi_finite_degree_bounds tb main_conclusion_quotients_generate_valuation_conditions
  rw [show W.val ∘ w = _ from funext e] at f1 f2 parametric_hypotheses_imply_cardinality_bound
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ := S_implies k L N δ X ξ cut val_polynomial_sup top c c2 _ a b a1 box_power f1 f2
  rw [← hD] at real_inequality_convexity
  have index_map_fin2_to_fin7 : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [box_power, a1 o]
  let i : Fin (N + 1) × Fin (D + 1) := (⟨d, Nat.lt_succ_of_le diagonal_twist⟩, ⟨R.degreeOf none, Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans real_inequality_convexity)⟩)
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ (U d).filter (· none ≤ R.degreeOf none) → k,
      (∀ o, ∑ l : V, p (.inl (o, l)) • l.1.prod (fun i e => ξ i ^ e) = aeval ξ (o.elim b a)) ∧ map (eval p) (gen k _ _) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => aeval_support_subset_expansion V (R := o.elim b a) (fun γ m => (v1 γ).2 (sp (index_map_fin2_to_fin7 o) γ m)) ξ,
      (eval_gen_monomial _ _).trans (rep _ fun γ m => Finset.mem_filter.2 ⟨(u1 _ γ).2 (sp real_inequality_convexity γ m), monomial_le_degreeOf none m⟩)⟩
  have q : transcendence_main_conjectures.S.relative_trdeg_of_embeddings (fun l : V => l.1.prod fun i e => ξ i ^ e) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b :=
    funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  have n0 := (p1 none).trans_ne index_three
  obtain ⟨Z, z, m⟩ := (total_scale i).ge ((t2 i p n0).2 ((congrArg₂ (aeval · ·) q p2).trans (r1.ge (Ideal.mem_span_singleton_self R))))
  rw [← q] at f1 parametric_hypotheses_imply_cardinality_bound r2
  exact ⟨i, Z, z, p, ⟨m, n0, p2.trans_ne fun o => f2 ((RingHom.injective_iff_ker_eq_bot _).2 (r1.trans (Ideal.span_singleton_eq_bot.2 o))), f1,
    (gen_degree_bound _ fun γ m => (Finset.mem_filter.1 m).2).trans r2.le, (congrArg (fun W : IntermediateField k L => GT.transcendence_basis_derivation_property k W) parametric_hypotheses_imply_cardinality_bound).mpr g⟩, parametric_hypotheses_imply_cardinality_bound⟩
end transcendence_main_conjectures.valuation_height_quasi_finite.S
