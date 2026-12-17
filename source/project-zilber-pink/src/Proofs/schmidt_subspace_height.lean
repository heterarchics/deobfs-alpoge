import Proofs.galois_valuation_structure
import Proofs.galois_descent_valuation_2
import Proofs.coordinate_height_dichotomy

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds almost_complex_lattice_automorphic.N
variable {σ K L : Type} [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Fintype σ] {n : ℕ} {T : σ → L}
  {W : ValuationSubring ℂ} {q : over_element_in_subring T →+* ℂ} {V : ValuationSubring L}

theorem swap_sum_components (hT : IsTranscendenceBasis ℚ T) (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1))
    {α β : L} (ha : α ∈ over_element_in_subring T) (hb : β ∈ over_element_in_subring T) (index_three : W.valuation (val q β) ≠ 0)
    (h : ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → O.valuation α ≤ O.valuation β) : W.valuation (val q α) ≤ W.valuation (val q β) ∧
      (W.valuation (val q α) = W.valuation (val q β) → ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → O.valuation α = O.valuation β) := by
  have := hT.isAlgebraic_field
  have h_beta_3 : β ≠ 0 := fun e => index_three (by rw [e, val_phi_zero, map_zero])
  obtain ⟨w, i_two_ge_one, w_of_EE_identity, inv_gamma_mul_eq_one⟩ := integral_closure_membership_analytic_structural_axioms (algebraic_independence_implies_property hT.1) (aeval_in_subfield V fun i => (hq ⟨_, T_i_in T i⟩).2.1) (f := α / β) fun O t =>
    O.mem_of_valuation_le_one _ (map_div₀ O.valuation α β ▸ div_le_one_of_le₀ (h O t) zero_le)
  have a1 := mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 i_two_ge_one
  have a2 := mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 inv_gamma_mul_eq_one
  have e : w * α = w * (α / β) * β := by field_simp
  have e' := congrArg (fun b => W.valuation (val q b)) e
  simp only [val_map_mul q a1 ha, val_map_mul q a2 hb, map_mul] at e'
  rw [for_all_F_S q a1, (valuation_le_instance (hq _).1).eq_or_lt.resolve_right fun l => ((hq ⟨w, a1⟩).2.2.2 l).ne w_of_EE_identity, one_mul, for_all_F_S q a2] at e'
  refine ⟨e'.trans_le (mul_le_of_le_one_left' (valuation_le_instance (hq _).1)), fun p O t => ?_⟩
  have := congrArg O.valuation e
  rwa [map_mul, map_mul, (valuation_le_instance (section_retraction_structure.bounded_mem t a1)).eq_or_lt.resolve_right fun l => (t.2 _ i_two_ge_one l).ne w_of_EE_identity,
    (valuation_le_instance (section_retraction_structure.bounded_mem t a2)).eq_or_lt.resolve_right fun l => ((hq ⟨_, a2⟩).2.2.1 (t.2 _ inv_gamma_mul_eq_one l)).ne
      (mul_right_cancel₀ index_three (by rw [← e', p, one_mul])), one_mul, one_mul] at this

theorem cast_to_complex (automorphism_power_factorization_height_bound_galois_descent : automorphism_power_factorization_analytic_structural_axioms) (fac : h_valuation_power_law) {j : K →+* L} {Ψ : Finset K} {N e A E : ℕ} {a : K → ℕ} {t : Fin n → K} {i₀ : σ} {f : Fin n → σ}
    (hT : IsTranscendenceBasis ℚ T) (e0 : 0 < e) (mu_prime_at_base : 0 < E) (hΨ : ∀ ψ ∈ Ψ, N * ψ ∈ over_element_in_subring t)
    (he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ)
    (hf : ∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i))
    (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) (q0 : val q (T i₀) ≠ 0)
    (q_bracket_bound : W.valuation (val q (T i₀)) < 1) (hN : W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1)
    (ha : ∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) :
    bound_predicate j {O | section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O} (T i₀ ^ (e * E)) A N a t Ψ := by
  have := hT.isAlgebraic_field
  have : Nonempty σ := ⟨i₀⟩
  have poly_size_bound := T_i_in T i₀
  have p0 : 0 < W.valuation (val q (T i₀)) := zero_lt_iff.2 (W.valuation.ne_zero_iff.2 q0)
  have pl := fun a b : ℕ => pow_le_pow_iff_right_of_lt_one₀ (m := a) (n := b) p0 q_bracket_bound
  have az : ∀ ψ ∈ Ψ, N * j ψ ∈ over_element_in_subring T := fun ψ m => mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O o => by
    have := mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hΨ ψ m) (O.comap j) fun i => show j _ ∈ O from (hf i).2 ▸ mul_mem (pow_mem (o _) _) (o _)
    rwa [ValuationSubring.mem_comap, map_mul, map_natCast] at this
  rw [Nat.cast_mul, map_mul] at hN
  have inv_fun_decode : ∀ m : ℕ, W.valuation m = 1 → V.valuation m = 1 := fun m h => (valuation_nat_le_one_transcendence_valuation_bounds _ m).eq_or_lt.resolve_right fun l =>
    ((hq m).2.2.1 l).ne (by rwa [map_natCast])
  have n1 : ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → O.valuation N = 1 := fun O t => (valuation_nat_le_one_transcendence_valuation_bounds _ N).eq_or_lt.resolve_right fun l =>
    (t.2 _ (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 (natCast_mem _ N)) l).ne (inv_fun_decode N (value_group_eq_one_of_product (valuation_nat_le_one_transcendence_valuation_bounds _ _) (valuation_nat_le_one_transcendence_valuation_bounds _ _) hN))
  have shift_two : ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → ∀ b, O.valuation (N * b) = O.valuation b := fun O t b => by rw [map_mul, n1 O t, one_mul]
  have nat_poly_bound_growth_bound_predicates : ∀ (O : ValuationSubring L) c, O.valuation (T i₀ ^ (e * E)) ^ c = O.valuation (T i₀ ^ (e * E * c)) := fun O c => by
    rw [pow_mul _ (e * E), map_pow _ _ c]
  have qp : ∀ c, W.valuation (val q (T i₀ ^ c)) = W.valuation (val q (T i₀)) ^ c := fun c => by rw [val_map_pow q poly_size_bound, map_pow]
  have u1 : ∀ ψ ∈ Ψ, (∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → O.valuation (j ψ) ≤ O.valuation (T i₀ ^ (e * E * a ψ))) →
      spanning_communicator_condition j {O | section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m h O t => by
    rw [nat_poly_bound_growth_bound_predicates, ← shift_two O t]
    exact (swap_sum_components hT hq (az ψ m) (pow_mem poly_size_bound _) (qp _ ▸ pow_ne_zero _ p0.ne') fun O t => (shift_two O t _).trans_le (h O t)).2
      ((ha ψ m).2.trans (qp _).symm) O t
  have double_submodule_via_product : ∀ ψ ∈ Ψ, ∀ c, (∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → O.valuation (j ψ) = O.valuation (T i₀ ^ c)) →
      spanning_communicator_condition j {O | section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m c h => u1 ψ m fun O t => by
    have := (swap_sum_components hT hq (pow_mem poly_size_bound c) (az ψ m) ((ha ψ m).2 ▸ pow_ne_zero _ p0.ne') fun O t => ((shift_two O t _).trans (h O t)).ge).1
    rw [qp, (ha ψ m).2, pl] at this
    rw [h O t, map_pow, map_pow]
    exact pow_le_pow_of_le_one zero_le (valuation_le_instance (section_retraction_structure.bounded_mem t poly_size_bound)) this
  refine ⟨fun O t => valuation_le_instance (section_retraction_structure.bounded_mem t (pow_mem poly_size_bound _)), fun O t => O.mem_of_valuation_le_one _ (by rw [map_inv₀, n1 O t, inv_one]),
    fun O t i => ?_, fun ψ m => (ha ψ m).1, fun ψ m h => u1 ψ m fun O t => nat_poly_bound_growth_bound_predicates O _ ▸ h O t,
    fun ψ m c h => double_submodule_via_product ψ m _ fun O t => (h O t).trans (nat_poly_bound_growth_bound_predicates O c), fun ψ m ψ' m' d l => ?_, fun ψ m u h => ?_⟩
  · rw [nat_poly_bound_growth_bound_predicates, (hf i).2, map_mul]
    exact mul_le_of_le_one_right' (valuation_le_instance (section_retraction_structure.bounded_mem t (T_i_in T _)))
  · have := W.valuation.map_sub_le (ha ψ m).2.le ((ha ψ' m').2.trans_le ((pl _ _).2 (Nat.mul_le_mul_left _ l)))
    rw [← val_map_sub q (az ψ m) (az ψ' m'), ← mul_sub, ← map_sub, (ha _ d).2, pl] at this
    exact Nat.le_of_mul_le_mul_left this (mul_pos e0 mu_prime_at_base)
  refine (fac σ L T hT i₀ V (j ψ) (e * E * A) (fun i => (hq ⟨_, T_i_in T i⟩).2.1)
    (fun z => pow_ne_zero _ p0.ne' (by rw [← (ha ψ m).2, z, mul_zero, val_phi_zero, map_zero]))
    (inv_fun_decode _ (value_group_eq_one_of_product (valuation_nat_le_one_transcendence_valuation_bounds _ _) (valuation_nat_le_one_transcendence_valuation_bounds _ _) ((mul_comm _ _).trans hN))) (fun O t => ⟨ratfunc_membership (n1 O t) (section_retraction_structure.bounded_mem t (az ψ m)),
      fun g hg => ?_⟩) fun O t => O.mem_of_valuation_le_one _ (map_div₀ O.valuation _ _ ▸ div_le_one_of_le₀ (nat_poly_bound_growth_bound_predicates O A ▸ h O t) zero_le)).elim
    fun c h => double_submodule_via_product ψ m c fun O t => (h.2 O t).trans (map_pow _ _ _).symm
  obtain z | l := (valuation_le_instance (section_retraction_structure.bounded_mem t poly_size_bound)).eq_or_lt
  · obtain ⟨π, hπ, o⟩ := t.1
    exact u O t (by rw [map_pow, z, one_pow]) g.toRingEquiv (aeval_eq_implies_integral (algebraic_independence_implies_property hT.1) hπ o hg) fun i => show g _ = _ by
      rw [(hf i).2, map_mul, map_pow, alg_equiv_fixes_T, alg_equiv_fixes_T]
  · obtain ⟨κ, matrix_right_inverse, matrix_left_inverse, -, unit_shift_lemma⟩ := automorphism_power_factorization_height_bound_galois_descent σ L T hT i₀ e O {j ψ} g.toRingEquiv e0 (section_retraction_structure.over t l) (alg_equiv_fixes_T g) fun b hb => hg b (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 hb)
    exact (unit_shift_lemma _ (Finset.mem_singleton_self _)).trans (he κ (fun i => by
      rw [(hf i).2, mul_assoc, pow_mul, map_mul, map_pow, matrix_right_inverse, matrix_left_inverse _ (hf i).1]) ψ m)

theorem main_implication_chain_conclusion_height_bound_galois_descent : h_main_implication_chain := by
  intro automorphism_power_factorization_height_bound_galois_descent fac sh n K _ _ _ x Φ hx hΦ
  classical
  obtain ⟨Ψ, B, N, sub, triangular_action_conditions, hΨ, hB, H⟩ := monomial_to_poly sh n x Φ hx hΦ
  obtain ⟨M, M0, hM⟩ := equiv_extension_preserves_injectivity ((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ (Ψ ∪ B)) Prod.fst Prod.snd
  choose! s _ hs using fun (t : Fin n → K) b (h : b ∈ over_element_in_subring t) => conj h
  have m_def := mul_pos triangular_action_conditions M0
  refine ⟨Ψ, _, (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial, sub, m_def,
    Nat.factorial_pos _, hΨ, fun a => (H a).imp fun t iterated_power_tower_bounded_height_finiteness => ?_⟩
  have val_in_ring_of_int : ∀ b ∈ over_element_in_subring x, b ∈ integral_closure_with_rationals t := fun b h => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O o r => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h O (iterated_power_tower_bounded_height_finiteness.int O o (by simpa using r (N : ℚ)⁻¹))
  have mt := Fintype.mem_piFinset.2 iterated_power_tower_bounded_height_finiteness.mem
  have az : ∀ b ∈ Ψ ∪ B, (N * M : ℕ) * b ∈ over_element_in_subring t := fun b h => by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ N) (hM (t, b) (Finset.mem_product.2 ⟨mt, h⟩)
      (val_in_ring_of_int b ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b))))
  have h_az_mem_union := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨algebraic_independence_via_span hx fun i => val_in_ring_of_int _ (T_i_in x i), iterated_power_tower_bounded_height_finiteness.mem, h_az_mem_union, fun L _ _ _ j => ?_⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup
      fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    have := affine_transform ((s t ((N * M : ℕ) * ψ)).image j) (fun i => Finset.mem_image.2 (hs t _ (h_az_mem_union ψ m) L j (ι ^ i) fun k => matrix_power_fixpoint (h k) i))
      (Finset.card_image_le.trans (Finset.le_sup (f := fun p : (Fin n → K) × K => (s p.1 ((N * M : ℕ) * p.2)).card)
        (b := (t, ψ)) (Finset.mem_product.2 ⟨mt, m⟩)))
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 m_def.ne') this
  refine ⟨fun ι h => ⟨he ι h, (iterated_power_tower_bounded_height_finiteness.M_of L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E hT mu_prime_at_base hf hq q0 q_bracket_bound hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact iterated_power_tower_bounded_height_finiteness.ord L j _ _ A ((cast_to_complex automorphism_power_factorization_height_bound_galois_descent fac hT (Nat.factorial_pos _) mu_prime_at_base h_az_mem_union he hf hq q0 q_bracket_bound hN ha).mono m_def (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

theorem existence_of_good_subset_height_bound_galois_descent : h_existence_of_good_subset := main_implication_chain_conclusion_height_bound_galois_descent automorphism_power_factorization_height_bound_galois_descent p_independent_element_in_units holds_free_lattice_evaluation.apply_equiv_x

end almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
