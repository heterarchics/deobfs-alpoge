import Proofs.bounded_coeff_dependence
import Proofs.bounded_growth_bilinear

set_option autoImplicit false

open MvPolynomial Module derivation_frame_existence.approximation_hypotheses_valuation_definitions

namespace derivation_frame_existence.primcodable_structure
namespace unified_hypotheses_bundle

theorem nat_exp_growth_bound (n d : ℕ) : (bounded_multi_indices n d).card ≤ (d + 1) ^ n := by
  have h := Finset.card_le_card_of_injOn (s := bounded_multi_indices n d) (t := Fintype.piFinset fun _ : Fin n => Finset.range (d + 1))
    (fun α => (α : Fin n → ℕ)) (fun α hα => by
      have h1 := (Finset.mem_finsuppAntidiag.1 (Finset.mem_coe.1 hα)).1
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
      rw [← h1]
      exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    fun α _ β _ h => DFunLike.coe_injective h
  rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at h

theorem ev_ratio_norm_bound {n m : ℕ} {P : hermitian_complex_structure n} (hP : P.IsHomogeneous m) {B : ℝ} (e_base_sequence : 0 ≤ B) (hB : ∀ α, ‖P.coeff α‖ ≤ B)
    {x : Fin n → ℂ} (hx : ∀ a, ‖x a‖ ≤ 1) : ‖eval x P‖ ≤ ((m + 1) ^ n : ℕ) * B := by
  rw [eval_eq']
  have h1 : ‖∑ α ∈ P.support, P.coeff α * ∏ i, x i ^ α i‖ ≤ ∑ _α ∈ P.support, B := by
    refine norm_sum_le_of_le _ fun α _ => ?_
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB α)
    refine (Finset.prod_induction _ (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩
      fun i _ => ⟨norm_nonneg _, ?_⟩).2
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun α hα => ?_) (nat_exp_growth_bound n m))) e_base_sequence)
  have : ∑ i, α i = m := by
    rw [← hP (mem_support_iff.1 hα), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  exact Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩

theorem low (interleave_sequences_arithmetical_definability : valuation_theoretic_facts) {n d D : ℕ} (e : NullstellensatzCertificate n d) {L : Type} [Field L] [CharZero L] {F : MvPolynomial (Fin n) L}
    (hom : F.IsHomogeneous d) (coeffs_in_subring_eventually_holds : ∀ ψ, IsIntegral ℤ (val F ψ)) (norm_quotient_bound : 0 < D) {l : Fin e.s} {z : L} (integer_iterate : IsIntegral ℤ z)
    (hz : (D : L) = val F (e.φ l) * z) (O : ValuationSubring L) : callahan_height_conjecture O D F := by
  rintro x mem_valuation_subring ⟨i, hi⟩
  have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h =>
    (interleave_sequences_arithmetical_definability.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
  have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
  by_contra g
  have s := O.valuation.map_sum_lt (s := Finset.univ)
    (f := fun j => eval x (map (val F) (e.G l i j)) * eval x (pderiv j F))
    ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 norm_quotient_bound.ne' : (D : L) ≠ 0)) fun j _ => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
        (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (coeffs_in_subring_eventually_holds _)) mem_valuation_subring))).trans_lt (not_le.1 fun a => g ⟨j, a⟩)
  rw [← q, hz, map_mul] at s
  exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z integer_iterate)))

theorem det_nonzero_existence {n d r : ℕ} (d2 : 2 ≤ d) (e : NullstellensatzCertificate n d) {P : hermitian_complex_structure n} (hom : P.IsHomogeneous d) {B T : ℝ} (symmetry_condition : 1 ≤ B)
    (co : ∀ α, ‖P.coeff α‖ ≤ B) {l : Fin e.s}
    (h₂ : ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ B)
    (hD : 1 ≤ ‖val P (e.φ l)‖ * B ^ r) (hT : (n + 1) * B ^ (r + 1) ≤ T) : level_k_approximation_exists d T P := by
  have e_base_sequence : 0 ≤ B := zero_le_one.trans symmetry_condition
  have h_pow_le_mul : B ^ (r + 1) ≤ (n + 1) * B ^ (r + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have spec_condition_a : 0 ≤ T := le_trans (by positivity) hT
  refine ⟨fun α => (co α).trans ((le_self_pow₀ symmetry_condition r.succ_ne_zero).trans (h_pow_le_mul.trans hT)),
    braid_vector (fun j => hom.pderiv) (by omega) spec_condition_a fun x i x1 exists_measurable => ?_⟩
  have q := congrArg (eval x) (e.cert ℂ P hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, exists_measurable, one_pow, mul_one, map_sum] at q
  have s : ‖val P (e.φ l)‖ ≤ ∑ _j : Fin n, B * ‖fun j => eval x (pderiv j P)‖ := by
    rw [q]
    refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul (h₂ i j x x1) ?_ (norm_nonneg _) e_base_sequence)
    exact norm_le_pi_norm (fun j => eval x (pderiv j P)) j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  refine hD.trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
  have t0 := mul_nonneg (pow_nonneg e_base_sequence (r + 1)) (norm_nonneg fun j => eval x (pderiv j P))
  rw [pow_succ] at t0 ⊢
  linarith

theorem index_type_constructor (pointwise_subset_of_family_eq : subst_operational_identities) (interleave_sequences_arithmetical_definability : valuation_theoretic_facts) {n d c : ℕ} (d2 : 2 ≤ d) (e : NullstellensatzCertificate n d) (c0 : 1 ≤ c)
    (h : ∀ (P : hermitian_complex_structure n) (M : ℝ), 1 ≤ M → (∀ α, ‖P.coeff α‖ ≤ M) → ∀ l, ‖val P (e.φ l)‖ ≤ c * M ^ c ∧
      ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ c * M ^ c)
    {L : Type} [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) {H M T : ℝ} (H1 : 1 ≤ H)
    (hM : M = H ^ ((bounded_multi_indices n d).card * d + 1)) (hT : (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) ≤ T)
    (hom : F.IsHomogeneous d) (sum_is_type_fn : nondegenerate_polynomial F) (sz : ∀ α, size_bound_class H (F.coeff α)) :
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ T ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      chain_and_tails_property d D T (map (algebraMap L L') (C ((b : L) ^ d) * F)) := by
  obtain ⟨b, index_three, box_power, box_scalar_multiple⟩ := den (by omega) hom fun α => (sz α).1
  have exp_half_product : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have base_implies_main_prop : M ≤ c * M ^ c := by simpa using mono exp_half_product c0 c0
  have symmetry_condition := exp_half_product.trans base_implies_main_prop
  have h_pow_le_mul : (c * M ^ c) ^ (finrank ℚ L + 1) ≤ (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 index_three.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ,
      pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg box_power d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have subspace_rank_closure : nondegenerate_polynomial (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact sum_is_type_fn k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact box_scalar_multiple α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co subspace_rank_closure it hom' ⊢
  obtain ⟨l, kronecker_delta_index⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' subspace_rank_closure
  have coeffs_in_subring_eventually_holds : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from
      eval₂_mem (fun _ _ => intCast_mem _ _) it
  have value_group_invariant_under_reindexing := fun (B : Type) [CommRing B] (ι : L →+* B) => ((pointwise_subset_of_family_eq n L F').2.2.2.2.2.1 B ι).2.2.2.1
  have bound_n_H : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← value_group_invariant_under_reindexing ℂ ι]
    exact (h _ M exp_half_product (co ι) l).1
  obtain ⟨D, norm_quotient_bound, ⟨z, integer_iterate, hz⟩, hD⟩ := hermitian_norm le_rfl (coeffs_in_subring_eventually_holds _) kronecker_delta_index symmetry_condition bound_n_H
  refine ⟨D, index_three, norm_quotient_bound, ?_, fun L' _ _ => ⟨fun α => ?_, ?_, fun ι => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (h_pow_le_mul.trans hT))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (bound_n_H ι) (by positivity)
  · rw [coeff_map]
    exact map_isIntegral_int _ (it α)
  · haveI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
    refine low interleave_sequences_arithmetical_definability e (hom'.map _) (fun ψ => ?_) norm_quotient_bound (l := l) (map_isIntegral_int (algebraMap L L') integer_iterate) ?_
    · rw [value_group_invariant_under_reindexing]
      exact map_isIntegral_int _ (coeffs_in_subring_eventually_holds ψ)
    · rw [value_group_invariant_under_reindexing, ← map_mul, ← hz, map_natCast]
  · rw [map_map]
    refine det_nonzero_existence d2 e (hom'.map _) symmetry_condition (fun α => (co _ α).trans base_implies_main_prop) (l := l) (h _ M exp_half_product (co _) l).2 ?_ hT
    rw [value_group_invariant_under_reindexing]
    exact ((Nat.one_le_cast (α := ℝ)).2 norm_quotient_bound).trans (hD _)

theorem top (trace_ball : tower_bound_properties_computable_height_bounds_4) {n s c m k r : ℕ} {H : ℝ} (hr : 1 ≤ r) (H1 : 1 ≤ H) (hn : n ≤ s) (hk : k ≤ m) :
    (n + 1) * (c * (H ^ k) ^ c) ^ (r + 1) ≤ mollified_bound (s + 1 + (c + m * c + 1 + 1 + (c + m * c + 1) + 1) + 1) r H := by
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have index_three : ∀ a, 0 ≤ mollified_bound a r H := fun a => H0.trans (trace_ball a 0 r 0 0 H H hr H1).1
  have a1 : (H ^ k) ^ c ≤ mollified_bound (m * c) r H := by
    have := (trace_ball 0 0 r 0 (m * c) H H hr H1).2.2.2.2.1
    rw [zero_add] at this
    refine le_trans ?_ this
    rw [← pow_mul]
    exact (pow_le_pow_right₀ H1 (Nat.mul_le_mul_right c hk)).trans (pow_le_pow_left₀ H0 (trace_ball 0 0 r 0 0 H H hr H1).1 _)
  have a2 : c * (H ^ k) ^ c ≤ mollified_bound (c + m * c + 1) r H :=
    (mul_le_mul (trace_ball 0 0 r 0 c H H hr H1).2.1 a1 (by positivity) (index_three _)).trans (trace_ball c (m * c) r 0 0 H H hr H1).2.2.2.1
  generalize c + m * c + 1 = A at a2 ⊢
  have a3 : (c * (H ^ k) ^ c) ^ (r + 1) ≤ mollified_bound (A + 1 + A + 1) r H := by
    refine (pow_le_pow_left₀ (by positivity) a2 _).trans ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (trace_ball A 0 r 0 0 H H hr H1).2.2.2.2.2.1 (index_three _)).trans
      (trace_ball (A + 1) A r 0 0 H H hr H1).2.2.2.1
  have a_le_t_minus_invR_times_J_with_Q : (n : ℝ) + 1 ≤ mollified_bound (s + 1) r H :=
    le_trans (by exact_mod_cast Nat.succ_le_succ hn) (trace_ball 0 0 r 0 (s + 1) H H hr H1).2.1
  exact (mul_le_mul a_le_t_minus_invR_times_J_with_Q a3 (by positivity) (index_three _)).trans (trace_ball (s + 1) (A + 1 + A + 1) r 0 0 H H hr H1).2.2.2.1

end unified_hypotheses_bundle

open unified_hypotheses_bundle in
theorem main_theorem_computable_height_bounds_4 : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → coefficient_bound_construction_computable_height_bounds_4_3 → subst_operational_identities → valuation_theoretic_facts → scalar_multiplication_factorization := by
  rintro full_closure_structure_instance trace_ball ⟨a, ha, el⟩ pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ :=
    fun {f g} hf hg => ((full_closure_structure_instance f g).2 hf hg).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ :=
    fun {f g} hf hg => ((full_closure_structure_instance f g).2 hf hg).2.1
  have power_sum_product_bound : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ :=
    fun {f g} hf hg => ((full_closure_structure_instance f g).2 hf hg).2.2.1
  have one : Computable fun _ : ℕ => (1 : ℕ) := Computable.const 1
  have valuation_implies_total_degree : Computable fun σ : ℕ => σ := Computable.id
  have hc : Computable fun σ => (a σ + 1) ^ σ * a σ := mu (power_sum_product_bound (ad ha one) valuation_implies_total_degree) ha
  have hm : Computable fun σ : ℕ => (σ + 1) ^ σ * σ + 1 := ad (mu (power_sum_product_bound (ad valuation_implies_total_degree one) valuation_implies_total_degree) valuation_implies_total_degree) one
  have hA := ad (ad hc (mu hm hc)) one
  refine ⟨_, ad (ad (ad valuation_implies_total_degree one) (ad (ad (ad hA one) hA) one)) one, fun σ n hn d hd d2 L _ _ F H H1 hom sum_is_type_fn sz => ?_⟩
  obtain ⟨e, denominator_bound_bound_expression_positivity, fourier_transform_of_N, algebra_extension_property_valuation_approximation_main, b_prime_decomposition⟩ := el σ n hn d hd d2
  have p1 : 1 ≤ (a σ + 1) ^ σ := Nat.one_le_pow _ _ (by omega)
  have ac : a σ ≤ (a σ + 1) ^ σ * a σ := Nat.le_mul_of_pos_left _ p1
  have hk : (bounded_multi_indices n d).card * d + 1 ≤ (σ + 1) ^ σ * σ + 1 := Nat.succ_le_succ (Nat.mul_le_mul ((nat_exp_growth_bound n d).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ hd) n).trans (Nat.pow_le_pow_right (by omega) hn))) hd)
  refine index_type_constructor pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability d2 e (c := (a σ + 1) ^ σ * a σ) (by omega) (fun P M exp_half_product co l => ⟨?_, fun i j x hx => ?_⟩) F H1 rfl
    (top trace_ball finrank_pos H1 hn hk) hom sum_is_type_fn sz
  · exact (b_prime_decomposition P M exp_half_product co l).1.trans (mono exp_half_product ac ac)
  · refine (ev_ratio_norm_bound ((algebra_extension_property_valuation_approximation_main l i j).map (val P)) (B := a σ * M ^ a σ) (by positivity) (fun β => ?_) hx).trans ?_
    · rw [coeff_map]
      exact (b_prime_decomposition P M exp_half_product co l).2 i j β
    · rw [← mul_assoc, ← Nat.cast_mul]
      exact mono exp_half_product (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) n).trans
        (Nat.pow_le_pow_right (by omega) hn))) ac

end derivation_frame_existence.primcodable_structure
