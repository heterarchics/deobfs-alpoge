import Proofs.transcendence_conditions
import Proofs.span_valuation_criterion
set_option autoImplicit false

namespace transcendence_main_conjectures.product_span_main_results
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set Filter derivation_approximation_framework derivation_approximation_framework.adjoin_approximation_transfer
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (approximation_transfer_3 real_span_lie d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (residue_coeq norm_one_residue_norm_map)
open derivation_approximation_framework.reduction_mod_ideal_transfer (m_theorem adjugate_matrix_from_b nz lower_half_digit)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem product_bound_inequality_product_span_main_results {Γ σ τ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype σ] [Fintype τ] {h ν : Γ} (h1 : 1 ≤ h) {Z : τ ⊕ σ → Γ} (a : ∀ i, Z (.inl i) ≤ 1) (b : ∀ i, Z (.inr i) ≤ h)
    {l s : ℕ} (n : ν ≤ h ^ l) {α : τ ⊕ σ → ℕ} (c : ∀ i, α i ≤ s) : (∏ i, Z i ^ α i) * ν * 1 ≤ h ^ (s * Fintype.card σ + l) := by
  have p : ∏ i, Z i ^ α i ≤ 1 * (h ^ s) ^ Fintype.card σ := by
    rw [Fintype.prod_sum_type]
    exact mul_le_mul' (Finset.prod_le_one' fun i _ => pow_le_one' (a i) _)
      (Finset.prod_le_pow_card _ _ _ fun i _ => (pow_le_pow_left' (b i) _).trans (pow_le_pow_right' h1 (c _)))
  refine (mul_le_mul' (mul_le_mul' p n) le_rfl).trans_eq ?_
  rw [one_mul, mul_one, ← pow_mul, ← pow_add]

theorem span_extension_criterion_product_span_main_results {W : unit_congruence_pair dual_algebraic_closure_Q} (red : GoodValuationFamily W) {E K σ ι : Type} [Field E] [Field K] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q K] [good_ring dual_algebraic_closure_Q E] [good_ring dual_algebraic_closure_Q K] [Algebra E K]
    [IsScalarTower dual_algebraic_closure_Q E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation dual_algebraic_closure_Q E E} {D : σ → Derivation dual_algebraic_closure_Q K K} (f₀ : tangent_space_structure z D₀)
    (f : tangent_space_structure (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (omega_ne_zero_x : ω ≠ 0) {s e : ℕ} (s0 : 0 < s) {G H M : Submodule dual_algebraic_closure_Q K} (quadratic_form_expr : M.FG)
    (gt_implies_trivial_gt : transcendence_bounded_freeness.char_zero_reduction_valuation.good_basis_data W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : 1 ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ e * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := m_theorem (fg_top_iff.2 inferInstance)
  obtain ⟨nat_index_eq, -, pair_two_eq_add, pair_three_eq_mul⟩ := full_closure_structure_instance W red E K
  have e0 : ∃ᶠ p in approximation_transfer_3, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure, m1, n1, rho_inv_mul_eq_one, implication_chain_14⟩ := (e0.and_eventually (nat_index_eq.and ((full_closure_structure_instance W red dual_algebraic_closure_Q K).1.and ((full_closure_structure_instance W red dual_algebraic_closure_Q E).1.and
    ((pair_two_eq_add _ (finite_range μ)).and ((pair_three_eq_mul _ _ (fg_span (finite_range μ)) (fg_submodule_span_preserved quadratic_form_expr)).1.and (((reduction_preserves_trace_and_discriminant_foundations_2 W red E E).2 σ z D₀ (adjugate_matrix_from_b f₀)).and (((reduction_preserves_trace_and_discriminant_foundations_2 W red K K).2 σ _ D (adjugate_matrix_from_b f)).and
      (Eventually.and gt_implies_trivial_gt ((red.mem K ω).and ((nz red omega_ne_zero_x).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨obtain_result_9, h_witness_77, -⟩ := ev_negation_identity
  obtain ⟨D', fr', -⟩ := existence_of_z_v_t_pi
  obtain ⟨C₀, c₀⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main _ _ _ σ _ obtain_result_9 pp h_witness_77
  obtain ⟨C, c⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (existence_of_t_and_pi.2.2 (le_top.trans (bound_span (real_span_lie (W E p) ∘ z) (real_span_lie (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (real_span_lie (W K p) ω ^ e) ^ (j + 1) * real_span_lie (W K p) 1) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) ((norm_one_residue_norm_map (W := W K p)).trans_ne one_ne_zero)) _ fun α i => ?_))))
  · rw [range_comp, ← field_extension_valuation_closure.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, residue_coeq a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      real_span_lie (W K p) ω ^ e * (∏ i, real_span_lie (W K p) (algebraMap E K (z i)) ^ α i) * real_span_lie (W K p) (u.elim 1 μ) ∈ d_minus (W dual_algebraic_closure_Q p) (W K p) G := fun α l u q => by
    rw [← gate_eval_scalar_mul m1 q rho_inv_mul_eq_one]
    exact lower_half_digit (hG α l u)
  have x := field_extension_rational_function_closure C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (sum_product_algebra_identity (d_minus (W dual_algebraic_closure_Q p) (W K p) G) (real_span_lie (W K p) ω ^ e) (real_span_lie (W K p) (μ i))
    (fun i => real_span_lie (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← norm_one_residue_norm_map (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (implication_chain_14 i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (lower_half_digit (W := W dual_algebraic_closure_Q p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.lattice_structure (W E p)) (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.lattice_structure (W K p)) ((real_span_lie (W E p) ∘ z) j) = real_span_lie (W K p) (algebraMap E K (z j)) from o.monotone_in_exponent_height_place_bounds_3.2 _), Function.comp_apply]
  ring

theorem main_result_93 (lim : derivation_approximation_framework.pair_containment_implies) (rel : derivation_approximation_framework.poly_property_implication) (tag_of : derivation_approximation_framework.uniform_bounded_property) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : transcendence_main_conjectures.parametric_zariski_from_algebra := by
  intro k K _ _ _ _ exponential_growth_bound_height_bound_thue_siegel σ _ _ z D f _ monotone_in_g_independence_valuation c c0 ne m m0
  obtain ⟨g, gt_implies_trivial_gt, g_at_base⟩ := (Submodule.ne_bot_iff _).1 ne
  replace gt_implies_trivial_gt := pred_intersection_iff.1 gt_implies_trivial_gt
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  classical
  let _ : Algebra dual_algebraic_closure_Q K := ((algebraMap k K).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, monomial_eval_polynomial_representation_degree⟩ := transcendence_basis_from_generic monotone_in_g_independence_valuation
  obtain ⟨lift_to_zmod_p_pow, factorial_bound_le⟩ := derivation_approximation_framework.adjoin_approximation_transfer.sub_2 f.tb
  have := f.fin
  have : IsScalarTower dual_algebraic_closure_Q (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_finitely_generated_2 : field_extension_finitely_generated dual_algebraic_closure_Q (adjoin k (range z)) := field_extension_finitely_generated.trans monotone_in_g_independence_valuation lift_to_zmod_p_pow
  have fK' : field_extension_finitely_generated dual_algebraic_closure_Q K := field_extension_finitely_generated.trans monotone_in_g_independence_valuation exponential_growth_bound_height_bound_thue_siegel
  have := m_theorem h_finitely_generated_2
  have := m_theorem fK'
  obtain ⟨Z, h_basis_3, term_one_x, total_scale⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis dual_algebraic_closure_Q Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, transcendence_basis_glue monomial_eval_polynomial_representation_degree factorial_bound_le, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (main_result_6_2 dual_algebraic_closure_Q _ h_finitely_generated_2 _ Z h_basis_3).1
  obtain ⟨D₁, f₁, -⟩ := (main_result_6_2 dual_algebraic_closure_Q K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨term_one_x, congrFun total_scale⟩)]
    exact transcendence_basis_glue monomial_eval_polynomial_representation_degree f.tb)).1
  have r := (rel dual_algebraic_closure_Q k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [total_scale]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (term_one_x i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := tag_of k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.computable_int_mod (k := dual_algebraic_closure_Q)
  obtain ⟨s, hs⟩ : ∃ s, s = c * (l + 1) := ⟨_, rfl⟩
  have val_le_sup : l < s := hs ▸ Nat.le_mul_of_pos_left _ c0
  obtain ⟨M, quadratic_form_expr, ceil_ratio_k, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) s 1 (span dual_algebraic_closure_Q (range fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ (Nat.zero_lt_of_lt val_le_sup) (fg_span (finite_range _))
      (fg_span_singleton 1) D₁ f₁
  have top := span_extension_criterion_product_span_main_results red f₀ f₁ (scale_gl_by_unit b d0) g_at_base (Nat.zero_lt_of_lt val_le_sup) quadratic_form_expr ceil_ratio_k (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩
  obtain ⟨x, max_valuation, x0⟩ : ∃ x ∈ M, x ≠ 0 := by
    by_contra h
    exact bot_ne_top ((span_eq_bot.2 fun x max_valuation => by_contra fun n => h ⟨x, max_valuation, n⟩).symm.trans top)
  refine ⟨x, x0, fun O o => ?_⟩
  have o' : derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O := o.alg_indep_elim
  have h1 := height_one_le_derivation_approximation_framework z O
  have w : tale_point_data D₁ O (s * a) (g ^ (a * (l + 1))) 1 := by
    have := ((r O o _ _ _).2 (gt_implies_trivial_gt O o)).pow (a * (l + 1))
    rwa [one_pow, show a * (l + 1) * c = s * a by rw [hs]; ring] at this
  have hG := (span_le (p := pred_submodule D₁ (s * a) (ht z O ^ (s * Fintype.card σ + l)) dual_algebraic_closure_Q o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    show tale_point_data D₁ O _ (g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (a * (l + 1)))]
      refine w.smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine product_bound_inequality_product_span_main_results h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (term_one_x i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun total_scale i)).trans_le (valuation_le_height z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (valuation_le_height b O i))).trans (hl O o.2))
  obtain ⟨β, -, h_beta_4, hβ⟩ := height_attained z O
  refine (r O o _ _ _).1 ((lm O o' a (β ^ (Fintype.card σ + 1)) (pow_ne_zero _ h_beta_4) ?_ x max_valuation).mono (by rw [map_pow, hβ]))
  rw [map_pow, hβ, ← pow_mul, pow_one, one_mul]
  have lt : s * Fintype.card σ + l < (Fintype.card σ + 1) * s := by rw [add_mul, mul_comm s, one_mul]; exact Nat.add_lt_add_left val_le_sup _
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, pow_lt_pow_right₀ h lt, fun y q => hG q⟩
  refine .inr ⟨fun y q => tale_point_data.mono (hG q) (pow_le_pow_right' h1 lt.le), fun y q => tale_point_data.mono ((span_le (p := pred_submodule D₁ _ 1 dual_algebraic_closure_Q o'.2)).2 (singleton_subset_iff.2 ?_) q) (one_le_pow₀ h1)⟩
  have u : tale_point_data D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((valuation_le_height z O i).trans h.ge), by
    rw [show wronskian_2x2 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := ((r O o _ _ _).2 u).pow (a + 1)
  rw [mul_one, one_pow, one_pow] at v
  exact v
end transcendence_main_conjectures.product_span_main_results
